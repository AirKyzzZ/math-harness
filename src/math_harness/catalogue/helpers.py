import re
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from itertools import combinations
from pathlib import Path

from math_harness.catalogue.extract import Chunk, _chunks, _drop_line_comments, _render, fc_imports

LIBRARY = "FormalConjecturesForMathlib"
PROBLEMS = "FormalConjectures"
SKIPPED_SUBTREES = (f"{LIBRARY}.Tactic.", f"{LIBRARY}.Lean.")
PUBLIC_SECTION = re.compile(r"^(?:@\[expose\]\s+)?public\s+(noncomputable\s+)?section\b", re.MULTILINE)
TOKEN = re.compile(r"[\w'!?.]+")
NOTATION = re.compile(r"^(?:(?:scoped(?:\[[^\]]*\])?|local)\s+)?(notation3?|infixl?|infixr|prefix|postfix|macro|syntax|elab)\b")
FIELD = re.compile(r"^\s+([^\W\d][\w']*)\s*(?:::|:(?!=))")
CTOR = re.compile(r"^\s*\|\s*([^\W\d][\w']*)")
TYPE_SYMBOLS = {"ℕ": "Nat", "ℤ": "Int", "ℚ": "Rat", "ℝ": "Real", "ℂ": "Complex"}
MODULE_ATTRS = ("expose", "no_expose")
THEOREMS = ("theorem", "lemma")


@dataclass
class Item:
    module: str
    chunk: Chunk
    kind: str
    prefixes: tuple[str, ...]
    names: list[str] = field(default_factory=list)
    trigger: str | None = None
    scope: str | None = None
    refs: set[int] = field(default_factory=set)

    @property
    def header(self) -> str:
        text = _drop_line_comments(self.chunk.text)
        cut = min((i for i in (text.find(":="), text.find(" where")) if i >= 0), default=len(text))
        return text[:cut]


@dataclass
class Scope:
    opener: str
    closer: str
    entries: list["Scope | str | int"] = field(default_factory=list)


def module_name(path: Path, root: Path) -> str:
    return ".".join(path.relative_to(root).with_suffix("").parts)


def _open_names(line: str) -> list[str]:
    body = re.sub(r"\bin\s*$", "", line.split(None, 1)[1] if " " in line else "")
    body = re.split(r"[(]|\bhiding\b|\brenaming\b", body)[0]
    return [w for w in body.split() if w != "scoped"]


def _namespace_prefixes(namespaces: list[str]) -> list[str]:
    parts = ".".join(namespaces).split(".") if namespaces else []
    return [".".join(parts[:i]) for i in range(len(parts), 0, -1)]


def context_prefixes(text: str) -> tuple[str, ...]:
    namespaces, opens = set(), set()
    for line in text.splitlines():
        line = line.strip()
        if line.startswith("namespace "):
            namespaces.update(_namespace_prefixes([line.split()[1]]))
        elif line.startswith("open "):
            opens.update(_open_names(line))
    return _expand(sorted(namespaces), opens)


def _expand(namespaces: Iterable[str], opens: Iterable[str]) -> tuple[str, ...]:
    namespaces = list(namespaces)
    out = dict.fromkeys(["", *namespaces])
    for name in opens:
        out[name] = None
        for ns in namespaces:
            out[f"{ns}.{name}"] = None
    return tuple(out)


def _triggered(item: Item, blob: str, opened: set[str]) -> bool:
    if not item.trigger or item.scope and item.scope not in opened:
        return False
    if re.fullmatch(r"[A-Za-z0-9_]+", item.trigger):
        return re.search(rf"(?<![\w.]){re.escape(item.trigger)}(?![\w])", blob) is not None
    return item.trigger in blob


class HelperLibrary:
    def __init__(self, sources: Mapping[str, str]):
        self.items: list[Item] = []
        self.files: dict[str, Scope] = {}
        self.imports: dict[str, list[str]] = {}
        self.by_name: dict[str, list[int]] = {}
        self.by_field: dict[str, list[int]] = {}
        for module in sorted(sources):
            if not module.startswith(SKIPPED_SUBTREES):
                self._parse(module, sources[module])
        for item in self.items:
            item.refs = self._resolve(item.chunk.text, item.prefixes)
        self.order = self._topological()

    @classmethod
    def load(cls, fc: Path) -> "HelperLibrary":
        sources = {}
        for top in (LIBRARY, PROBLEMS):
            for path in sorted((fc / top).rglob("*.lean")):
                sources[module_name(path, fc)] = path.read_text(encoding="utf-8")
        return cls(sources)

    def _parse(self, module: str, source: str) -> None:
        self.imports[module] = fc_imports(source)
        source = PUBLIC_SECTION.sub(lambda m: f"{m.group(1) or ''}section", source)
        source = re.sub(
            r"^public\s+(?=(?:noncomputable\s+)?(?:def|theorem|lemma|abbrev|instance|structure)\b)", "", source, flags=re.MULTILINE
        )
        root = self.files[module] = Scope("", "")
        stack: list[tuple[Scope, list[str], list[str]]] = [(root, [], [])]
        carried: list[str] = []
        for chunk in _chunks(source):
            if chunk.kind is None and re.search(r"\bin\s*$", chunk.text) and not chunk.text.startswith(("namespace", "section", "end")):
                carried.append(chunk.text)
                continue
            chunk.prefix[:0], carried = carried, []
            first = chunk.lines[0].strip() if chunk.lines else ""
            scope, _, _ = stack[-1]
            namespaces = [ns for _, nss, _ in stack for ns in nss]
            if chunk.kind is None:
                word = first.split()[0] if first else ""
                if word == "namespace":
                    new = Scope(first, f"end {first.split()[1]}")
                    scope.entries.append(new)
                    stack.append((new, [first.split()[1]], []))
                elif word == "section" or first.startswith("noncomputable section"):
                    name = first.removeprefix("noncomputable").split()[1:]
                    new = Scope(first, "end" + (f" {name[0]}" if name else ""))
                    scope.entries.append(new)
                    stack.append((new, [], []))
                elif word == "end":
                    depth = len(first.split()[1].split(".")) if len(first.split()) > 1 else 1
                    while depth > 0 and len(stack) > 1:
                        _, names, _ = stack.pop()
                        depth -= len(names[0].split(".")) if names else 1
                elif word == "open":
                    stack[-1][2].extend(_open_names(first))
                    scope.entries.append(chunk.text)
                elif word in ("variable", "universe", "omit", "include", "set_option", "export"):
                    scope.entries.append(chunk.text)
                elif word == "attribute" or first.startswith("deriving instance"):
                    self._add(scope, Item(module, chunk, "attribute", ()), namespaces, stack)
                elif NOTATION.match(first):
                    literal = re.search(r'"([^"]+)"', first)
                    trigger = literal.group(1).strip() if literal else None
                    scoped = re.match(r"scoped(?:\[([^\]]*)\])?\s", first)
                    owner = (scoped.group(1) or ".".join(namespaces)) if scoped else None
                    self._add(scope, Item(module, chunk, "notation", (), trigger=trigger or None, scope=owner), namespaces, stack)
                continue
            if chunk.kind in ("example", "axiom") or chunk.is_sorry:
                continue
            kind = "instance" if chunk.kind == "instance" else ("theorem" if chunk.kind in THEOREMS else "decl")
            item = Item(module, chunk, kind, ())
            if chunk.name and re.fullmatch(r"[\w'.!?]+", chunk.name):
                ns = ".".join(namespaces)
                full = chunk.name.removeprefix("_root_.") if chunk.name.startswith("_root_.") or not ns else f"{ns}.{chunk.name}"
                item.names.append(full)
                if chunk.kind in ("structure", "class", "inductive"):
                    for line in chunk.lines[1:]:
                        sub = FIELD.match(line) or CTOR.match(line)
                        if sub:
                            item.names.append(f"{full}.{sub.group(1)}")
            self._add(scope, item, namespaces, stack)

    def _add(self, scope: Scope, item: Item, namespaces: list[str], stack) -> None:
        opens = [o for _, _, os in stack for o in os]
        for prefix in item.chunk.prefix:
            if prefix.startswith("open "):
                opens.extend(_open_names(prefix))
        owner = item.names[0].rsplit(".", 1)[0].split(".") if item.names and "." in item.names[0] else []
        item.prefixes = _expand(_namespace_prefixes(owner or namespaces), opens)
        item.chunk.attrs = [a for a in item.chunk.attrs if a not in MODULE_ATTRS]
        index = len(self.items)
        self.items.append(item)
        scope.entries.append(index)
        for name in item.names:
            self.by_name.setdefault(name, []).append(index)
            if item.kind in ("decl", "theorem"):
                parts = name.split(".")
                for i in range(len(parts)):
                    self.by_field.setdefault(".".join(parts[i:]), []).append(index)

    def _resolve(self, text: str, prefixes: tuple[str, ...]) -> set[int]:
        found: set[int] = set()
        text = _drop_line_comments(text)
        tokens = set(TOKEN.findall(text))
        words = {part for token in tokens for part in token.split(".")}
        words.update(name for symbol, name in TYPE_SYMBOLS.items() if symbol in text)
        folded = {sub.lower() for word in words for sub in word.split("_")}
        for token in tokens:
            parts = token.split(".")
            for i, j in combinations(range(len(parts) + 1), 2):
                if not all(p[:1].isalpha() or p[:1] == "_" for p in parts[i:j]):
                    continue
                rest = ".".join(parts[i:j])
                if i == 0:
                    for prefix in prefixes:
                        found.update(self.by_name.get(f"{prefix}.{rest}" if prefix else rest, ()))
                else:
                    candidates = self.by_field.get(rest, ())
                    found.update(
                        k
                        for k in candidates
                        if self._owner(k, rest).lower() in folded or rest != rest.lower() and self.items[k].kind == "decl"
                    )
        return found

    def _owner(self, index: int, suffix: str) -> str:
        name = next(n for n in self.items[index].names if n == suffix or n.endswith(f".{suffix}"))
        owner = name[: -len(suffix)].rstrip(".")
        return owner.rsplit(".", 1)[-1]

    def _topological(self) -> list[str]:
        order: list[str] = []
        seen: set[str] = set()

        def visit(module: str) -> None:
            if module in seen:
                return
            seen.add(module)
            for dep in self.imports.get(module, ()):
                visit(dep)
            order.append(module)

        for module in sorted(self.imports):
            visit(module)
        return order

    def _eligible_modules(self, imports: Iterable[str]) -> set[str]:
        allowed: set[str] = set()
        todo = list(imports)
        while todo:
            module = todo.pop()
            if module in allowed:
                continue
            allowed.add(module)
            todo.extend(m for m in self.imports.get(module, ()) if m.startswith(PROBLEMS + "."))
        return allowed

    def select(self, text: str, imports: Iterable[str] = ()) -> set[int]:
        allowed = self._eligible_modules(imports)

        def ok(index: int) -> bool:
            module = self.items[index].module
            return module.startswith(LIBRARY + ".") or module in allowed

        selected: set[int] = set()
        corpus = [text]
        root = context_prefixes(text)
        opened = set(root)

        def close(seeds: Iterable[int]) -> None:
            todo = [i for i in seeds if ok(i) and i not in selected]
            while todo:
                index = todo.pop()
                if index in selected:
                    continue
                selected.add(index)
                corpus.append(self.items[index].chunk.text)
                opened.update(self.items[index].prefixes)
                todo.extend(i for i in self.items[index].refs if ok(i) and i not in selected)

        close(self._resolve(text, root))
        changed = True
        while changed:
            changed = False
            blob = "\n".join(corpus)
            modules = {self.items[i].module for i in selected}
            for index, item in enumerate(self.items):
                if index in selected or not ok(index):
                    continue
                if item.kind == "instance":
                    refs = self._resolve(item.header, item.prefixes)
                    hit = bool(refs & selected) if refs else item.module in modules
                elif item.kind == "notation":
                    hit = _triggered(item, blob, opened)
                else:
                    continue
                if hit:
                    close([index])
                    changed = True
        return selected

    def prelude(self, text: str, imports: Iterable[str] = ()) -> str:
        selected = self.select(text, imports)
        modules = {self.items[i].module for i in selected}
        blocks = [self._render_file(m, selected) for m in self.order if m in modules]
        return "\n\n".join(b for b in blocks if b)

    def _render_file(self, module: str, selected: set[int]) -> str:
        lines = self._render_scope(self.files[module], selected)
        return "\n\n".join(["section", *lines, "end"]) if lines else ""

    def _render_scope(self, scope: Scope, selected: set[int]) -> list[str]:
        out: list[str] = []
        has_content = False
        for entry in scope.entries:
            if isinstance(entry, Scope):
                inner = self._render_scope(entry, selected)
                if inner:
                    out.extend([entry.opener, *inner, entry.closer])
                    has_content = True
            elif isinstance(entry, str):
                out.append(entry)
            else:
                item = self.items[entry]
                if entry in selected:
                    out.append(_render(item.chunk))
                    has_content = has_content or item.kind != "attribute"
                elif item.kind == "attribute" and item.refs <= selected:
                    out.append(_render(item.chunk))
        return out if has_content else []
