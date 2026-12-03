import json
import os
import re
import subprocess
from collections.abc import Callable
from datetime import datetime, timezone
from pathlib import Path

from math_harness.catalogue.extract import extract_statements
from math_harness.catalogue.helpers import HelperLibrary
from math_harness.catalogue.signals import score, signals

FC_URL = "https://github.com/google-deepmind/formal-conjectures.git"

RUNS_CODE = re.compile(
    r"#[a-z]\w+|\b(?:run_\w+|elab\w*|macro\w*|syntax|declare_syntax_cat|\w*simproc\w*|initialize|builtin_\w+|unsafe|extern"
    r"|implemented_by|csimp|init|eval_\w+|by_elab|include_\w+|native_decide|unseal|meta|import(?!\s+Mathlib\s*\n)"
    r"|IO|Lean|Lake|System|Elab|Qq|MetaM|TacticM|CommandElabM|deriving|set_option|tactic\w*)\b|eval%|\w+_elab\b",
)


class WatchError(RuntimeError):
    pass


def code_in_challenge(entry: dict) -> str | None:
    for text in (entry["challenge"], entry.get("challenge_neg") or ""):
        if match := RUNS_CODE.search(text):
            return match.group(0)
    return None


def watch_file(home: Path) -> Path:
    return home / "watch" / "entries.json"


def load_watched(home: Path) -> list[dict]:
    path = watch_file(home)
    if not path.is_file():
        return []
    try:
        entries = json.loads(path.read_text(encoding="utf-8"))["entries"]
        {e["id"]: e["challenge"] for e in entries}
    except (OSError, ValueError, KeyError, TypeError) as exc:
        raise WatchError(f"cannot read {path}: {exc}") from exc
    return entries


def save_watched(home: Path, revision: str, entries: list[dict]) -> None:
    path = watch_file(home)
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps({"fc_revision": revision, "entries": entries}, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def _git(*args: str) -> str:
    try:
        return subprocess.run(["git", *args], capture_output=True, text=True, check=True, timeout=600).stdout.strip()
    except subprocess.CalledProcessError as exc:
        raise WatchError(f"git {args[0]} failed: {exc.stderr.strip()}") from exc
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise WatchError(f"git {args[0]} failed: {exc}") from exc


def sync(home: Path) -> tuple[Path, str]:
    repo = home / "watch" / "formal-conjectures"
    if not (repo / ".git").is_dir():
        repo.parent.mkdir(parents=True, exist_ok=True)
        _git("clone", "-q", "--depth", "1", FC_URL, str(repo))
    _git("-C", str(repo), "fetch", "-q", "--depth", "1", "origin", "main")
    _git("-C", str(repo), "checkout", "-q", "--detach", "FETCH_HEAD")
    return repo, _git("-C", str(repo), "rev-parse", "HEAD")


def changed_files(repo: Path, base: str, revision: str) -> set[str]:
    _git("-C", str(repo), "fetch", "-q", "--depth", "1", "origin", base)
    names = _git("-C", str(repo), "diff", "--no-renames", "--name-only", "-z", "--diff-filter=d", base, revision, "--", "FormalConjectures")
    return set(filter(None, names.split("\0")))


def catalogue_entries(fc: Path, records: dict[str, dict], only: set[str] | None = None) -> list[dict]:
    root = fc / "FormalConjectures"
    library = HelperLibrary.load(fc)
    entries = []
    for path in sorted(root.rglob("*.lean")):
        if only is not None and path.relative_to(fc).as_posix() not in only:
            continue
        source = path.relative_to(root).parts[0]
        erdos = source == "ErdosProblems" and path.stem.isdigit()
        problem = path.stem if erdos else path.relative_to(root).with_suffix("").as_posix()
        for stmt in extract_statements(path.read_text(encoding="utf-8"), problem, library):
            sig = signals(stmt, records.get(path.stem) if erdos else None, source=source)
            entries.append(
                {
                    "id": stmt.id if erdos else f"{problem}:{stmt.id}",
                    "problem": stmt.problem,
                    "statement": stmt.statement,
                    "signals": sig,
                    "score": score(sig),
                    "compiles": None,
                    "error": None,
                    "challenge": stmt.challenge,
                    "challenge_neg": stmt.challenge_neg,
                }
            )
    return entries


def fresh_entries(current: list[dict], baseline: list[dict]) -> list[dict]:
    known = {e["id"]: e for e in baseline if e["signals"]["track"] in ("open", "formalize")}
    fresh = []
    for entry in current:
        if entry["signals"]["track"] != "open":
            continue
        old = known.get(entry["id"])
        if old is None or old["statement"] != entry["statement"]:
            fresh.append({**entry, "change": "added" if old is None else "reworded"})
    return fresh


def refresh(
    fresh: list[dict], seen: list[dict], prior: Callable[[dict], dict], pause: Callable[[], None], now: datetime | None = None
) -> list[dict]:
    stamp = (now or datetime.now(timezone.utc)).isoformat(timespec="seconds")
    before = {e["id"]: e for e in seen}
    out = []
    for index, entry in enumerate(fresh):
        if index:
            pause()
        old = before.get(entry["id"])
        same = old is not None and old["statement"] == entry["statement"]
        out.append({**entry, "first_seen": old["first_seen"] if same else stamp, "prior": prior(entry)})
    return out
