import re
import urllib.error
import urllib.request
from collections.abc import Callable

FC_RAW = "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/"
EP_YAML = "https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml"


def _get(url: str) -> str | None:
    try:
        with urllib.request.urlopen(url, timeout=30) as response:
            return response.read().decode("utf-8", errors="replace")
    except (urllib.error.URLError, TimeoutError, OSError):
        return None


def fc_path(entry: dict) -> str:
    if entry["signals"]["source"] == "ErdosProblems":
        return f"ErdosProblems/{entry['problem']}.lean"
    return f"{entry['problem']}.lean"


def upstream_category(source: str, short: str) -> str | None:
    declaration = re.search(rf"^(?:theorem|lemma)\s+{re.escape(short)}(?:\s|$)", source, re.M)
    if not declaration:
        return None
    attributes = re.findall(r"@\[category\s+([^,\]]+)", source[: declaration.start()])
    return attributes[-1].strip() if attributes else None


def erdos_status(yaml_text: str, number: str) -> str | None:
    block = re.search(rf'^- number: "{re.escape(number)}"\n(.*?)(?=^- number:|\Z)', yaml_text, re.M | re.S)
    if not block:
        return None
    state = re.search(r'^  status:\n    state: "([^"]+)"', block.group(1), re.M)
    return state.group(1) if state else None


def prior_work(entry: dict, fetch: Callable[[str], str | None] = _get) -> dict:
    short = entry["id"].split(":", 1)[-1]
    source = fetch(FC_RAW + fc_path(entry))
    report = {"fc_category": "unknown" if source is None else (upstream_category(source, short) or "missing")}
    if entry["signals"]["source"] == "ErdosProblems":
        yaml_text = fetch(EP_YAML)
        report["erdos_status"] = "unknown" if yaml_text is None else (erdos_status(yaml_text, str(entry["problem"])) or "missing")
    report["new"] = report["fc_category"] == "research open" and report.get("erdos_status", "open") in ("open", "falsifiable", "verifiable")
    return report
