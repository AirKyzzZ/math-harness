import dataclasses
import json
import re
import shutil
from collections.abc import Callable
from dataclasses import asdict, dataclass
from datetime import datetime, timezone
from pathlib import Path

from math_harness.gates.lean_gate import GateCouldNotStart, LeanVerdict, SandboxUnavailable, run_lean_gate
from math_harness.lean.elan import with_elan_on_path
from math_harness.lean.workspace import ensure_template
from math_harness.process import CommandRunner, kill_leftovers, run_command
from math_harness.solve.agents import CONTINUE, agent_unavailable, claude_command
from math_harness.solve.prompt import build_prompt
from math_harness.solve.sandbox import sandbox_runner
from math_harness.solve.workspace import collect_seed, prepare_attempt

GATE_TIMEOUT_S = 1800
PRECHECK_TIMEOUT_S = 900
MIN_CONTINUE_S = 180
CHALLENGE_BROKEN = "challenge does not compile"
FORBIDDEN = re.compile(r"\b(sorry|admit)\b")


@dataclass(frozen=True)
class RoundResult:
    round: int
    status: str
    detail: str
    theorem: str | None
    agent_s: float
    check_s: float | None


def theorem_name(entry_id: str, challenge: str, suffix: str = "") -> str:
    short = entry_id.split(":", 1)[-1] + suffix
    scopes: list[tuple[str, str]] = []
    target = re.compile(rf"^(?:@\[[^\]]*\]\s*)?(?:private\s+)?(?:theorem|lemma)\s+{re.escape(short)}(?:\s|$)")
    for line in challenge.splitlines():
        if match := re.match(r"^(namespace|section)\b\s*(\S*)", line):
            scopes.append((match.group(1), match.group(2)))
        elif re.match(r"^end\b", line) and scopes:
            scopes.pop()
        elif target.match(line):
            prefix = ".".join(name for kind, name in scopes if kind == "namespace")
            return f"{prefix}.{short}" if prefix else short
    return short


def has_open_goals(text: str) -> bool:
    without_blocks = re.sub(r"/-.*?-/", "", text, flags=re.S)
    without_lines = re.sub(r"--[^\n]*", "", without_blocks)
    return bool(FORBIDDEN.search(without_lines))


def _write_reference(entry: dict, reference: Path) -> None:
    reference.mkdir(parents=True, exist_ok=True)
    (reference / "Challenge.lean").write_text(entry["challenge"], encoding="utf-8")
    if entry.get("challenge_neg"):
        (reference / "ChallengeNeg.lean").write_text(entry["challenge_neg"], encoding="utf-8")


def _candidates(attempt: Path, entry: dict) -> list[tuple[str, str, str]]:
    pairs = [("Challenge.lean", "Solution.lean", entry["challenge"], "")]
    if entry.get("challenge_neg"):
        pairs.append(("ChallengeNeg.lean", "SolutionNeg.lean", entry["challenge_neg"], "_neg"))
    found = []
    for challenge_name, solution_name, challenge_text, suffix in pairs:
        solution = attempt / solution_name
        if not solution.is_file():
            continue
        text = solution.read_text(encoding="utf-8")
        if text.strip() == challenge_text.strip() or has_open_goals(text):
            continue
        found.append((challenge_name, solution_name, theorem_name(entry["id"], challenge_text, suffix)))
    return found


def solve(
    entry: dict,
    *,
    home: Path,
    rounds: int = 3,
    budget_s: float = 1200,
    runner: CommandRunner = run_command,
    gate: Callable[..., LeanVerdict] = run_lean_gate,
    agent_command: Callable[..., list[str]] = claude_command,
    on_round: Callable[[RoundResult], None] = lambda _: None,
    notes: str = "",
    max_sessions: int = 4,
) -> tuple[Path, list[RoundResult]]:
    template = ensure_template(home, with_elan_on_path(runner))
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    run_dir = home / "solves" / entry["id"].replace("/", "_").replace(":", "__") / stamp
    run_dir.mkdir(parents=True)
    agent_runner = with_elan_on_path(runner)
    lean_runner = sandbox_runner(agent_runner) if entry.get("untrusted") else agent_runner
    results: list[RoundResult] = []
    seed: dict[str, str] = {"NOTES.md": notes} if notes else {}
    for index in range(1, rounds + 1):
        round_dir = run_dir / f"round{index}"
        prompt = build_prompt(entry, index, rounds, bool(entry.get("challenge_neg")))
        attempt = prepare_attempt(template, round_dir / "work", entry["challenge"], entry.get("challenge_neg"), seed, prompt)
        if index == 1:
            try:
                broken = _challenge_error(attempt, entry, lean_runner)
            except SandboxUnavailable as exc:
                broken = str(exc)
            if broken:
                result = RoundResult(index, "could_not_run", f"{CHALLENGE_BROKEN}: {broken}"[:300], None, 0.0, None)
                results.append(result)
                on_round(result)
                break
        packages = (template / ".lake" / "packages").resolve()
        _drop_agent_settings(attempt)
        try:
            outcome = agent_runner(agent_command(attempt, packages=packages), attempt, budget_s)
            for _ in range(max_sessions - 1):
                remaining = budget_s - outcome.duration_s
                if outcome.timed_out or remaining < MIN_CONTINUE_S or _candidates(attempt, entry):
                    break
                if agent_unavailable(outcome.returncode, outcome.stdout, outcome.stderr):
                    break
                _drop_agent_settings(attempt)
                more = agent_runner(agent_command(attempt, packages=packages, kickoff=CONTINUE), attempt, remaining)
                outcome = dataclasses.replace(
                    more, stdout=outcome.stdout + more.stdout, stderr=outcome.stderr + more.stderr,
                    duration_s=outcome.duration_s + more.duration_s,
                )
        finally:
            kill_leftovers(attempt)
        (round_dir / "agent.jsonl").write_text(outcome.stdout, encoding="utf-8")
        (round_dir / "agent.stderr").write_text(outcome.stderr, encoding="utf-8")
        result = _judge(entry, index, attempt, outcome, home, gate, lean_runner)
        results.append(result)
        with open(run_dir / "rounds.jsonl", "a", encoding="utf-8") as log:
            log.write(json.dumps(asdict(result)) + "\n")
        on_round(result)
        if result.status in ("accepted", "could_not_run"):
            break
        seed = collect_seed(attempt)
    return run_dir, results


def _judge(entry: dict, index: int, attempt: Path, outcome, home: Path, gate, runner: CommandRunner) -> RoundResult:
    unavailable = agent_unavailable(outcome.returncode, outcome.stdout, outcome.stderr)
    if unavailable and not outcome.timed_out:
        return RoundResult(index, "could_not_run", unavailable, None, outcome.duration_s, None)
    candidates = _candidates(attempt, entry)
    if not candidates:
        return RoundResult(index, "no_solution", "no sorry-free solution file", None, outcome.duration_s, None)
    last = None
    for challenge_name, solution_name, theorem in candidates:
        compiled = runner(["lake", "env", "lean", solution_name], attempt, PRECHECK_TIMEOUT_S)
        if compiled.returncode != 0 or compiled.timed_out:
            error = "timed out" if compiled.timed_out else _first_error(compiled.stdout + compiled.stderr)
            last = RoundResult(index, "rejected", f"compile: {error}"[:300], theorem, outcome.duration_s, compiled.duration_s)
            continue
        try:
            reference = attempt.parent / "reference"
            _write_reference(entry, reference)
            verdict = gate(reference / challenge_name, attempt / solution_name, [theorem], "untrusted" if entry.get("untrusted") else "own", home=home, timeout_s=GATE_TIMEOUT_S)
        except (GateCouldNotStart, SandboxUnavailable) as exc:
            last = RoundResult(index, "could_not_check", str(exc)[:300], theorem, outcome.duration_s, None)
            continue
        if verdict.accepted:
            return RoundResult(index, "accepted", "", theorem, outcome.duration_s, verdict.duration_s)
        last = RoundResult(index, "rejected", f"{verdict.failed_step}: {verdict.detail[:250]}", theorem, outcome.duration_s, verdict.duration_s)
    return last


def _drop_agent_settings(attempt: Path) -> None:
    settings = attempt / ".claude"
    if settings.is_symlink() or settings.is_file():
        settings.unlink()
    elif settings.is_dir():
        shutil.rmtree(settings)


def _challenge_error(attempt: Path, entry: dict, runner: CommandRunner) -> str | None:
    names = ["Challenge.lean"] + (["ChallengeNeg.lean"] if entry.get("challenge_neg") else [])
    for name in names:
        compiled = runner(["lake", "env", "lean", name], attempt, PRECHECK_TIMEOUT_S)
        if compiled.returncode != 0 or compiled.timed_out:
            return "timed out" if compiled.timed_out else _first_error(compiled.stdout + compiled.stderr)
    return None


def _first_error(output: str) -> str:
    return next((line for line in output.splitlines() if "error" in line), output.strip()[:250])
