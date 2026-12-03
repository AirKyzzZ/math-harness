import dataclasses
import functools
import json
import threading
import time
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from enum import Enum
from pathlib import Path

import typer
from rich.console import Console
from rich.panel import Panel
from rich.table import Table
from rich.text import Text

from math_harness import __version__
from math_harness.catalogue.store import CATALOGUE_FILE, CatalogueError, load_catalogue
from math_harness.catalogue.watch import (
    WatchError, catalogue_entries, changed_files, code_in_challenge, fresh_entries, load_watched, refresh, save_watched, sync,
)
from math_harness.solve.agents import claude_command
from math_harness.solve.loop import CHALLENGE_BROKEN, RoundResult, solve
from math_harness.solve.prior import prior_work
from math_harness.doctor import DoctorCheck, apply_fixes, run_doctor
from math_harness.gates.lean_gate import GateCouldNotStart, LeanVerdict, SandboxUnavailable, run_lean_gate
from math_harness.lean.workspace import TemplateSetupError, mh_home
from math_harness.platform import detect_platform
from math_harness.receipt import write_receipt
from math_harness.terminal import sanitize, truncate
from math_harness.ui.banner import render_banner

app = typer.Typer(invoke_without_command=True)


def _show_version(value: bool) -> None:
    if value:
        typer.echo(f"mh {__version__}")
        raise typer.Exit()


@app.callback()
def main(
    ctx: typer.Context,
    version: bool = typer.Option(
        False, "--version", callback=_show_version, is_eager=True, help="Show version and exit."
    ),
) -> None:
    if ctx.invoked_subcommand is not None:
        return
    render_banner(Console(), __version__)
    typer.echo(ctx.get_help())
    raise typer.Exit()


def _status(check: DoctorCheck) -> str:
    if check.ok:
        return "[green]ok[/green]"
    return "[red]fail[/red]" if check.required else "[yellow]warn[/yellow]"


def _print_checks(checks: list[DoctorCheck]) -> None:
    table = Table("check", "status", "detail", "fix")
    for check in checks:
        table.add_row(
            Text(sanitize(check.name)), _status(check), Text(truncate(check.detail)), Text(sanitize(check.fix_hint or ""))
        )
    Console(width=120).print(table)


@app.command(help="Check that Lean and the verification workspace are ready.")
def doctor(
    fix: bool = typer.Option(False, "--fix", help="Install missing elan and prepare the verification workspace."),
) -> None:
    home = mh_home()
    platform = detect_platform()
    checks = run_doctor(home, platform)
    fix_results: list[DoctorCheck] = []
    fixable = [c for c in checks if not c.ok and c.name in ("elan", "verification workspace")]
    if fix and fixable:
        names = ", ".join(c.name for c in fixable)
        if typer.confirm(f"This will change your system to fix: {names}. Continue?"):
            fix_results = apply_fixes(home, checks, platform=platform)
            checks = run_doctor(home, platform)
    _print_checks(checks + fix_results)
    required_ok = all(c.ok for c in checks if c.required) and all(c.ok for c in fix_results)
    raise typer.Exit(0 if required_ok else 1)


class OriginChoice(str, Enum):
    own = "own"
    untrusted = "untrusted"


def _print_verdict(verdict: LeanVerdict, receipt: Path | None) -> None:
    body = Text()
    if verdict.accepted:
        body.append("accepted\n" if verdict.sandboxed else "accepted (unsandboxed)\n", style="bold green")
    else:
        body.append("rejected\n", style="bold red")
    body.append(f"sandboxed: {'yes' if verdict.sandboxed else 'no'}\n")
    if verdict.failed_step:
        body.append(f"failed step: {sanitize(verdict.failed_step)}\n")
    if verdict.detail:
        body.append(f"\n{truncate(verdict.detail)}\n")
    if verdict.check_dir:
        body.append(f"\ncheck dir kept: {sanitize(verdict.check_dir)}")
    if receipt:
        body.append(f"\nreceipt: {sanitize(str(receipt))}")
    Console(width=120).print(Panel(body, title="mh check"))


def _fail(message: str) -> None:
    typer.echo(message)
    raise typer.Exit(2)


@app.command(help="Verify a Lean solution against a frozen challenge.")
def check(
    challenge: Path = typer.Option(..., exists=True, dir_okay=False, help="Challenge .lean file."),
    solution: Path = typer.Option(..., exists=True, dir_okay=False, help="Solution .lean file."),
    theorem: list[str] = typer.Option(..., "--theorem", help="Theorem name to compare. Repeatable."),
    origin: OriginChoice = typer.Option(OriginChoice.untrusted, help="Where the solution came from."),
    receipt: Path | None = typer.Option(None, help="Write a JSON receipt to this path."),
    as_json: bool = typer.Option(False, "--json", help="Print the verdict as JSON."),
    keep_check_dir: bool = typer.Option(False, "--keep-check-dir", help="Keep the check directory for debugging."),
) -> None:
    try:
        verdict = run_lean_gate(challenge, solution, theorem, origin.value, keep_check_dir=keep_check_dir)
    except SandboxUnavailable as exc:
        _fail(
            f"sandbox unavailable: {truncate(str(exc))}\n"
            "Untrusted input needs Linux with bubblewrap (container support comes later). "
            "Proofs from your own agents can use --origin own."
        )
    except (GateCouldNotStart, TemplateSetupError, ValueError) as exc:
        _fail(f"could not start: {truncate(str(exc))}")
    if as_json:
        typer.echo(json.dumps(dataclasses.asdict(verdict)))
    else:
        _print_verdict(verdict, receipt)
    if receipt:
        try:
            write_receipt(verdict, challenge, solution, receipt)
        except OSError as exc:
            typer.echo(f"could not write receipt: {' '.join(sanitize(str(exc)).split())}", err=True)
            raise typer.Exit(2)
    raise typer.Exit(0 if verdict.accepted else 1)


class Track(str, Enum):
    open = "open"
    formalize = "formalize"
    solved = "solved"


@app.command(name="list", help="Browse the Erdős catalogue, best-ranked first.")
def list_problems(
    track: Track | None = typer.Option(None, "--track", help="open problems, open in fc but known to be settled (formalize), or solved variants."),
    compiles: bool = typer.Option(False, "--compiles", help="Only statements validated on the pinned toolchain."),
    limit: int = typer.Option(20, "--limit", min=1, help="How many entries to show."),
) -> None:
    console = Console()
    try:
        doc = load_catalogue(CATALOGUE_FILE)
    except CatalogueError as exc:
        console.print(f"[red]could not load the catalogue:[/red] {sanitize(str(exc))}")
        raise typer.Exit(2)
    entries = [e for e in doc["entries"] if e["signals"]["track"] != "formalized"]
    if track is not None:
        entries = [e for e in entries if e["signals"]["track"] == track.value]
    if compiles:
        entries = [e for e in entries if e.get("compiles") is True]
    entries.sort(key=lambda e: -e["score"])
    table = Table("id", "track", "score", "posts", "status", "compiles")
    for e in entries[:limit]:
        sig = e["signals"]
        ok = {True: "[green]yes[/green]", False: "[red]no[/red]"}.get(e.get("compiles"), "[dim]?[/dim]")
        table.add_row(
            Text(sanitize(e["id"])),
            Text(sanitize(str(sig["track"]))),
            f"{e['score']:.2f}",
            str(sig.get("forum_posts") or 0),
            Text(sanitize(str(sig.get("ep_status") or "-"))),
            ok,
        )
    console.print(table)
    console.print(
        f"[dim]{len(entries)} entries, formal-conjectures {str(doc.get('fc_revision', '?'))[:7]}. "
        "The score is a sort key, not a chance of success.[/dim]"
    )


ROUND_STYLES = {"accepted": "green", "rejected": "red", "no_solution": "yellow", "could_not_check": "yellow", "could_not_run": "red"}


def _catalogue_entries(console: Console, ids: list[str], watched: bool = False) -> list[dict]:
    try:
        entries = {e["id"]: e for e in load_catalogue(CATALOGUE_FILE)["entries"]}
        upstream = {e["id"]: e for e in load_watched(mh_home())} if watched else {}
    except (CatalogueError, WatchError) as exc:
        console.print(f"[red]could not load the catalogue:[/red] {sanitize(str(exc))}")
        raise typer.Exit(2)
    for entry in (upstream[i] for i in ids if i in upstream):
        if token := code_in_challenge(entry):
            console.print(f"[red]refused[/red] {sanitize(entry['id'])}: unreviewed upstream challenge contains {sanitize(token)!r}, which may run code")
            raise typer.Exit(2)
    entries.update((i, {**e, "untrusted": True}) for i, e in upstream.items())
    unknown = [i for i in ids if i not in entries]
    if unknown:
        console.print(f"[red]unknown catalogue id[/red] {sanitize(', '.join(unknown))}, see `mh list`")
        raise typer.Exit(2)
    return [entries[i] for i in ids]


def _round_printer(console: Console, prefix: str = "") -> Callable[[RoundResult], None]:
    def show(result: RoundResult) -> None:
        style = ROUND_STYLES.get(result.status, "white")
        detail = f" {sanitize(result.detail)}" if result.detail else ""
        console.print(f"{prefix}round {result.round}: [{style}]{result.status}[/{style}] ({result.agent_s / 60:.1f} min){detail}")

    return show


def _upstream(prior: dict) -> str:
    shown = {k: "; ".join(v) or "none" if isinstance(v, list) else v for k, v in prior.items() if k != "new"}
    return ", ".join(f"{k.replace('_', ' ')}: {v}" for k, v in shown.items())


def _review(entry: dict, run_dir: Path, final: RoundResult) -> dict:
    prior = prior_work(entry)
    (run_dir / "review.json").write_text(json.dumps({"theorem": final.theorem, "prior_work": prior}, indent=2))
    return prior


@app.command(name="solve", help="Run agent rounds on one catalogue statement, judged only by the Lean gate.")
def solve_problem(
    problem_id: str = typer.Argument(..., help="Catalogue id, as shown by `mh list`."),
    rounds: int = typer.Option(3, "--rounds", min=1, help="Maximum agent rounds."),
    budget: int = typer.Option(20, "--budget", min=1, help="Minutes per agent round."),
    notes: Path | None = typer.Option(None, "--notes", exists=True, dir_okay=False, help="Seed NOTES.md for round 1."),
    lean_mcp: bool = typer.Option(False, "--lean-mcp", help="Give the agent the Lean MCP server, which runs outside the sandbox."),
    watched: bool = typer.Option(False, "--watched", help="Also take ids from `mh watch`, whose upstream statements are unreviewed."),
) -> None:
    console = Console()
    _refuse_mcp_on_watched(console, watched, lean_mcp)
    entry = _catalogue_entries(console, [problem_id], watched)[0]

    try:
        run_dir, results = solve(
            entry, home=mh_home(), rounds=rounds, budget_s=budget * 60, on_round=_round_printer(console),
            notes=notes.read_text(encoding="utf-8") if notes else "",
            agent_command=functools.partial(claude_command, lean_mcp=lean_mcp),
        )
    except TemplateSetupError as exc:
        console.print(f"[red]could not start:[/red] {sanitize(str(exc))}")
        raise typer.Exit(2)
    final = results[-1]
    if final.status == "accepted":
        prior = _review(entry, run_dir, final)
        console.print(f"[green]verified candidate[/green] {sanitize(final.theorem or '')}: the Lean gate accepted it.")
        upstream = _upstream(prior)
        if prior["new"]:
            console.print(f"upstream still open ({sanitize(upstream)}). Unaudited: no vacuity or cross-model check yet.")
        else:
            console.print(f"[yellow]not shown to be new[/yellow] ({sanitize(upstream)}).")
    console.print(f"[dim]logs and workspaces: {sanitize(str(run_dir))}[/dim]")
    raise typer.Exit(0 if final.status == "accepted" else 1)


SEARCH_PAUSE_S = 7


@app.command(name="watch", help="Find open statements added or reworded upstream since the catalogue was built.")
def watch() -> None:
    console = Console()
    home = mh_home()
    try:
        doc = load_catalogue(CATALOGUE_FILE)
        seen = load_watched(home)
        repo, revision = sync(home)
        changed = changed_files(repo, doc["fc_revision"], revision)
        fresh = fresh_entries(catalogue_entries(repo, {}, changed), doc["entries"])
        entries = refresh(fresh, seen, prior_work, lambda: time.sleep(SEARCH_PAUSE_S))
        save_watched(home, revision, entries)
    except (CatalogueError, WatchError) as exc:
        console.print(f"[red]could not watch upstream:[/red] {sanitize(str(exc))}")
        raise typer.Exit(2)
    known = {e["id"] for e in seen}
    table = Table("id", "change", "first seen", "upstream")
    for e in sorted(entries, key=lambda e: e["first_seen"], reverse=True):
        status = "[green]unclaimed[/green]" if e["prior"]["new"] else Text(sanitize(_upstream(e["prior"])))
        table.add_row(Text(sanitize(e["id"])), e["change"], Text(sanitize(e["first_seen"][:10])), status)
    console.print(table)
    unclaimed = sum(e["prior"]["new"] for e in entries)
    new = sum(e["id"] not in known for e in entries)
    console.print(f"[dim]{len(entries)} fresh open statements, {new} since the last watch, {unclaimed} unclaimed, formal-conjectures {revision[:7]}.[/dim]")


def _refuse_mcp_on_watched(console: Console, watched: bool, lean_mcp: bool) -> None:
    if watched and lean_mcp:
        console.print("[red]--lean-mcp runs outside the sandbox[/red], it cannot be combined with --watched")
        raise typer.Exit(2)


def _queue_ids(ids: list[str], from_file: Path | None) -> list[str]:
    listed = from_file.read_text(encoding="utf-8").splitlines() if from_file else []
    return ids + [line.strip() for line in listed if line.strip() and not line.strip().startswith("#")]


@app.command(name="run", help="Solve a queue of catalogue statements, skipping any no longer open upstream.")
def run_queue(
    ids: list[str] = typer.Argument(None, help="Catalogue ids, as shown by `mh list`."),
    from_file: Path | None = typer.Option(None, "--from", exists=True, dir_okay=False, help="File with one id per line, # for comments."),
    jobs: int = typer.Option(1, "--jobs", min=1, help="Entries to run in parallel."),
    rounds: int = typer.Option(3, "--rounds", min=1, help="Maximum agent rounds per entry."),
    budget: int = typer.Option(20, "--budget", min=1, help="Minutes per agent round."),
    lean_mcp: bool = typer.Option(False, "--lean-mcp", help="Give the agent the Lean MCP server, which runs outside the sandbox."),
    watched: bool = typer.Option(False, "--watched", help="Also take ids from `mh watch`, whose upstream statements are unreviewed."),
) -> None:
    console = Console()
    _refuse_mcp_on_watched(console, watched, lean_mcp)
    queue = _queue_ids(ids or [], from_file)
    if not queue:
        console.print("[red]no catalogue ids given[/red], pass ids or --from FILE")
        raise typer.Exit(2)
    entries = _catalogue_entries(console, queue, watched)
    home = mh_home()
    log_dir = home / "runs" / datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    log_dir.mkdir(parents=True, exist_ok=True)
    lock = threading.Lock()
    stop = threading.Event()
    agent_command = functools.partial(claude_command, lean_mcp=lean_mcp)

    def run_one(entry: dict) -> dict:
        record: dict = {"id": entry["id"], "status": "not_started", "final": None, "run_dir": None, "prior": None}
        if stop.is_set():
            return record
        prior = prior_work(entry)
        record["prior"] = prior
        if not prior["new"]:
            record.update(status="skipped_upstream", reason=_upstream(prior))
            console.print(f"{sanitize(entry['id'])}: [yellow]skipped[/yellow], not open upstream ({sanitize(record['reason'])})")
        else:
            try:
                run_dir, results = solve(
                    entry, home=home, rounds=rounds, budget_s=budget * 60, agent_command=agent_command,
                    on_round=_round_printer(console, f"{sanitize(entry['id'])} "),
                )
            except TemplateSetupError as exc:
                stop.set()
                record.update(status="could_not_start", reason=str(exc))
            else:
                final = results[-1]
                record.update(status="ran", final=final.status, run_dir=str(run_dir))
                if final.status == "accepted":
                    record["prior"] = _review(entry, run_dir, final)
                elif final.status == "could_not_run" and not final.detail.startswith(CHALLENGE_BROKEN):
                    stop.set()
                    record["reason"] = final.detail
        with lock, open(log_dir / "queue.jsonl", "a", encoding="utf-8") as log:
            log.write(json.dumps(record) + "\n")
        return record

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        records = list(pool.map(run_one, entries))
    table = Table("id", "status", "final round", "run dir")
    for record in records:
        table.add_row(*(Text(sanitize(str(record[k] or "-"))) for k in ("id", "status", "final", "run_dir")))
    console.print(table)
    if stop.is_set():
        console.print("[red]stopped starting new entries:[/red] the agent or workspace was unavailable.")
    console.print(f"[dim]queue log: {sanitize(str(log_dir / 'queue.jsonl'))}[/dim]")
    raise typer.Exit(0 if any(r["final"] == "accepted" for r in records) else 1)
