import dataclasses
import functools
import json
from enum import Enum
from pathlib import Path

import typer
from rich.console import Console
from rich.panel import Panel
from rich.table import Table
from rich.text import Text

from math_harness import __version__
from math_harness.catalogue.store import CATALOGUE_FILE, CatalogueError, load_catalogue
from math_harness.solve.agents import claude_command
from math_harness.solve.loop import RoundResult, solve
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


@app.command(name="solve", help="Run agent rounds on one catalogue statement, judged only by the Lean gate.")
def solve_problem(
    problem_id: str = typer.Argument(..., help="Catalogue id, as shown by `mh list`."),
    rounds: int = typer.Option(3, "--rounds", min=1, help="Maximum agent rounds."),
    budget: int = typer.Option(20, "--budget", min=1, help="Minutes per agent round."),
    notes: Path | None = typer.Option(None, "--notes", exists=True, dir_okay=False, help="Seed NOTES.md for round 1."),
    lean_mcp: bool = typer.Option(False, "--lean-mcp", help="Give the agent the Lean MCP server, which runs outside the sandbox."),
) -> None:
    console = Console()
    try:
        entries = {e["id"]: e for e in load_catalogue(CATALOGUE_FILE)["entries"]}
    except CatalogueError as exc:
        console.print(f"[red]could not load the catalogue:[/red] {sanitize(str(exc))}")
        raise typer.Exit(2)
    entry = entries.get(problem_id)
    if entry is None:
        console.print(f"[red]unknown catalogue id[/red] {sanitize(problem_id)}, see `mh list`")
        raise typer.Exit(2)
    styles = {"accepted": "green", "rejected": "red", "no_solution": "yellow", "could_not_check": "yellow", "could_not_run": "red"}

    def show(result: RoundResult) -> None:
        style = styles.get(result.status, "white")
        detail = f" {sanitize(result.detail)}" if result.detail else ""
        console.print(f"round {result.round}: [{style}]{result.status}[/{style}] ({result.agent_s / 60:.1f} min){detail}")

    try:
        run_dir, results = solve(
            entry, home=mh_home(), rounds=rounds, budget_s=budget * 60, on_round=show,
            notes=notes.read_text(encoding="utf-8") if notes else "",
            agent_command=functools.partial(claude_command, lean_mcp=lean_mcp),
        )
    except TemplateSetupError as exc:
        console.print(f"[red]could not start:[/red] {sanitize(str(exc))}")
        raise typer.Exit(2)
    final = results[-1]
    if final.status == "accepted":
        prior = prior_work(entry)
        (run_dir / "review.json").write_text(json.dumps({"theorem": final.theorem, "prior_work": prior}, indent=2))
        console.print(f"[green]verified candidate[/green] {sanitize(final.theorem or '')}: the Lean gate accepted it.")
        upstream = ", ".join(f"{k.replace('_', ' ')}: {v}" for k, v in prior.items() if k != "new")
        if prior["new"]:
            console.print(f"upstream still open ({sanitize(upstream)}). Unaudited: no vacuity or cross-model check yet.")
        else:
            console.print(f"[yellow]not shown to be new[/yellow] ({sanitize(upstream)}).")
    console.print(f"[dim]logs and workspaces: {sanitize(str(run_dir))}[/dim]")
    raise typer.Exit(0 if final.status == "accepted" else 1)

