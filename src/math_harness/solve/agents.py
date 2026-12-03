import json
import re
from pathlib import Path

from math_harness.process import IS_WINDOWS

KICKOFF = "Read PROMPT.md in the current directory and follow it exactly. Start now."
CONTINUE = (
    "You stopped before your time budget ran out and the target is not proved. Re-read PROMPT.md and NOTES.md, "
    "then keep working: try an approach NOTES.md does not already rule out, and keep NOTES.md and Solution.lean updated."
)
SAFE_COMMANDS = [
    "Bash(lake env lean:*)", "Bash(lake build:*)", "Bash(ls:*)", "Bash(grep:*)", "Bash(rg:*)",
    "Bash(head:*)", "Bash(tail:*)", "Bash(wc:*)", "Bash(python3:*)",
]
SANDBOX = {"sandbox": {"enabled": True, "failIfUnavailable": True, "autoAllowBashIfSandboxed": True, "allowUnsandboxedCommands": False}}
UNAVAILABLE = re.compile(
    r"usage limit|rate limit|quota|credit balance|not logged in|authentication|invalid api key|please run /login",
    re.IGNORECASE,
)


def claude_command(
    attempt: Path,
    model: str | None = None,
    packages: Path | None = None,
    kickoff: str = KICKOFF,
    lean_mcp: bool = False,
    sandbox: bool = not IS_WINDOWS,
) -> list[str]:
    allowed = ["Read(./**)", "Edit(./**)", "Write(./**)", *SAFE_COMMANDS, *(["mcp__lean"] if lean_mcp else [])]
    if packages is not None:
        allowed.append(f"Read(/{packages.as_posix()}/**)")
    command = [
        "claude", "-p", kickoff,
        "--output-format", "stream-json", "--verbose",
        "--strict-mcp-config",
        "--tools", "Bash,Read,Edit,Write,Glob,Grep",
        "--allowedTools", *allowed,
        "--disallowedTools", "WebFetch", "WebSearch", "Task", "Edit(./.claude/**)", "Write(./.claude/**)",
        "--permission-mode", "dontAsk",
        "--setting-sources", "",
        "--no-session-persistence",
    ]
    if lean_mcp:
        # the lean MCP server runs outside the Bash sandbox and elaborates agent code, including #eval IO
        command += ["--mcp-config", str(attempt / ".mcp.json")]
    if sandbox:
        command += ["--settings", json.dumps(SANDBOX)]
    if model:
        command += ["--model", model]
    return command


def agent_unavailable(returncode: int, stdout: str, stderr: str) -> str | None:
    if returncode == 0:
        return None
    tail = (stderr[-4000:] + "\n" + stdout[-4000:]).strip()
    match = UNAVAILABLE.search(tail)
    return tail.splitlines()[-1][:300] if match and tail else None
