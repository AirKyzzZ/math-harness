import re
from pathlib import Path

KICKOFF = "Read PROMPT.md in the current directory and follow it exactly. Start now."
CONTINUE = (
    "You stopped before your time budget ran out and the target is not proved. Re-read PROMPT.md and NOTES.md, "
    "then keep working: try an approach NOTES.md does not already rule out, and keep NOTES.md and Solution.lean updated."
)
SAFE_COMMANDS = [
    "Bash(lake env lean:*)", "Bash(lake build:*)", "Bash(ls:*)", "Bash(grep:*)", "Bash(rg:*)",
    "Bash(head:*)", "Bash(tail:*)", "Bash(wc:*)", "Bash(python3:*)",
]
UNAVAILABLE = re.compile(
    r"usage limit|rate limit|quota|credit balance|not logged in|authentication|invalid api key|please run /login",
    re.IGNORECASE,
)


def claude_command(
    attempt: Path, model: str | None = None, packages: Path | None = None, kickoff: str = KICKOFF
) -> list[str]:
    allowed = ["Read(./**)", "Edit(./**)", "Write(./**)", "mcp__lean", *SAFE_COMMANDS]
    if packages is not None:
        allowed.append(f"Read(/{packages.as_posix()}/**)")
    command = [
        "claude", "-p", kickoff,
        "--output-format", "stream-json", "--verbose",
        "--mcp-config", str(attempt / ".mcp.json"), "--strict-mcp-config",
        "--tools", "Bash,Read,Edit,Write,Glob,Grep",
        "--allowedTools", *allowed,
        "--disallowedTools", "WebFetch", "WebSearch", "Task",
        "--permission-mode", "dontAsk",
        "--setting-sources", "project",
        "--no-session-persistence",
    ]
    if model:
        command += ["--model", model]
    return command


def agent_unavailable(returncode: int, stdout: str, stderr: str) -> str | None:
    if returncode == 0:
        return None
    tail = (stderr[-4000:] + "\n" + stdout[-4000:]).strip()
    match = UNAVAILABLE.search(tail)
    return tail.splitlines()[-1][:300] if match and tail else None
