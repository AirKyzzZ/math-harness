import json
import shutil
import sys
from pathlib import Path

from math_harness.gates.lean_gate import SandboxUnavailable
from math_harness.process import CommandResult, CommandRunner


def sandboxed(args: list[str], cwd: Path) -> list[str]:
    work = str(cwd.resolve())
    if sys.platform == "darwin" and (tool := shutil.which("sandbox-exec", path="/usr/bin")):
        profile = (
            "(version 1)(allow default)(deny network*)(deny file-write*)(deny appleevent-send)(deny mach-lookup)(deny signal (target others))"
            f'(allow file-write* (subpath {json.dumps(work, ensure_ascii=False)}) (literal "/dev/null"))'
        )
        return [tool, "-p", profile, *args]
    if sys.platform.startswith("linux") and (tool := shutil.which("bwrap")):
        return [
            tool, "--die-with-parent", "--unshare-all", "--new-session", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
            "--tmpfs", "/tmp", "--bind", work, work, "--chdir", work, *args,
        ]
    raise SandboxUnavailable("no sandbox to compile an unreviewed upstream statement; refusing to run it")


def sandbox_runner(runner: CommandRunner) -> CommandRunner:
    def run(args, cwd, timeout_s=None, env=None) -> CommandResult:
        return runner(sandboxed(list(args), cwd), cwd, timeout_s, env)

    return run
