import shutil
import sys

from math_harness.gates.lean_gate import SandboxUnavailable
from math_harness.process import CommandResult, CommandRunner


def sandboxed(args: list[str]) -> list[str]:
    if sys.platform == "darwin" and (tool := shutil.which("sandbox-exec", path="/usr/bin")):
        profile = (
            "(version 1)(allow default)(deny network*)(deny file-write*)(deny appleevent-send)(deny mach-lookup)(deny signal (target others))"
            '(allow file-write* (literal "/dev/null"))'
        )
        return [tool, "-p", profile, *args]
    raise SandboxUnavailable("no sandbox to compile an unreviewed upstream statement; refusing to run it")


def sandbox_runner(runner: CommandRunner) -> CommandRunner:
    def run(args, cwd, timeout_s=None, env=None) -> CommandResult:
        return runner(sandboxed(list(args)), cwd, timeout_s, env)

    return run
