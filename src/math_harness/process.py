import os
import signal
import subprocess
import time
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Protocol

IS_WINDOWS = os.name == "nt"


def resolve_executable(
    args: Sequence[str], env: Mapping[str, str] | None, windows: bool = IS_WINDOWS, pathext: str | None = None
) -> list[str]:
    command = list(args)
    if not windows or env is None or not command or os.path.dirname(command[0]):
        return command
    # CreateProcess searches the parent's PATH, not the env given to Popen; never search the cwd
    extensions = [""] if Path(command[0]).suffix else []
    extensions += [e for e in (pathext or os.environ.get("PATHEXT", ".COM;.EXE;.BAT;.CMD")).lower().split(";") if e]
    for entry in env.get("PATH", "").split(os.pathsep):
        directory = Path(entry.strip('"'))
        if not directory.is_absolute():
            continue
        for ext in extensions:
            candidate = directory / f"{command[0]}{ext}"
            if candidate.is_file():
                return [str(candidate), *command[1:]]
    return command


POST_KILL_GRACE_S = 5


@dataclass(frozen=True)
class CommandResult:
    args: list[str]
    returncode: int
    stdout: str
    stderr: str
    duration_s: float
    timed_out: bool


class CommandRunner(Protocol):
    def __call__(
        self,
        args: Sequence[str],
        cwd: Path,
        timeout_s: float | None = None,
        env: Mapping[str, str] | None = None,
    ) -> CommandResult: ...


def _text(value: str | bytes | None) -> str:
    if value is None:
        return ""
    return value.decode(errors="replace") if isinstance(value, bytes) else value


def run_command(
    args: Sequence[str],
    cwd: Path,
    timeout_s: float | None = None,
    env: Mapping[str, str] | None = None,
) -> CommandResult:
    start = time.monotonic()
    try:
        proc = subprocess.Popen(
            resolve_executable(args, env),
            cwd=cwd,
            env=dict(env) if env is not None else None,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            encoding="utf-8",
            errors="replace",
            start_new_session=not IS_WINDOWS,
            creationflags=subprocess.CREATE_NEW_PROCESS_GROUP if IS_WINDOWS else 0,
        )
    except OSError as exc:
        return CommandResult(list(args), 127, "", f"{args[0]}: {exc}", time.monotonic() - start, False)
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s)
    except subprocess.TimeoutExpired:
        _kill_group(proc)
        try:
            stdout, stderr = proc.communicate(timeout=POST_KILL_GRACE_S)
        except subprocess.TimeoutExpired as exc:
            stdout, stderr = exc.stdout, exc.stderr
            for pipe in (proc.stdout, proc.stderr):
                if pipe is not None:
                    pipe.close()
        return CommandResult(list(args), -1, _text(stdout), _text(stderr), time.monotonic() - start, True)
    except BaseException:
        _kill_group(proc)
        raise
    return CommandResult(list(args), proc.returncode, stdout, stderr, time.monotonic() - start, False)


def windows_kill_command(pid: int) -> list[str]:
    taskkill = os.path.join(os.environ.get("SystemRoot", r"C:\Windows"), "System32", "taskkill.exe")
    return [taskkill, "/T", "/F", "/PID", str(pid)]


def _kill_group(proc: subprocess.Popen[str]) -> None:
    if IS_WINDOWS:
        subprocess.run(windows_kill_command(proc.pid), capture_output=True, check=False)
        proc.kill()
    else:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            proc.kill()
    proc.wait()


def _working_dirs() -> dict[int, str]:
    if os.path.isdir("/proc/self"):
        found = {}
        for entry in os.listdir("/proc"):
            if entry.isdigit():
                try:
                    found[int(entry)] = os.readlink(f"/proc/{entry}/cwd")
                except OSError:
                    continue
        return found
    listing = subprocess.run(
        ["lsof", "-w", "-a", "-d", "cwd", "-u", str(os.getuid()), "-Fpn"], capture_output=True, encoding="utf-8", errors="replace", check=False
    )
    found, pid = {}, 0
    for line in listing.stdout.splitlines():
        if line.startswith("p"):
            pid = int(line[1:])
        elif line.startswith("n"):
            found[pid] = line[1:]
    return found


def _has_terminal(pid: int) -> bool:
    tty = subprocess.run(["ps", "-o", "tty=", "-p", str(pid)], capture_output=True, text=True, check=False).stdout.strip()
    return bool(tty) and not tty.startswith("?")


def kill_leftovers(directory: Path) -> list[int]:
    if IS_WINDOWS:
        return []
    root = directory.resolve()
    killed = []
    # a killed parent can leave a child it had just forked, so rescan
    for _ in range(3):
        pids = [
            pid for pid, cwd in _working_dirs().items()
            if pid not in (os.getpid(), *killed) and Path(cwd).is_relative_to(root) and not _has_terminal(pid)
        ]
        if not pids:
            break
        for pid in pids:
            try:
                os.kill(pid, signal.SIGKILL)
                killed.append(pid)
            except (ProcessLookupError, PermissionError):
                continue
    return killed
