from pathlib import Path
import os
import subprocess
import sys
import time

import pytest

from math_harness.process import run_command


def test_timeout_kills_grandchildren_holding_the_pipes(tmp_path):
    start = time.monotonic()
    result = run_command(["sh", "-c", "sleep 30 & sleep 30"], tmp_path, timeout_s=1)
    assert time.monotonic() - start < 5
    assert result.timed_out and result.returncode == -1


def test_timeout_leaves_no_surviving_grandchild(tmp_path):
    pidfile = tmp_path / "pid"
    run_command(["sh", "-c", f"sleep 30 & echo $! > {pidfile}; wait"], tmp_path, timeout_s=1)
    pid = int(pidfile.read_text())
    deadline = time.monotonic() + 3
    while time.monotonic() < deadline:
        try:
            os.kill(pid, 0)
        except ProcessLookupError:
            return
        time.sleep(0.1)
    os.kill(pid, 9)
    raise AssertionError("grandchild survived the timeout")


def test_missing_executable_returns_127(tmp_path):
    result = run_command(["definitely-not-a-binary"], tmp_path)
    assert result.returncode == 127 and "definitely-not-a-binary" in result.stderr


def test_captures_output(tmp_path):
    result = run_command([sys.executable, "-c", "print('hi')"], tmp_path)
    assert result.returncode == 0 and result.stdout.strip() == "hi" and not result.timed_out


def alive(pid: int) -> bool:
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    return True


def test_timeout_is_bounded_when_a_descendant_escapes_the_group(tmp_path, monkeypatch):
    monkeypatch.setattr("math_harness.process.POST_KILL_GRACE_S", 1)
    pidfile = tmp_path / "pid"
    script = (
        "import subprocess,sys;"
        f"p=subprocess.Popen(['sleep','8'],start_new_session=True);open({str(pidfile)!r},'w').write(str(p.pid));"
        "import time;time.sleep(30)"
    )
    start = time.monotonic()
    result = run_command([sys.executable, "-c", script], tmp_path, timeout_s=1)
    elapsed = time.monotonic() - start
    if pidfile.exists():
        os.kill(int(pidfile.read_text()), 9)
    assert result.timed_out and result.returncode == -1
    assert elapsed < 5


def test_interrupt_kills_the_process_group(tmp_path, monkeypatch):
    seen = []

    def interrupted(self, *a, **kw):
        seen.append(self.pid)
        raise KeyboardInterrupt

    monkeypatch.setattr(subprocess.Popen, "communicate", interrupted)
    with pytest.raises(KeyboardInterrupt):
        run_command(["sleep", "30"], tmp_path)
    assert seen and not alive(seen[0])


def test_invalid_utf8_output_is_replaced_not_raised(tmp_path):
    code = "import sys; sys.stdout.buffer.write(b'ok\\xff\\xfe'); sys.stderr.buffer.write(b'\\x80bad')"
    result = run_command([sys.executable, "-c", code], tmp_path)
    assert "�" in result.stdout and result.stdout.startswith("ok")
    assert "�" in result.stderr


def test_windows_kill_command_kills_the_whole_tree():
    from math_harness.process import windows_kill_command

    command = windows_kill_command(4242)
    assert command[0].lower().endswith("taskkill.exe") and "System32" in command[0]
    assert command[1:] == ["/T", "/F", "/PID", "4242"]


def test_windows_resolves_the_executable_against_the_child_path(tmp_path):
    from math_harness.process import resolve_executable

    bin_dir = tmp_path / "elan" / "bin"
    bin_dir.mkdir(parents=True)
    (bin_dir / "lake.exe").write_bytes(b"MZ")
    resolved = resolve_executable(["lake", "build"], {"PATH": str(bin_dir)}, windows=True, pathext=".EXE")
    assert resolved[1:] == ["build"] and Path(resolved[0]).parent == bin_dir


def test_posix_leaves_the_command_alone(tmp_path):
    from math_harness.process import resolve_executable

    assert resolve_executable(["lake", "build"], {"PATH": str(tmp_path)}, windows=False) == ["lake", "build"]


def test_windows_never_resolves_from_the_current_directory(tmp_path, monkeypatch):
    from math_harness.process import resolve_executable

    planted = tmp_path / "cwd"
    planted.mkdir()
    (planted / "lake.cmd").write_text("@echo off\n")
    monkeypatch.chdir(planted)
    bin_dir = tmp_path / "bin"
    bin_dir.mkdir()
    (bin_dir / "lake.exe").write_bytes(b"MZ")
    resolved = resolve_executable(["lake"], {"PATH": str(bin_dir)}, windows=True, pathext=".COM;.EXE;.BAT;.CMD")
    assert Path(resolved[0]).parent == bin_dir


def test_windows_resolution_prefers_pathext_order_within_a_directory(tmp_path):
    from math_harness.process import resolve_executable

    (tmp_path / "lake.cmd").write_text("x")
    (tmp_path / "lake.exe").write_bytes(b"MZ")
    resolved = resolve_executable(["lake"], {"PATH": str(tmp_path)}, windows=True, pathext=".EXE;.CMD")
    assert resolved[0] == str(tmp_path / "lake.exe")


def test_windows_resolution_ignores_relative_path_entries(tmp_path, monkeypatch):
    from math_harness.process import resolve_executable

    (tmp_path / "lake.exe").write_bytes(b"MZ")
    monkeypatch.chdir(tmp_path)
    assert resolve_executable(["lake"], {"PATH": "."}, windows=True, pathext=".EXE") == ["lake"]


@pytest.mark.skipif(os.name == "nt", reason="posix only")
def test_kill_leftovers_only_stops_detached_processes_in_the_directory(tmp_path):
    from math_harness.process import kill_leftovers

    work, other = tmp_path / "work", tmp_path / "work-other"
    (work / "sub").mkdir(parents=True)
    other.mkdir()
    code = "import subprocess;print(subprocess.Popen(['sleep','30'],start_new_session=True,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).pid)"
    inside = int(run_command([sys.executable, "-c", code], work / "sub").stdout)
    outside = int(run_command([sys.executable, "-c", code], other).stdout)
    try:
        assert kill_leftovers(work) == [inside]
        assert alive(outside)
    finally:
        os.kill(outside, 9)
