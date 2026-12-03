import sys

import pytest
from typer.testing import CliRunner

from math_harness import cli
from math_harness.gates.lean_gate import SandboxUnavailable
from math_harness.process import run_command
from math_harness.solve import sandbox
from math_harness.solve.sandbox import sandbox_runner, sandboxed

SCRIPT = """
import pathlib, socket, sys
def attempt(f):
    try:
        f()
        return "ok"
    except OSError:
        return "denied"
print(attempt(lambda: pathlib.Path("inside").write_text("x")), attempt(lambda: pathlib.Path(sys.argv[1]).write_text("x")),
      attempt(lambda: socket.create_connection(("127.0.0.1", int(sys.argv[2])), 2)))
"""


@pytest.mark.skipif(sys.platform != "darwin", reason="sandbox-exec is macOS only")
def test_sandbox_blocks_network_and_outside_writes(tmp_path):
    import socket

    work = tmp_path / "work"
    work.mkdir()
    server = socket.create_server(("127.0.0.1", 0))
    args = [sys.executable, "-c", SCRIPT, str(tmp_path / "outside"), str(server.getsockname()[1])]
    assert run_command(args, work, 30).stdout.split() == ["ok", "ok", "ok"]
    (tmp_path / "outside").unlink()
    assert sandbox_runner(run_command)(args, work, 30).stdout.split() == ["ok", "denied", "denied"]
    assert not (tmp_path / "outside").exists()


def test_no_sandbox_is_a_refusal(tmp_path, monkeypatch):
    monkeypatch.setattr(sandbox.shutil, "which", lambda *a, **k: None)
    with pytest.raises(SandboxUnavailable):
        sandboxed(["lean"], tmp_path)


def test_watched_cannot_use_the_unsandboxed_mcp():
    for command in (["solve", "x"], ["run", "x"]):
        result = CliRunner().invoke(cli.app, [*command, "--watched", "--lean-mcp"], env={"COLUMNS": "200"})
        assert result.exit_code == 2 and "cannot be combined" in result.output
