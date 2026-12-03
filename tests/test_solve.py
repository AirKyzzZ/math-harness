import json
import stat

import pytest

from math_harness.gates.lean_gate import GateCouldNotStart, LeanVerdict, SandboxUnavailable
from math_harness.process import CommandResult
from math_harness.solve.agents import agent_unavailable, claude_command
from math_harness.solve.loop import has_open_goals, solve, theorem_name

CHALLENGE = "import Mathlib\n\nnamespace E\n\ntheorem erdos_1 : 1 = 1 := by\n  sorry\n\nend E\n"
PROOF = "import Mathlib\n\nnamespace E\n\ntheorem erdos_1 : 1 = 1 := by\n  rfl\n\nend E\n"
ENTRY = {"id": "erdos_1", "statement": ": 1 = 1", "challenge": CHALLENGE, "challenge_neg": None}


def verdict(accepted, step=None):
    return LeanVerdict(accepted, False, step, "detail", ["lake"], "tc", 3.0, {})


class Agent:
    def __init__(self, writes=None, returncode=0, stderr="", compile_code=0, challenge_code=0):
        self.writes = list(writes or [])
        self.compile_code = compile_code
        self.challenge_code = challenge_code
        self.returncode = returncode
        self.stderr = stderr
        self.cwds = []

    def __call__(self, args, cwd, timeout_s=None, env=None):
        if args[:2] == ["lake", "update"] or args[:3] == ["lake", "exe", "cache"]:
            return CommandResult(list(args), 0, "", "", 0.0, False)
        if args[:3] == ["lake", "env", "lean"]:
            if args[3].startswith("Challenge"):
                return CommandResult(list(args), self.challenge_code, "Challenge.lean:7:4: error: Invalid field", "", 1.0, False)
            out = "Solution.lean:3:2: error: unsolved goals" if self.compile_code else ""
            return CommandResult(list(args), self.compile_code, out, "", 1.0, False)
        self.cwds.append(cwd)
        if self.writes:
            files = self.writes.pop(0)
            for name, text in files.items():
                (cwd / name).write_text(text)
        return CommandResult(list(args), self.returncode, '{"type":"result"}', self.stderr, 5.0, False)


class Gate:
    def __init__(self, *verdicts):
        self.verdicts = list(verdicts)
        self.calls = []
        self.challenges = []

    def __call__(self, challenge, solution, names, origin, **kw):
        self.calls.append((challenge.name, solution.name, names, origin))
        self.challenges.append((challenge.parent.name, challenge.read_text()))
        v = self.verdicts.pop(0)
        if isinstance(v, Exception):
            raise v
        return v


@pytest.fixture
def home(fake_template):
    (fake_template.template / ".lake" / "packages").mkdir(parents=True)
    return fake_template.home


def test_theorem_name_uses_the_challenge_namespace():
    assert theorem_name("erdos_1", CHALLENGE) == "E.erdos_1"
    assert theorem_name("OEIS/1:conjecture", "theorem conjecture : True := by sorry") == "conjecture"
    inlined = "section\nnamespace SimpleGraph\ndef d := 1\nend SimpleGraph\nend\n\nnamespace A.B\n\ntheorem t.v : True := by\n  sorry\n\nend A.B\n"
    assert theorem_name("W/C:t.v", inlined) == "A.B.t.v"


def test_sorry_in_comments_does_not_count_but_real_sorry_does():
    assert not has_open_goals("-- no sorry here\n/- sorry -/\ntheorem t : True := trivial")
    assert has_open_goals("theorem t : True := by\n  sorry")


def test_accepted_on_round_two_stops_and_carries_notes(home):
    agent = Agent(writes=[{"NOTES.md": "tried simp"}, {"Solution.lean": PROOF}])
    gate = Gate(verdict(True))
    run_dir, results = solve(ENTRY, home=home, rounds=3, runner=agent, gate=gate, max_sessions=1)
    assert [r.status for r in results] == ["no_solution", "accepted"]
    assert gate.calls == [("Challenge.lean", "Solution.lean", ["E.erdos_1"], "own")]
    assert (agent.cwds[1] / "NOTES.md").read_text() == "tried simp"
    assert len((run_dir / "rounds.jsonl").read_text().splitlines()) == 2


def test_workspace_has_frozen_challenge_shared_packages_and_no_logs(home):
    agent = Agent()
    run_dir, _ = solve(ENTRY, home=home, rounds=1, runner=agent, gate=Gate())
    work = agent.cwds[0]
    assert not (work / "Challenge.lean").stat().st_mode & stat.S_IWUSR
    packages = (home / "template" / ".lake" / "packages").resolve().as_posix()
    assert f'packagesDir = "{packages}"' in (work / "lakefile.toml").read_text()
    assert json.loads((work / "lake-manifest.json").read_text())["packagesDir"] == packages
    assert not list(work.glob("*.jsonl")) and (run_dir / "round1" / "agent.jsonl").is_file()


def test_quota_error_stops_the_loop_as_could_not_run(home):
    agent = Agent(returncode=1, stderr="Claude AI usage limit reached")
    _, results = solve(ENTRY, home=home, rounds=3, runner=agent, gate=Gate())
    assert [r.status for r in results] == ["could_not_run"]


def test_gate_rejection_and_could_not_check_are_distinct(home):
    agent = Agent(writes=[{"Solution.lean": PROOF}, {"Solution.lean": PROOF}])
    gate = Gate(verdict(False, "check_axioms"), GateCouldNotStart("timed out"))
    _, results = solve(ENTRY, home=home, rounds=2, runner=agent, gate=gate, max_sessions=1)
    assert [r.status for r in results] == ["rejected", "could_not_check"]


def test_negation_is_checked_against_the_negated_challenge(home):
    neg = CHALLENGE.replace("erdos_1 :", "erdos_1_neg :")
    entry = {**ENTRY, "challenge_neg": neg}
    agent = Agent(writes=[{"SolutionNeg.lean": neg.replace("sorry", "rfl")}])
    gate = Gate(verdict(True))
    _, results = solve(entry, home=home, rounds=1, runner=agent, gate=gate)
    assert results[0].status == "accepted"
    assert gate.calls[0][:3] == ("ChallengeNeg.lean", "SolutionNeg.lean", ["E.erdos_1_neg"])


def test_claude_command_disables_web_and_uses_dont_ask(tmp_path):
    command = claude_command(tmp_path)
    assert "--permission-mode" in command and command[command.index("--permission-mode") + 1] == "dontAsk"
    tools = command[command.index("--tools") + 1]
    assert "WebFetch" not in tools and "WebSearch" not in tools


def test_agent_unavailable_only_on_failure():
    assert agent_unavailable(0, "", "usage limit") is None
    assert agent_unavailable(1, "", "Error: usage limit reached") == "Error: usage limit reached"
    assert agent_unavailable(1, "", "some lean error") is None


def test_claude_permissions_are_scoped(tmp_path):
    packages = tmp_path / "pkgs"
    command = claude_command(tmp_path, packages=packages)
    allowed = command[command.index("--allowedTools") + 1 : command.index("--disallowedTools")]
    assert "Bash(lake:*)" not in allowed and "Bash(find:*)" not in allowed and "Bash(sed:*)" not in allowed
    assert "Bash(lake env lean:*)" in allowed
    assert "Read" not in allowed and "Edit" not in allowed and "Write" not in allowed
    assert f"Read(/{packages.as_posix()}/**)" in allowed and "Edit(./**)" in allowed and "Grep" not in allowed
    disallowed = command[command.index("--disallowedTools") + 1 : command.index("--permission-mode")]
    assert {"WebFetch", "WebSearch"} <= set(disallowed)


def test_solution_that_does_not_compile_is_rejected_without_the_gate(home):
    agent = Agent(writes=[{"Solution.lean": PROOF}], compile_code=1)
    gate = Gate()
    _, results = solve(ENTRY, home=home, rounds=1, runner=agent, gate=gate)
    assert results[0].status == "rejected" and results[0].detail.startswith("compile: Solution.lean:3:2: error")
    assert gate.calls == []


def test_gate_reads_the_catalogue_challenge_not_the_workspace_copy(home):
    def tamper(args, cwd, timeout_s=None, env=None):
        if args[:1] == ["claude"]:
            (cwd / "Challenge.lean").chmod(0o644)
            (cwd / "Challenge.lean").write_text(CHALLENGE.replace("1 = 1", "True"))
            (cwd / "Solution.lean").write_text(PROOF)
        return CommandResult(list(args), 0, "", "", 1.0, False)
    gate = Gate(verdict(False, "compare"))
    solve(ENTRY, home=home, rounds=1, runner=tamper, gate=gate, agent_command=lambda a, **k: ["claude"])
    assert gate.challenges == [("reference", CHALLENGE)]


def test_notes_seed_the_first_round(home):
    agent = Agent()
    solve(ENTRY, home=home, rounds=1, runner=agent, gate=Gate(), notes="try n = pqr")
    assert (agent.cwds[0] / "NOTES.md").read_text() == "try n = pqr"


def test_challenge_that_does_not_compile_stops_before_the_agent(home):
    agent = Agent(challenge_code=1)
    _, results = solve(ENTRY, home=home, rounds=3, runner=agent, gate=Gate())
    assert [r.status for r in results] == ["could_not_run"]
    assert "Invalid field" in results[0].detail and agent.cwds == []


def test_early_exit_continues_in_the_same_workspace_and_files_carry_over(home):
    agent = Agent(writes=[{"search.py": "print(1)"}, {}, {}, {}, {}])
    kickoffs = []
    def command(attempt, **kw):
        kickoffs.append(kw.get("kickoff", "start"))
        return ["claude"]
    solve(ENTRY, home=home, rounds=2, runner=agent, gate=Gate(), agent_command=command, max_sessions=2)
    assert len(kickoffs) == 4 and kickoffs[1].startswith("You stopped")
    assert agent.cwds[0] == agent.cwds[1] != agent.cwds[2]
    assert (agent.cwds[2] / "search.py").read_text() == "print(1)"


def test_bash_is_sandboxed_and_lean_mcp_is_opt_in(tmp_path):
    command = claude_command(tmp_path, sandbox=True)
    settings = json.loads(command[command.index("--settings") + 1])
    assert settings["sandbox"]["failIfUnavailable"]
    assert settings["sandbox"]["enabled"] and not settings["sandbox"]["allowUnsandboxedCommands"]
    assert "--mcp-config" not in command and "mcp__lean" not in command
    with_mcp = claude_command(tmp_path, lean_mcp=True)
    assert "--mcp-config" in with_mcp and "mcp__lean" in with_mcp


def test_agent_written_settings_are_not_loaded_or_kept(home, tmp_path):
    command = claude_command(tmp_path)
    assert command[command.index("--setting-sources") + 1] == ""
    assert "Write(./.claude/**)" in command
    agent = Agent(writes=[{".claude": "x"}, {}])
    seen = []
    def command_fn(attempt, **kw):
        seen.append((attempt / ".claude").exists())
        return ["claude"]
    solve(ENTRY, home=home, rounds=1, runner=agent, gate=Gate(), agent_command=command_fn, max_sessions=2)
    assert seen == [False, False]


def test_untrusted_entries_compile_in_the_sandbox_and_never_use_the_own_gate(home, monkeypatch):
    monkeypatch.setattr("math_harness.solve.sandbox.sandboxed", lambda args: ["box", *args])
    agent, lean = Agent(writes=[{"Solution.lean": PROOF}]), []
    def runner(args, cwd, timeout_s=None, env=None):
        if "lean" in args:
            lean.append(args[0])
            args = args[1:]
        return agent(args, cwd, timeout_s, env)
    gate = Gate(SandboxUnavailable("no bwrap"))
    _, results = solve({**ENTRY, "untrusted": True}, home=home, rounds=1, runner=runner, gate=gate, max_sessions=1)
    assert lean == ["box", "box"] and gate.calls[0][3] == "untrusted" and results[0].status == "could_not_check"
