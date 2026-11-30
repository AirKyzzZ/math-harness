import json
import threading

from typer.testing import CliRunner

from math_harness import cli
from math_harness.solve.loop import RoundResult

OPEN = {"fc_category": "research open", "new": True}


def setup(tmp_path, monkeypatch, ids, outcome=lambda entry: RoundResult(1, "no_solution", "", None, 1.0, None)):
    entries = [{"id": i, "score": 1.0, "signals": {"track": "open"}, "challenge": "c"} for i in ids]
    path = tmp_path / "catalogue.json"
    path.write_text(json.dumps({"entries": entries}))
    monkeypatch.setattr(cli, "CATALOGUE_FILE", path)
    monkeypatch.setenv("MH_HOME", str(tmp_path / "home"))
    started: list[str] = []

    def fake_solve(entry, *, home, rounds, budget_s, on_round, **kw):
        started.append(entry["id"])
        result = outcome(entry)
        on_round(result)
        run_dir = tmp_path / "runs" / entry["id"]
        run_dir.mkdir(parents=True)
        return run_dir, [result]

    monkeypatch.setattr(cli, "solve", fake_solve)
    monkeypatch.setattr(cli, "prior_work", lambda entry: OPEN)
    return started


def invoke(*args):
    return CliRunner().invoke(cli.app, ["run", *args], env={"COLUMNS": "200"})


def queue_log(tmp_path):
    [log] = (tmp_path / "home" / "runs").glob("*/queue.jsonl")
    return [json.loads(line) for line in log.read_text().splitlines()]


def test_run_skips_entries_no_longer_open_upstream(tmp_path, monkeypatch):
    started = setup(tmp_path, monkeypatch, ["erdos_1", "erdos_2", "erdos_3"])
    upstream = {"erdos_1": {"fc_category": "research solved", "new": False}, "erdos_2": {"fc_category": "unknown", "new": False}}
    monkeypatch.setattr(cli, "prior_work", lambda entry: upstream.get(entry["id"], OPEN))
    result = invoke("erdos_1", "erdos_2", "erdos_3")
    assert started == ["erdos_3"]
    records = {r["id"]: r for r in queue_log(tmp_path)}
    assert records["erdos_1"]["status"] == "skipped_upstream" and "research solved" in records["erdos_1"]["reason"]
    assert records["erdos_2"]["status"] == "skipped_upstream"
    assert records["erdos_3"]["status"] == "ran" and records["erdos_3"]["final"] == "no_solution"
    assert result.exit_code == 1


def test_run_records_review_after_accepted_round(tmp_path, monkeypatch):
    setup(tmp_path, monkeypatch, ["erdos_1"], lambda entry: RoundResult(1, "accepted", "", "E.erdos_1", 1.0, 1.0))
    result = invoke("erdos_1")
    assert result.exit_code == 0
    [record] = queue_log(tmp_path)
    assert record["final"] == "accepted" and record["prior"] == OPEN
    assert (tmp_path / "runs" / "erdos_1" / "review.json").is_file()


def test_run_runs_jobs_in_parallel(tmp_path, monkeypatch):
    barrier = threading.Barrier(2, timeout=5)

    def outcome(entry):
        barrier.wait()
        return RoundResult(1, "no_solution", "", None, 1.0, None)

    started = setup(tmp_path, monkeypatch, ["erdos_1", "erdos_2"], outcome)
    result = invoke("erdos_1", "erdos_2", "--jobs", "2")
    assert result.exit_code == 1 and sorted(started) == ["erdos_1", "erdos_2"]
    assert len(queue_log(tmp_path)) == 2


def test_run_stops_starting_entries_when_agent_unavailable(tmp_path, monkeypatch):
    started = setup(
        tmp_path, monkeypatch, ["erdos_1", "erdos_2", "erdos_3"],
        lambda entry: RoundResult(1, "could_not_run", "usage limit reached", None, 1.0, None),
    )
    result = invoke("erdos_1", "erdos_2", "erdos_3")
    assert started == ["erdos_1"]
    assert [r["id"] for r in queue_log(tmp_path)] == ["erdos_1"]
    assert "stopped starting new entries" in result.stdout


def test_run_keeps_going_when_a_challenge_does_not_compile(tmp_path, monkeypatch):
    started = setup(
        tmp_path, monkeypatch, ["erdos_1", "erdos_2"],
        lambda entry: RoundResult(1, "could_not_run", "challenge does not compile: error", None, 0.0, None),
    )
    invoke("erdos_1", "erdos_2")
    assert started == ["erdos_1", "erdos_2"]


def test_run_reads_ids_from_file(tmp_path, monkeypatch):
    started = setup(tmp_path, monkeypatch, ["erdos_1", "erdos_2", "erdos_3"])
    queue = tmp_path / "queue.txt"
    queue.write_text("# todo\nerdos_2\n\n  erdos_3  \n# erdos_9\n")
    invoke("erdos_1", "--from", str(queue))
    assert started == ["erdos_1", "erdos_2", "erdos_3"]


def test_run_unknown_id_fails_before_starting(tmp_path, monkeypatch):
    started = setup(tmp_path, monkeypatch, ["erdos_1"])
    result = invoke("erdos_1", "erdos_999")
    assert result.exit_code == 2 and "erdos_999" in result.stdout
    assert started == [] and not (tmp_path / "home" / "runs").exists()


def test_run_without_ids_exits_2(tmp_path, monkeypatch):
    setup(tmp_path, monkeypatch, ["erdos_1"])
    assert invoke().exit_code == 2
