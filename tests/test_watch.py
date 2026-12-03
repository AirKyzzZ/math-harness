import json
import subprocess
from datetime import datetime, timezone

import pytest
from typer.testing import CliRunner

from math_harness import cli
from math_harness.catalogue import watch
from math_harness.catalogue.watch import WatchError, changed_files, fresh_entries, load_watched, refresh, save_watched, sync


def entry(ident, statement="s", track="open"):
    return {"id": ident, "problem": ident, "statement": statement, "signals": {"track": track, "source": "W"}, "score": 1.0, "challenge": "c", "challenge_neg": None}


NEW = {"fc_category": "research open", "open_claims": [], "new": True}


def test_fresh_entries_are_added_reworded_or_reopened_open_statements():
    baseline = [entry("same"), entry("reworded"), entry("reopened", track="solved"), entry("settled on erdosproblems", track="formalize")]
    current = [entry("same"), entry("settled on erdosproblems"), entry("reworded", "t"), entry("reopened"), entry("added"), entry("settled", track="solved")]
    assert [(e["id"], e["change"]) for e in fresh_entries(current, baseline)] == [
        ("reworded", "reworded"), ("reopened", "added"), ("added", "added"),
    ]


def test_refresh_keeps_first_seen_unless_the_statement_changed_and_rechecks_prior_work():
    seen = [{**entry("a"), "first_seen": "old", "prior": NEW}, {**entry("b", "before"), "first_seen": "old", "prior": NEW}]
    claimed = {**NEW, "new": False}
    pauses = []
    now = datetime(2026, 12, 3, tzinfo=timezone.utc)
    out = refresh([entry("a"), entry("b")], seen, lambda e: claimed, lambda: pauses.append(1), now)
    assert [e["first_seen"] for e in out] == ["old", "2026-12-03T00:00:00+00:00"]
    assert all(e["prior"] == claimed for e in out) and len(pauses) == 1


def test_damaged_watch_file_is_an_error(tmp_path):
    assert load_watched(tmp_path) == []
    save_watched(tmp_path, "r", [entry("a")])
    assert load_watched(tmp_path) == [entry("a")]
    watch.watch_file(tmp_path).write_text("{}")
    with pytest.raises(WatchError):
        load_watched(tmp_path)


def test_sync_follows_upstream_and_reports_git_failures(tmp_path, monkeypatch):
    origin = tmp_path / "origin"
    git = lambda *a: subprocess.run(["git", "-C", str(origin), "-c", "user.name=t", "-c", "user.email=t@t", *a], check=True, capture_output=True)
    subprocess.run(["git", "init", "-q", "-b", "main", str(origin)], check=True)
    git("commit", "-q", "--allow-empty", "-m", "one")
    monkeypatch.setattr(watch, "FC_URL", origin.as_uri())
    _, first = sync(tmp_path / "home")
    (origin / "FormalConjectures").mkdir()
    (origin / "FormalConjectures" / "a.lean").write_text("x")
    (origin / "README.md").write_text("x")
    git("add", ".")
    git("commit", "-q", "-m", "two")
    repo, second = sync(tmp_path / "home")
    assert first != second
    assert changed_files(repo, first, second) == {"FormalConjectures/a.lean"}
    monkeypatch.setattr(watch, "FC_URL", (tmp_path / "gone").as_uri())
    with pytest.raises(WatchError):
        sync(tmp_path / "other")


def test_watch_command_saves_entries_that_run_can_resolve(tmp_path, monkeypatch):
    path = tmp_path / "catalogue.json"
    path.write_text(json.dumps({"fc_revision": "r", "entries": [entry("old")]}))
    monkeypatch.setattr(cli, "CATALOGUE_FILE", path)
    monkeypatch.setattr(cli, "SEARCH_PAUSE_S", 0)
    monkeypatch.setenv("MH_HOME", str(tmp_path / "home"))
    monkeypatch.setattr(cli, "sync", lambda home: (tmp_path, "abcdef123"))
    monkeypatch.setattr(cli, "catalogue_entries", lambda repo, records, only: [entry("old"), entry("added")])
    monkeypatch.setattr(cli, "changed_files", lambda repo, base, revision: {"FormalConjectures/added.lean"})
    monkeypatch.setattr(cli, "prior_work", lambda e: NEW)
    result = CliRunner().invoke(cli.app, ["watch"], env={"COLUMNS": "200"})
    assert result.exit_code == 0 and "added" in result.output and "1 unclaimed" in result.output
    assert cli._catalogue_entries(cli.Console(), ["added"], watched=True)[0]["prior"] == NEW
    assert cli._catalogue_entries(cli.Console(), ["added"], watched=True)[0]["untrusted"] is True
    with pytest.raises(cli.typer.Exit):
        cli._catalogue_entries(cli.Console(), ["added"])


SAFE = "import Mathlib\n\nnamespace A\n\nlocal notation \"M\" => Nat\n\ntheorem t (s : Finset ℕ) : #s = 0 ∧ #A = 1 := by\n  sorry\n\nend A\n"


@pytest.mark.parametrize("code", [
    "#eval 1", "run_cmd pure ()", "elab \"x\" : term => pure x", "macro \"x\" : term => `(1)", "initialize pure ()",
    "open Lean in def x := 1", "def x : IO Unit := pure ()", "import Evil", "def x := by run_tac pure ()", "def x := 1 #eval 2", "@[init] def x := 1", "open «Lean»",
])
def test_challenges_that_could_run_code_are_refused(tmp_path, monkeypatch, code):
    path = tmp_path / "catalogue.json"
    path.write_text(json.dumps({"entries": [entry("a")]}))
    monkeypatch.setattr(cli, "CATALOGUE_FILE", path)
    monkeypatch.setenv("MH_HOME", str(tmp_path / "home"))
    for key in ("challenge", "challenge_neg"):
        save_watched(tmp_path / "home", "r", [{**entry("a"), "challenge": SAFE, key: SAFE + code + "\n"}])
        with pytest.raises(cli.typer.Exit):
            cli._catalogue_entries(cli.Console(), ["a"], watched=True)
        assert cli._catalogue_entries(cli.Console(), ["a"])[0]["challenge"] == "c"
    save_watched(tmp_path / "home", "r", [{**entry("a"), "challenge": SAFE}])
    assert cli._catalogue_entries(cli.Console(), ["a"], watched=True)[0]["challenge"] == SAFE
