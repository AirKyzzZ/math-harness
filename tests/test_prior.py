import json

from math_harness.solve.prior import FC_SEARCH, erdos_status, prior_work, upstream_category

FC = """namespace A
@[category research solved, AMS 5, formal_proof using lean4 at "x"]
theorem t.v (h : True) : True := by
  sorry
@[category research open, AMS 5]
theorem u : True := by
  sorry
end A
"""
NO_PRS = json.dumps({"items": []})
YAML = '- number: "700"\n  prize: "no"\n  status:\n    state: "open"\n- number: "701"\n  status:\n    state: "proved"\n'


def test_upstream_category_reads_the_attribute_before_the_theorem():
    assert upstream_category(FC, "t.v") == "research solved"
    assert upstream_category(FC, "u") == "research open"
    assert upstream_category(FC, "gone") is None


def test_erdos_status():
    assert erdos_status(YAML, "700") == "open" and erdos_status(YAML, "701") == "proved"


def test_prior_work_flags_solved_upstream_and_network_failures():
    entry = {"id": "W/C:t.v", "problem": "W/C", "signals": {"source": "W"}}
    fetch = lambda url: NO_PRS if url.startswith(FC_SEARCH) else FC
    assert prior_work(entry, fetch) == {"fc_category": "research solved", "open_claims": [], "new": False}
    assert prior_work(entry, lambda url: None) == {"fc_category": "unknown", "open_claims": ["unknown"], "new": False}
    erdos = {"id": "u", "problem": "700", "signals": {"source": "ErdosProblems"}}
    fetch = lambda url: NO_PRS if url.startswith(FC_SEARCH) else FC if url.endswith(".lean") else YAML
    assert prior_work(erdos, fetch)["new"] is True


def test_an_open_upstream_pr_claiming_a_result_means_not_new():
    items = [{"number": 8494, "title": "feat(W/C): prove conjecture 84"}, {"number": 9, "title": "chore(W/C): fix docstring"}]
    erdos = {"id": "u", "problem": "700", "signals": {"source": "ErdosProblems"}}
    fetch = lambda url: json.dumps({"items": items}) if url.startswith(FC_SEARCH) else FC if url.endswith(".lean") else YAML
    report = prior_work(erdos, fetch)
    assert report["open_claims"] == ["#8494 feat(W/C): prove conjecture 84"] and report["new"] is False
