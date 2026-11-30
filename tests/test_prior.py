from math_harness.solve.prior import erdos_status, prior_work, upstream_category

FC = """namespace A
@[category research solved, AMS 5, formal_proof using lean4 at "x"]
theorem t.v (h : True) : True := by
  sorry
@[category research open, AMS 5]
theorem u : True := by
  sorry
end A
"""
YAML = '- number: "700"\n  prize: "no"\n  status:\n    state: "open"\n- number: "701"\n  status:\n    state: "proved"\n'


def test_upstream_category_reads_the_attribute_before_the_theorem():
    assert upstream_category(FC, "t.v") == "research solved"
    assert upstream_category(FC, "u") == "research open"
    assert upstream_category(FC, "gone") is None


def test_erdos_status():
    assert erdos_status(YAML, "700") == "open" and erdos_status(YAML, "701") == "proved"


def test_prior_work_flags_solved_upstream_and_network_failures():
    entry = {"id": "W/C:t.v", "problem": "W/C", "signals": {"source": "W"}}
    assert prior_work(entry, lambda url: FC) == {"fc_category": "research solved", "new": False}
    assert prior_work(entry, lambda url: None) == {"fc_category": "unknown", "new": False}
    erdos = {"id": "u", "problem": "700", "signals": {"source": "ErdosProblems"}}
    assert prior_work(erdos, lambda url: FC if url.endswith(".lean") else YAML)["new"] is True
