RULES = """## Rules

Your working directory is a Lean 4 project pinned to the toolchain in `lean-toolchain`, with Mathlib already built.

- `Challenge.lean` is frozen and read-only. Do not try to modify it.
- Write your proof in `Solution.lean` (it starts as a copy of the challenge, or as the previous round's work). Keep the namespace, every `def`, and the target theorem's name and statement exactly as in the challenge. You may add `open`, helper lemmas and auxiliary definitions before the target theorem.
- Keep the challenge's `import` lines. You may add `import Mathlib.<Module>` lines for specific modules.
- Check your work with `lake env lean Solution.lean` and the Lean MCP tools if they are available.
- You may run computer searches with `python3` scripts in your directory, for example to look for a counterexample. A counterexample must then be checked inside Lean with `decide`, `norm_num` or explicit computation, never `native_decide`.
- Shell: run one plain command per Bash call (`python3 file.py`, `cc -O3 -o x x.c`, `./x`, `timeout 600 ./x`, `lake env lean ...`). Loops, subshells, `&&` chains with redirects, heredocs, background jobs and `sed -i` are refused: write scripts and edits with the file tools instead. Only the Python standard library is installed (no networkx, numpy or nauty); write C for heavy searches.

### What counts as a resolution
A `Solution.lean` that compiles with no errors and no `sorry`, `admit`, new `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque` tricks, leaves the statement unchanged, and whose target theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. It will be checked independently with `lake comparator`. Your own claim of success is ignored: only that check counts.

### What does not count
A changed, weakened or specialised statement; redefining a def from the challenge; an informal argument; partial progress left with `sorry`; answering that the problem is open or hard.

### Process
- Do not use the web. Stay inside your working directory.
- Save progress to `Solution.lean` often: whatever is in that file when time runs out is what gets checked.
- Keep `NOTES.md` up to date (strategy, what worked, what failed, useful Mathlib lemmas). The next round reads it.
- Do not stop early. Use your whole time budget.
"""


def build_prompt(entry: dict, round_index: int, rounds: int, has_negation: bool) -> str:
    header = f"# Target: `{entry['id']}` (round {round_index} of {rounds})\n\n"
    statement = f"## Statement\n\n```lean\n{entry['statement']}\n```\n\nThe full frozen statement is in `Challenge.lean`.\n"
    if has_negation:
        statement += (
            "\nThis is a yes/no question. `ChallengeNeg.lean` states its negation. A complete proof of either "
            "one is a resolution: put it in `Solution.lean` or `SolutionNeg.lean`.\n"
        )
    carry = ""
    if round_index > 1:
        carry = (
            "\n## Previous rounds\n\nThe previous round's `Solution.lean` and `NOTES.md` are in your directory. "
            "Read both first and continue from them. Do not repeat approaches the notes mark as dead ends.\n"
        )
    return header + statement + carry + "\n" + RULES
