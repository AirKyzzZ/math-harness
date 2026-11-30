# Results

Everything here was produced with `mh` against statements from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures). Each entry says plainly whether it is new. So far none is: both were settled upstream before or while we worked on them.

| Entry | What | New? |
|---|---|---|
| [wowii-372-two-paths](wowii-372-two-paths) | Lean proof of `WrittenOnTheWallII.GraphConjecture372.conjecture372.variants.two_paths`, accepted by `lake comparator` | No, independent re-proof. Upstream marked it solved on 2026-11-28 |
| [rudin-uniqueness](rudin-uniqueness) | `rudins_conjecture_unique` is false as stated: Lean proof that it contradicts `rudins_conjecture_strong` at N = 6 | No, already reported in formal-conjectures#4568, fix in #5512 |

## wowii-372-two-paths

Graffiti conjecture 372, restricted to trees covered by two paths: vertex cover number is at most total domination number. `Challenge.lean` is the frozen statement given to the agent (helper definitions inlined by the catalogue), `Solution.lean` the 684-line proof a sandboxed Claude agent wrote in about 11 minutes, and `receipt.json` the comparator verdict with both files' SHA-256. Only `propext`, `Classical.choice` and `Quot.sound` are used.

Our catalogue snapshot was from 2026-11-27. Upstream added a formal proof of all three 372 statements on 2026-11-28, which is why `mh solve` now re-checks upstream status after every acceptance.

## rudin-uniqueness

At N = 6 the progression 120n + 49 has four squares (49, 169, 289, 529) among its first six terms, the same as 24n + 1. So if 24n + 1 attains `Qmax 6` (the strong form, proved for N ≤ 52 by González-Jiménez and Xarles), the uniqueness form fails. `StrongAndUniqueContradict.lean` proves `strong → unique → False` with Mathlib only. Rivals also tie 24n + 1 at N = 7, 9, 10, 11, 12 (for example 120n + 1 and 8n + 1).

We found this independently, then saw it was already reported. `rivals.c` checks the corrected statement in #5512 (uniqueness only at N = k(3k−1)/2 + 1 ≥ 8): no rival ties 24n + 1 at N = 8, 13, 16, 23, 27, 36, 41, 52 among progressions through squares up to 3000².
