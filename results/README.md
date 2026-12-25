# Results

Each entry says plainly whether it is new. "New" means we searched arXiv, Zenodo, OEIS, GitHub and the web up to the date given and found no earlier solution. It does not mean peer reviewed. If you know an earlier reference, open an issue and we will correct the entry.

The problems, proofs and designs below were found by Claude agents and checked in Lean. Every Lean file uses at most `propext`, `Classical.choice` and `Quot.sound`. Where a folder has a `receipt.json`, `Challenge.lean` and `Solution.lean` also went through `lake comparator`. These runs were made without its sandbox. Receipts with `mathlib_rev: null` are for files that do not import Mathlib.

| Entry | What | New? |
|---|---|---|
| [edge-perturbation-property-p](edge-perturbation-property-p) | Conjecture 2 of arXiv 2612.24884 (adding an edge keeps property (P)) is false | No, independent. Refuted earlier in [trureturing#44857](https://github.com/the-omega-institute/trureturing/issues/44857) (2026-12-16), and with the same graph and edge in [conjecture-lab#13](https://github.com/Addes4/conjecture-lab/pull/13) (2026-12-16) and [parter-counterexample](https://github.com/samoluka/parter-counterexample) (Lean, 2026-12-17) |
| [holey-designs](holey-designs) | Holey Schröder designs of types 2^7 5^1, 2^7 6^1, 2^11 9^1 and 2^11 10^1, and three holey perfect Mendelsohn designs | Yes, as of 2026-12-24, some paywalled papers unread |
| [labelling-average-real-roots](labelling-average-real-roots) | The real-rootedness conjecture of arXiv 2612.29742 is true | No, independent. Proved earlier in [trureturing#46279](https://github.com/the-omega-institute/trureturing/issues/46279) (Lean, 2026-12-21) and [Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures/blob/main/ResearchNotes/AverageMatchingRealRooted.md) (same day) |
| [locally-linear-28](locally-linear-28) | At most 45 triangles on 28 vertices when every edge is in exactly one triangle, so A400028(28) = 45 | Yes, as of 2026-12-24 |
| [double-occurrence-words-index-2](double-occurrence-words-index-2) | The counting formula conjectured in arXiv 2612.00880 for pattern recurrence index 2 is true | No, independent. Proved earlier in [loose-ends#7](https://github.com/73is37backwards/loose-ends/pull/7) (2026-12-02) and [arxiv-2612-00880](https://github.com/shubhamphal/arxiv-2612-00880) (Lean, created 2026-12-03) |
| [mixed-doubles-tournaments](mixed-doubles-tournaments) | 28 of the 31 undecided complete mixed doubles round robin tournaments of arXiv 1310.5240 exist, and two others do not. Both parts in Lean | Yes, as of 2026-12-25 |
| [octagon-quadrangle-system-20](octagon-quadrangle-system-20) | An octagon quadrangle system of order 20 exists, the last open order for index 1 | Yes, as of 2026-12-25 |
| [homogeneous-latin-trades-3-way](homogeneous-latin-trades-3-way) | All 193 pairs left open in Table 1 of Marbach and Ji (2015) have a 3-way k-homogeneous Latin trade (Lean). None exists for (4,11), also in Lean | Yes, as of 2026-12-25 |
| [indecomposable-designs-block-4](indecomposable-designs-block-4) | The 15 undecided simple indecomposable designs with block size 4 and λ = 4, 5, 6 exist | Yes, as of 2026-12-25 |
| [wowii-372-two-paths](wowii-372-two-paths) | Lean proof of `WrittenOnTheWallII.GraphConjecture372.conjecture372.variants.two_paths`, accepted by `lake comparator` | No, independent re-proof. Upstream marked it solved on 2026-11-28 |
| [rudin-uniqueness](rudin-uniqueness) | `rudins_conjecture_unique` is false as stated: Lean proof that it contradicts `rudins_conjecture_strong` at N = 6 | No, already reported in formal-conjectures#4568, fix in #5512 |

## edge-perturbation-property-p

A graph has property (P) if some nonsingular real symmetric matrix with that graph as its off-diagonal pattern has an inverse with zero diagonal. [arXiv 2612.24884](https://arxiv.org/abs/2612.24884) conjectures that adding a missing edge to a non-complete graph with (P) always keeps (P). It fails for a graph on 10 vertices, G_{3,2} from [arXiv 2608.09869](https://arxiv.org/abs/2608.09869). `PROOF.md` is half a page. The weaker conjecture in the same paper, that some added edge works, is not touched by this.

## holey-designs

An HSD(2^n u^1) has 2n + u points split into n holes of size 2 and one of size u. For 1 ≤ u ≤ 16 the known theorem says it exists exactly when n ≥ u + 1, except for (n, u) = (2,1), (3,1), (3,2) and possibly (7,5), (7,6), (11,9), (11,10) (Zhang and Ziewacz, [Ars Combinatoria 128, 2016](https://combinatorialpress.com/article/ars/Volume%20128/volume-128-paper-28.pdf), and Theorem 1.1(e) of [arXiv 2204.11597](https://arxiv.org/abs/2204.11597)). The four pairs have been listed as open since [2012](https://ajc.maths.uq.edu.au/pdf/54/ajc_v54_p231.pdf). All four possible exceptions exist, so with that theorem the case 1 ≤ u ≤ 16 is complete.

For 4-HPMD(2^n u^1), where the published list ([Zhang, 2013](https://doi.org/10.1155/2013/672731)) has the same four pairs, we have (7,5), (7,6) and (11,10). We do not have (11,9).

`designs.json` has every block. The designs came from SAT and exact cover searches with a prescribed symmetry group. We could not read the full text of some paywalled papers on this topic, including a 2026 one, so this is the entry where an earlier construction is most likely to turn up.

## labelling-average-real-roots

Label the vertices of a graph, orient each edge upwards, and take the characteristic polynomial of i times the skew adjacency matrix. [arXiv 2612.29742](https://arxiv.org/abs/2612.29742) conjectures that the average over all labellings has only real roots, and checks it up to 7 vertices. It holds for every graph. The proof averages over all maps from the vertices to {1, ..., N} instead of over labellings, where one vertex can be averaged at a time.

## locally-linear-28

If every edge of a 28-vertex graph is in exactly one triangle, the graph has at most 45 triangles, and 45 is attained by the collinearity graph of the generalised quadrangle GQ(2,4) plus an isolated vertex. [A400028](https://oeis.org/A400028) listed values up to 25 vertices when we looked. The bound printed there already gives 40 and 45 for 26 and 27 vertices, both attained, and at most 46 for 28. What we add is that 46 is impossible, by a hand proof with no computer search.

## double-occurrence-words-index-2

[arXiv 2612.00880](https://arxiv.org/abs/2612.00880) conjectures that the number of double occurrence words of size n ≥ 3, up to relabelling, with pattern recurrence index 2 is (7n³ − 18n² − 7n + 30)/3. The proof splits a word into maximal blocks, shows that at most 4 blocks matter, and finishes with a finite count that Lean does in the kernel.

## mixed-doubles-tournaments

In a CMDRR(n, k), n men and n women, k of them couples, play mixed doubles so that everyone partners and opposes each person of the other sex once, except their spouse, and opposes each person of the same sex at least once. Theorem 3.8 of [arXiv 1310.5240](https://arxiv.org/abs/1310.5240) leaves 31 pairs undecided. `Solution.lean` has the games for 28 of them. (5,3) and (6,2) do not exist, and `nonexistence/` has the Lean proof: a search over every case, cut down by relabelling the players. `nonexistence.py` is an independent search that agrees. (21,3) is still open.

## octagon-quadrangle-system-20

The blocks are 8-cycles with two chords, x1x4 and x5x8, and every pair of points is an edge of exactly one block. [Bonacini and Marino](https://cdm.ucalgary.ca/article/view/62559) proved that systems of index 1 exist for every admissible order except possibly 20. Ours has 19 blocks and a symmetry group of order 4.

## homogeneous-latin-trades-3-way

A 3-way k-homogeneous Latin trade of order m is a set of three partial Latin squares that fill the same cells, differ in each of them, have the same symbols in every row and column, and use every row, column and symbol k times. [Marbach and Ji](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v22i4p1) settle all but 194 pairs (k, m) and conjecture that only (4,11) fails among them. The other 193 exist, each built from three base rows shifted around Z_m, and that part is in Lean. For (4,11) no trade exists, and `order_11/` has the Lean proof: every connected piece of a trade with k = 4 has order 4, 5 or 8, and 11 is not a sum of these. `PROOF.md` explains it, along with an older hand argument checked by SAT solver (`order_11.py`) that agrees. With the cases Marbach and Ji settled, this proves their conjecture. [Marbach's PhD thesis](https://doi.org/10.14264/uql.2016.672) lists the same 194 pairs as unknown.

## indecomposable-designs-block-4

A design is indecomposable if no part of its blocks is a design with a smaller λ on the same points. Shen Hao left 10 undecided orders for λ = 4 and 5 ([JCMCC 8, 1990](https://combinatorialpress.com/jcmcc-articles/volume-008/)) and 5 for λ = 6 (JCMCC 13, 1993). All 15 exist. Indecomposability is proved in Lean with a weight on each pair of points that no smaller design can match. [Zhang (1996)](https://doi.org/10.1016/0012-365X(94)00358-P) has a general construction, but only proves existence for block size 3.

## wowii-372-two-paths

Graffiti conjecture 372, restricted to trees covered by two paths: vertex cover number is at most total domination number. `Challenge.lean` is the frozen statement given to the agent (helper definitions inlined by the catalogue), `Solution.lean` the 684-line proof a sandboxed Claude agent wrote in about 11 minutes, and `receipt.json` the comparator verdict with both files' SHA-256. Only `propext`, `Classical.choice` and `Quot.sound` are used.

Our catalogue snapshot was from 2026-11-27. Upstream added a formal proof of all three 372 statements on 2026-11-28, which is why `mh solve` now re-checks upstream status after every acceptance.

## rudin-uniqueness

At N = 6 the progression 120n + 49 has four squares (49, 169, 289, 529) among its first six terms, the same as 24n + 1. So if 24n + 1 attains `Qmax 6` (the strong form, proved for N ≤ 52 by González-Jiménez and Xarles), the uniqueness form fails. `StrongAndUniqueContradict.lean` proves `strong → unique → False` with Mathlib only. Rivals also tie 24n + 1 at N = 7, 9, 10, 11, 12 (for example 120n + 1 and 8n + 1).

We found this independently, then saw it was already reported. `rivals.c` checks the corrected statement in #5512 (uniqueness only at N = k(3k−1)/2 + 1 ≥ 8): no rival ties 24n + 1 at N = 8, 13, 16, 23, 27, 36, 41, 52 among progressions through squares up to 3000².
