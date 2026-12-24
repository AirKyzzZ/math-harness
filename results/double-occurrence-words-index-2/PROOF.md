# Double occurrence words with pattern recurrence index 2

Not the first proof: see [loose-ends#7](https://github.com/73is37backwards/loose-ends/pull/7), 2 December 2026, and [arxiv-2612-00880](https://github.com/shubhamphal/arxiv-2612-00880).

Source: T. Cohen-Rider, M. Riehl, K. Wang Hu, "Pattern Recurrence Indices of Double Occurrence Words", arXiv 2612.00880, Conjecture `conj:two`.

**Theorem.** For every integer n >= 3, the number of leximin DOWs of size n with pattern recurrence index two is

    a(n) = (7/3)n^3 - 6n^2 - (7/3)n + 10 = (7n^3 - 18n^2 - 7n + 30)/3.

## 0. Definitions and what is used from the paper

Definitions of the paper, quoted:

- "A *double occurrence word* (DOW) is a word w where every symbol s that occurs in w, s occurs exactly twice in w." The *size* is the number of distinct symbols.
- "A nonempty word α is a *repeat pattern* of a DOW w if w = uαvαz, and a *return pattern* if w = uαvα^R z, for some (possibly empty) words u, v, z."
- "A *reduction* by α deletes the two occurrences of α (or α and α^R in the case of a return) and concatenates the remaining pieces. The resulting word is uvz."
- "The *pattern recurrence index* of a DOW w is the minimum length of a reduction sequence of w", a reduction sequence being a chain of single reductions ending at the empty word.
- "An occurrence of a repeat or return pattern in a DOW w is *maximal* if its two blocks are not contained in the corresponding blocks of a strictly larger repeat or return pattern of w."
- Two DOWs are equivalent if one is obtained from the other by a permutation of the symbols, and each class is represented "by its lexicographically least word", the *leximin DOW*.

So the number of leximin DOWs with a property invariant under relabelling is the number of classes with that property. The index is invariant under relabelling, since relabelling carries reductions to reductions. Below, "word" means DOW up to relabelling, unless symbols are named.

Theorem of the paper used, in Section 4 only:

> **Theorem 3.3** (`thm:maximal`). For every DOW w, there exists an optimal reduction sequence from w to ε consisting entirely of maximal reductions.

The count itself (Sections 1, 2, 3, 5, 6) uses no theorem of the paper. Section 4 proves the stronger statement that the index, whatever its value, does not depend on the sizes of the long blocks.

## 1. Maximal blocks: existence and uniqueness

Let w have length 2n, and let π be the involution of the positions 1..2n that exchanges the two occurrences of each symbol. It has no fixed point, and it determines w up to relabelling.

Call the consecutive positions p, p+1 *linked* if |π(p+1) - π(p)| = 1 and w_p ≠ w_{p+1}. If w_p ≠ w_{p+1}, then {π(p), π(p+1)} is disjoint from {p, p+1}, because p+1 = π(p) would give w_p = w_{p+1}. So p, p+1 are linked exactly when w_p w_{p+1} is a repeat or return pattern of size 2 whose blocks are {p,p+1} and {π(p),π(p+1)}. In particular {p,p+1} is linked if and only if {π(p),π(p+1)} is.

A *run* is a maximal interval of positions whose consecutive members are all linked. "Linked" is a property of each consecutive pair, so the runs partition 1..2n, and this partition is determined by w.

**Lemma 1.** Let I be a run. Then π is monotone on I, π(I) is a run, and π(I) ∩ I = ∅.

*Proof.* If π(p+1) = π(p) + e and π(p+2) = π(p+1) - e with e = ±1, then π(p+2) = π(p), which is impossible. So on I the map π is a translation or a reflection, and π(I) is an interval. Links go to links under π in both directions, so π(I) is again a maximal linked interval. Two runs are equal or disjoint. Suppose π(I) = I. A translation would be the identity, but π has no fixed point. A reflection of I onto itself has a fixed point if |I| is odd, and if |I| is even it exchanges the two central positions p, p+1, so w_p = w_{p+1} and they are not linked. Both are impossible. ∎

The pair {I, π(I)} is called a *block* of w. Its size is |I|. A block of size at least 2 is a *repeat* block if π is increasing on I and a *return* block if π is decreasing. A block of size 1 has no direction. By Lemma 1 every symbol lies in exactly one block, and the decomposition is unique.

**Lemma 2.** The maximal pattern occurrences of the paper are exactly the blocks.

*Proof.* Let two intervals J, J' be the two blocks of a pattern occurrence. Consecutive positions of J are linked, by the definition of a pattern, so J lies in one run I, and J' = π(J) lies in π(I). By Lemma 1, I and π(I) themselves carry a repeat or return pattern. So a maximal occurrence is a block, and every occurrence, in particular one strictly containing a block, lies in a block. ∎

**Skeletons.** Let w have k blocks. Number them 0..k-1 by first appearance. The *skeleton* of w is the pair (K, m), where K is the sequence of 2k letters (i, r) read from the runs of w from left to right, i being the block number, r = 1 on the second run of a return block and r = 0 in all other cases, and m_i ∈ {1, 2} says whether block i has size 1 (*short*) or at least 2 (*long*). The *sizes* of w are s = (s_0, ..., s_{k-1}), with s_i = 1 if m_i = 1, s_i >= 2 if m_i = 2, and sum n.

For any sequence K of letters (i, r) and any blocks f_i, which are words with pairwise distinct symbols, let E(K, f) be the concatenation over K of f_i for a letter (i, 0) and f_i^R for a letter (i, 1). Up to relabelling it depends only on the sizes s_i = |f_i|, and we also write E(K, s).

**Lemma 3 (uniqueness).** The map w -> (skeleton of w, sizes of w) is injective on classes, and w = E(K, s).

*Proof.* The skeleton and sizes are read from the unique partition into runs, and E(K, s) rebuilds w from them. ∎

Call (K, m) *reduced* if every block number occurs exactly twice in K, with first occurrence flagged 0, numbered by first appearance, short blocks flagged 0 throughout, and no two consecutive letters of K are *mergeable*. Consecutive letters with labels i, j (i before j) are mergeable if i ≠ j and the other occurrences of i and j are also consecutive in K, and either

- (rep) they stand in the order i, j, and each of i, j is flagged the same in both places or is short, or
- (ret) they stand in the order j, i, and each of i, j is flagged differently in the two places or is short.

**Lemma 4.** If (K, m) is reduced and s fits m, then the skeleton of E(K, s) is (K, m), and its sizes are s.

*Proof.* Consecutive positions inside one f_i or f_i^R are linked. Take the junction between consecutive letters with labels i, j, and let x, y be the symbols on its two sides. Suppose it is linked. Then x ≠ y, and x, y are adjacent at their other occurrences. If i = j, the letters are the two occurrences of i, and the word around the junction is f_i f_i or f_i f_i^R. In f_i f_i^R, and in f_i f_i with |f_i| = 1, we have x = y. In f_i f_i with |f_i| >= 2, x is the last and y the first symbol of f_i, and their other occurrences are at distance 2|f_i| - 1 >= 3. So the junction is not linked. If i ≠ j, the other occurrences of x and y lie in the other occurrences of the blocks i and j, which are therefore consecutive in K, because all blocks are nonempty. If the order there is x, y, then x is last in both occurrences of block i, so block i is flagged the same in both or has size 1, and y is first in both occurrences of j, so the same holds for j. This is (rep). If the order is y, x, then x is last in one occurrence and first in the other, so the flags differ or the size is 1, and likewise for y. This is (ret). Both contradict reducedness. So the runs of E(K, s) are exactly the blocks as written. ∎

Conversely the skeleton of any word is reduced, because a mergeable pair would be linked at its junction.

## 2. Normalisation

**Lemma 5.** Let K be a sequence of letters (i, r) in which each label occurs exactly twice, the first time flagged 0. Let s_i >= 0 be sizes, not all zero, and let m_i = min(s_i, 2). Then the skeleton of E(K, s) is obtained from (K, m) by the following procedure, which does not look at s. The sizes of the result are sums of the s_i over the blocks merged.

1. Delete the letters i with m_i = 0.
2. Set the flag of every letter with m_i = 1 to 0.
3. While some pair i, j is mergeable (first occurrences adjacent in the order i, j), replace both pairs by a single letter i, flagged 0 the first time, and flagged 0 (rep) or 1 (ret) the second time. Set m_i = 2 and drop j.
4. Renumber by first appearance.

*Proof.* Steps 1, 2, 4 do not change the word up to relabelling, because empty words can be deleted and a one-letter word is its own reversal. In step 3 replace f_i by the word f_i f_j. The first pair is f_i f_j. The second is f_i f_j in the case (rep). In the case (ret) it is f_j^R f_i^R = (f_i f_j)^R, where flags of blocks of size 1 do not matter. So the word is unchanged. The new size is s_i + s_j >= 2, so its mark is 2. The number of letters falls at each merge, so the procedure stops, at a reduced pair. By Lemma 4 this is the skeleton. ∎

## 3. At most four blocks

**Lemma 6.** Let w be a DOW of size n >= 1. Then w has index at most 2 if and only if w = E(T, s) for one of the 16 templates T below and sizes s ∈ N^4, not all zero.

Write 1, 2, 3, a for the four labels, bar for the flag 1. The symbols u, t ∈ {repeat, return} are the types of the two patterns, and a' is a or ā according to t.

    u = repeat                        u = return
    1 a 2 a' 3 1 2 3                  1 a 2 a' 3 3̄ 2̄ 1̄
    1 a 2 3 1 2 a' 3                  1 a 2 3 3̄ a' 2̄ 1̄
    1 2 a 3 1 a' 2 3                  1 2 a 3 3̄ 2̄ a' 1̄
    1 2 3 1 a 2 a' 3                  1 2 3 3̄ a 2̄ a' 1̄

*Proof.* Suppose w reduces to ε in at most 2 steps, and w ≠ ε. If it does so in one step, then w = ββ or ββ^R, which is the first template with a empty. If in two steps, then w = uαvα'z with α' ∈ {α, α^R} and uvz = ββ', β' ∈ {β, β^R}, β nonempty. The two cuts, after u and after uv, fall in the word ββ'.

- Both in the first β: β = β1β2β3 with cuts after β1 and β1β2. First line.
- One in β and one in β'. The first cuts β after a prefix p. The second cuts β' after a prefix q of β' = β, or, if β' = β^R, before the reversal of a prefix q of β, that is β' = (rest)^R q^R with β = q (rest). The prefixes p, q of β are comparable. If p is a prefix of q, put p = β1, q = β1β2. This is the second line. If q is a prefix of p, put q = β1, p = β1β2. This is the third line.
- Both in β'. Cut β correspondingly into β1β2β3. Fourth line.

The symbols of α and β are distinct, because w is a DOW. Conversely, in each template, deleting both occurrences of a (one reduction, or none if a is empty) leaves f1f2f3 followed by itself or its reversal, which is empty or reduces to ε in one step. ∎

**Corollary 7.** A word of index at most 2 has at most 4 blocks.

*Proof.* By Lemma 6 it is E(T, s) with four labels, and by Lemma 5 the number of blocks is at most the number of labels. ∎

(The same argument with insertions gives at most 3t - 2 blocks for index at most t. An insertion cuts at most two blocks into two or one block into three, and adds one.)

## 4. The index does not depend on the sizes of the long blocks

**Proposition 8.** The index of w depends only on the skeleton (K, m) of w.

*Proof.* Induction on the number k of blocks. If k = 0, w is empty and the index is 0. If k >= 1, Theorem 3.3 of the paper and Lemma 2 give

    PI(w) = 1 + min over blocks i of PI(w minus block i).

The word w minus block i is E(K minus i, s). It has size smaller than w and at most k - 1 blocks. By Lemma 5 its skeleton is a function of (K minus i, m) only. By induction its index is a function of (K, m) and i, and so is the minimum. ∎

For index at most 2 this can be proved without Theorem 3.3, and this version is what the count uses.

**Lemma 9.** Let (K, m) be a skeleton and let s, s' both fit m. Then E(K, s) has index at most 2 if and only if E(K, s') has.

*Proof.* We show that E(K, s) has index at most 2 if and only if there is a block i such that E(K minus i, s) is ε or a word ββ or ββ^R. The "if" part is clear, since deleting block i is one reduction. For "only if", let the first reduction of E(K, s) delete the pattern P. (If w is ββ or ββ^R itself, take i to be its only block.) The remainder is ε, ββ or ββ^R. By Lemma 2, P lies in some block i. Deleting the rest of block i as well deletes some symbols from the remainder, and this leaves ε or a word of the form γγ or γγ^R. So the block i works.

A word is ε or of the form ββ or ββ^R if and only if it has at most one block. By Lemma 5 the number of blocks of E(K minus i, s) is a function of (K minus i, m) only. So the condition does not involve s. ∎

## 5. The finite list

Let 𝓛 be the set of all outputs of the procedure of Lemma 5 on (T, m^0), where T is one of the 16 templates and m^0 ∈ {0,1,2}^4 is not zero. There are 16 · 80 = 1280 inputs.

**Proposition 10.** The words of size n >= 1 and index at most 2 correspond bijectively to the pairs ((K, m), s) with (K, m) ∈ 𝓛, s fitting m, and sum of s equal to n.

*Proof.* The map is w -> (skeleton, sizes), which is injective by Lemma 3. By Lemmas 5 and 6 the skeleton of a word of index at most 2 is in 𝓛. Conversely let (K, m) ∈ 𝓛 and let s fit m. Then (K, m) is the skeleton of some E(T, s^0) with s^0 = m^0, which has index at most 2 by Lemma 6. By Lemma 9, E(K, s) has index at most 2. By Lemma 4 its skeleton is (K, m) and its sizes are s. ∎

A nonempty word has index 1 if and only if it is ββ or ββ^R, that is, if and only if it has one block. So the words of index exactly 2 correspond to the elements of 𝓛 with 2, 3 or 4 blocks.

The script `count.py` runs the procedure on the 1280 inputs. The set 𝓛 has 278 elements, 3 of them with one block. Here is the number c(k, j) of elements with k blocks, j of them long:

| k \ j | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| 2 | 1 | 8 | 10 | | |
| 3 | 4 | 32 | 56 | 28 | |
| 4 | 4 | 24 | 50 | 44 | 14 |

## 6. The count

For given k and j, the number of size vectors with sum n is

- 1 if n = k and 0 otherwise, when j = 0,
- the number of ways to write n - k - j as an ordered sum of j nonnegative integers, when j >= 1. This is 0 if n <= k, and C(n-k-1, j-1) if n >= k + 1. (For k + 1 <= n < k + j the binomial is 0, which is the correct value.)

**n >= 5.** Then n >= k + 1 for every k <= 4, so j = 0 contributes nothing and

    a(n) = (8 + 32 + 24)
         + 10 C(n-3,1) + 56 C(n-4,1) + 50 C(n-5,1)
         + 28 C(n-4,2) + 44 C(n-5,2)
         + 14 C(n-5,3).

For integers x >= 0, C(x, r) equals the polynomial x(x-1)...(x-r+1)/r!. So, for n >= 5, the four lines are

    64
    116n - 504
    36n^2 - 368n + 940
    (7/3)n^3 - 42n^2 + (749/3)n - 490

and the sum is (7/3)n^3 - 6n^2 - (7/3)n + 10.

**n = 3.** Size vectors exist only for k <= 3. For k = 3 only j = 0 fits, giving 4. For k = 2 we get 8 C(0,0) + 10 C(0,1) = 8. Total 12 = 63 - 54 - 7 + 10.

**n = 4.** k = 4 gives 4. k = 3 gives 32 C(0,0) = 32. k = 2 gives 8 + 10 C(1,1) = 18. Total 54 = (448 - 288 - 28 + 30)/3.

This proves the theorem. ∎

## 7. Computation

`python3 count.py` computes 𝓛 and c(k, j), checks the formula for n = 3..12, recovers the cubic by interpolation at n = 5, 6, 7, 8, and compares the constructed words with an exhaustive search from the definition of the index for n = 3..6. `python3 count.py 7` extends the exhaustive search to n = 7. The exhaustive search is a check and is not part of the proof.

## 8. Lean

`Challenge.lean` has the definitions and the statement. `Solution.lean` proves it with the same definitions. The formal proof follows Sections 1, 2, 3, 5 and 6:

| here | in `Solution.lean` |
|---|---|
| Lemma 4, junctions not linked | `no_lnk`, `bdy_iff` |
| Lemma 3, uniqueness | `skel_inj` |
| Lemma 5, normalisation | `norm_refines` |
| Lemma 6, templates | `cover` |
| Lemma 9, sizes do not matter | `twoStep_sound` with the kernel check `twoStep_skels` |
| Section 5, finite list | `skels1`, `skels2`, `norm_states`, `wf_skels`, `sig_nodup`, `skels2_table` |
| Section 6, the count | `card_szs`, `total` |

In Lean, the template inputs have a nonempty (832 inputs), because index exactly 2 gives two actual reductions. The three one-block skeletons are listed separately. The finite checks are run by the Lean kernel (`decide +kernel`). Theorem 3.3 of the paper and Proposition 8 (independence from sizes for every index) are not formalised and not needed.
