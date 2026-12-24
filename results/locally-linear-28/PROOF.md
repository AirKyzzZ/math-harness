# The maximum is 45 on 28 vertices

**Theorem.** Let G be a simple graph on 28 vertices in which every edge lies in exactly one triangle. Then G has at most 45 triangles, and 45 is attained.

## Notation

V is the vertex set, N(v) the neighbourhood, d(v) the degree, T the number of triangles. For an edge uv, the hypothesis says that u and v have exactly one common neighbour, written p(u,v). For v ≠ y non-adjacent put c(v,y) = |N(v) ∩ N(y)|. Let O(v) be the set of vertices different from v and not adjacent to v.

## Lower bound

Take 27 points a_i, b_i (1 ≤ i ≤ 6) and c_ij = c_ji (1 ≤ i < j ≤ 6), and one isolated vertex. The edges are
a_i b_j (i ≠ j), a_i c_ij, b_j c_ij, and c_ij c_kl when {i,j} and {k,l} are disjoint.
There are 30 + 30 + 30 + 45 = 135 of them. Common neighbours of the ends of an edge:

- a_i, b_j: only points c can be adjacent to both, and the index pair must contain i and j, so c_ij only.
- a_i, c_ij: no point c works (its pair would contain i and avoid i), and b_k needs k ≠ i and k in {i,j}, so b_j only. The case b_j, c_ij is symmetric.
- c_ij, c_kl: no a_m or b_m works (m would lie in both pairs), and a point c must have the remaining pair {m,n}, so c_mn only.

So every edge is in exactly one triangle, and there are 135/3 = 45 triangles. (This is the collinearity graph of the generalised quadrangle GQ(2,4).)

## Upper bound

### Basic facts

**(1) Degrees are even and the sum of d(v) is 6T.** On N(v), the map u ↦ p(v,u) is an involution without fixed points. Each edge is in one triangle, so G has 3T edges.

**(2) For a triangle xyz, |N(x) ∪ N(y) ∪ N(z)| = d(x)+d(y)+d(z) − 3, and d(x)+d(y)+d(z) ≤ 30.** The pairwise intersections are {z}, {y}, {x}, and the triple intersection is empty. This gives the equality. The union has at most 28 elements, so the sum is at most 31, and it is even.

**(3) Σ d(v)² ≤ 10 Σ d(v).** Sum (2) over all ordered pairs (x,y) of adjacent vertices with z = p(x,y). The right side is 30 Σ d(v). On the left each of the three terms contributes Σ d(v)²; for the third, use that y ↦ p(x,y) permutes N(x).

**(4) T ≤ 46.** By Cauchy-Schwarz and (3), (Σd)² ≤ 28 Σd² ≤ 280 Σd, so 6T = Σd ≤ 280.

**(5) Σ_{y in O(v)} c(v,y) = Σ_{u in N(v)} d(u) − 2d(v).** Count the edges between N(v) and O(v). A vertex u of N(v) has d(u) neighbours, of which exactly two, v and p(v,u), are outside O(v).

**(6) For y in O(v), 2c(v,y) ≤ d(y). If some triangle yab has none of its vertices adjacent to v, the inequality is strict.** The injective map u ↦ p(y,u) sends N(y) ∩ N(v) into N(y) \ N(v): if u and p(y,u) were both adjacent to v, then y and v would be two common neighbours of the edge {u, p(y,u)}. So c(v,y) ≤ d(y) − c(v,y). Under the extra assumption a is in N(y) \ N(v) and is not in the image, because p(y,a) = b is not adjacent to v.

**(7) If 2c(v,y) < d(y) with y in O(v), some triangle yab has none of its vertices adjacent to v.** Otherwise u ↦ p(y,u) maps N(y) \ N(v) injectively into N(y) ∩ N(v), giving d(y) ≤ 2c(v,y).

**(8) If y in O(v) is adjacent to at least one of u, p(v,u) for every u in N(v), then d(v) ≤ 2c(v,y).** Then u ↦ p(v,u) maps N(v) \ N(y) injectively into N(v) ∩ N(y).

By (4) it remains to exclude T = 46. Assume T = 46 from now on, so Σ d(v) = 276.

### No degree exceeds 10

Put E(y) = 10 − d(y). Then Σ E = 280 − 276 = 4, and by (3) Σ E² = 2800 − 20·276 + Σ d² ≤ 2800 − 5520 + 2760 = 40.
Each E(y) is an even integer, so E(y)² ≥ 2|E(y)|.

Suppose d(x) ≥ 12, and let s be the sum of d over N(x). By (5) and (6), 2(s − 2d(x)) ≤ Σ_{O(x)} d(y) = 276 − d(x) − s, so s ≤ 92 + d(x). Hence the sum of E over N(x) is 10d(x) − s ≥ 9d(x) − 92 ≥ 16, and the sum of E over all other vertices is at most 4 − 16 = −12. Therefore Σ E² ≥ 2·16 + 2·12 = 56 > 40, a contradiction.

So all degrees are at most 10, and E is non-negative and even with sum 4. Call a vertex *low* if its degree is below 10. There are two cases:

- (A) one low vertex, of degree 6;
- (B) two low vertices, both of degree 8.

### The far triangle

Call v *good* if v and all its neighbours have degree 10.

**(9) If v is good, there is a triangle abc with none of a, b, c equal or adjacent to v, and it contains every low vertex.**

*Existence.* The sum of d over N(v) is 100, so the sum of d over O(v) is 276 − 10 − 100 = 166, while by (5) the sum of 2c(v,y) over O(v) is 2(100 − 20) = 160. So some y in O(v) has 2c(v,y) < d(y), and (7) gives the triangle yab. Its vertices are not adjacent to v, and a, b ≠ v because y is not adjacent to v.

*Containment.* A vertex w in N(v) is adjacent to at most one of a, b, c: if it were adjacent to two of them, it would be their unique common neighbour, that is the third, which is not adjacent to v. Let z be a low vertex outside {a,b,c}. Since v is good, z is in O(v). Let u be in N(v) and q = p(v,u). By (2) the union N(v) ∪ N(u) ∪ N(q) has 27 elements, so it misses exactly one vertex. Each of u, q is adjacent to at most one of a, b, c, so one of these three is adjacent to none of v, u, q, and this is the missed vertex. So z is in the union, hence adjacent to u or q. This holds for every u in N(v), so (8) and (6) give 10 = d(v) ≤ 2c(v,z) ≤ d(z), contradicting that z is low.

### Case (A): d(x) = 6, all other degrees 10

Let v be in O(x). Then v is good. By (9), x lies in a triangle with no vertex adjacent to v, so by (6) 2c(v,x) < 6, that is c(v,x) ≤ 2. There are 28 − 1 − 6 = 21 vertices in O(x), so the sum of c(x,v) over O(x) is at most 42. By (5) this sum is 6·10 − 2·6 = 48. Contradiction.

### Case (B): d(x) = d(y) = 8, all other degrees 10

The set {x,y} ∪ N(x) ∪ N(y) has at most 18 elements, so there is a vertex v outside it, and v is good. By (9), x and y lie in a common triangle, so they are adjacent. Let z = p(x,y). It has degree 10, so it has a neighbour w different from x and y. If w were adjacent to x, then w and y would both be common neighbours of the edge xz, which is impossible. Likewise w is not adjacent to y. So w is good. By (9) there is a triangle containing x and y with no vertex adjacent to w. This triangle is xyz, but z is adjacent to w. Contradiction.

So T = 46 is impossible, and T ≤ 45. ∎

## Lean

`Solution.lean` follows these steps. The lower bound graph is given there by adjacency bit masks, ordered a_1..a_6, b_1..b_6, c_12, c_13, ..., c_56, isolated vertex.
