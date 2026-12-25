# Adding an edge can destroy property (P)

Not the first disproof: see [trureturing#44857](https://github.com/the-omega-institute/trureturing/issues/44857), [conjecture-lab#13](https://github.com/Addes4/conjecture-lab/pull/13) and [parter-counterexample](https://github.com/samoluka/parter-counterexample), all from 16 and 17 December 2026.

A graph G has property (P) if some nonsingular real symmetric matrix A, whose off-diagonal nonzero pattern is exactly the edge set of G, has an inverse with zero diagonal. The conjecture says that adding a missing edge to a non-complete graph with (P) keeps (P).

Take U = {u1, u2, u3, s1, s2} and V = {a, b, w1, w2, w3}, with edges ui a and ui b (six), s1 a, s2 b, and si wj (six). This graph is G_{3,2} from arXiv 2608.09869, where it is already shown to have (P).

**It has (P).** Put 3 on the diagonal at U, 1 on the diagonal at V, and 1 at every edge. The determinant is 108 and the inverse has zero diagonal.

**With the edge s1 s2 added it does not.** Suppose A works and let B = A⁻¹, so B has zero diagonal.

1. Sum the diagonal entries of AB = I over U, then over V. Both sums are 5. The edges between U and V contribute the same amount C to each, and s1 s2 is the only edge inside a side, so 5 = C + 2 A(s1,s2) B(s1,s2) and 5 = C. Hence B(s1,s2) = 0.
2. Each wj is adjacent only to s1 and s2. The (wj, s1) entry of AB is A(wj,wj) B(wj,s1) = 0, and the same holds with s2. The (wj, wj) entry is 1, so B(wj,s1) and B(wj,s2) are not both zero. Hence A(wj,wj) = 0.
3. The rows of A at w1, w2, w3 are then supported on the two columns s1 and s2, so they are linearly dependent and A is singular. Contradiction. ∎
