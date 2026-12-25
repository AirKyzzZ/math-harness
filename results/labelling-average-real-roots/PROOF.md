# Real-rootedness of the labelling average (Conjecture conj:Abar-real of arXiv 2612.29742)

Not the first proof: see [trureturing#46279](https://github.com/the-omega-institute/trureturing/issues/46279) and [Caleshu/math-conjectures](https://github.com/Caleshu/math-conjectures/blob/main/ResearchNotes/AverageMatchingRealRooted.md), both 21 December 2026.

## Statement

Let G be a finite simple graph with n vertices. A labelling is a bijection λ from V to {1,...,n}.
B(λ) is the real skew-symmetric matrix with B(λ)_{uv} = 1 if uv is an edge and λ(u) < λ(v), -1 if uv is an
edge and λ(u) > λ(v), and 0 otherwise. The paper sets A(G,λ,w) = w_1 I + s B(λ) with s^2 = w_2 and

  Abar(G; w_1, w_2) = (1/n!) Σ_λ det A(G,λ,w).

The determinant is a polynomial in w_1 and s^2, so the choice of square root does not matter. At w = (x,-1) we have
s = i or s = -i, and det(xI + iB) = det(xI - iB) by transposition.

**Theorem.** Every complex root of Abar(G; x, -1) is real.

Fix s with s^2 = -1. Then s is purely imaginary, so conj(s) = -s.

## Notation

H is the open upper half plane and H0 = H ∪ {0}. For N ≥ 1, f : V → {1,...,N} and z in C^V put

  K_f(u,v) = s sgn(f(v) - f(u)) if uv is an edge, and 0 otherwise,
  F(z,f) = det(I + diag(z) K_f).

The map f need not be injective, and sgn(0) = 0. K_f is Hermitian, since both s and sgn(f(v)-f(u)) change sign under the
conjugate transpose. For z in C^V, z[v:=t] denotes z with coordinate v replaced by t, and f[v:=a] is defined similarly.

## Step 1: three properties of F

Call a function Φ(z,f) *good* if

 (a) Φ(z,f) ≠ 0 whenever every z_v lies in H0;
 (b) for every v, z and f, the function t ↦ Φ(z[v:=t],f) is affine: Φ(z[v:=t],f) = Φ(z[v:=0],f) + tL;
 (c) Φ(z[v:=0],f) does not depend on f(v).

**F is good.**

(a) Suppose (I + diag(z)K)y = 0 with K = K_f, and put w = Ky. Then y_v = -z_v w_v. The number y*Ky = Σ conj(y_v) w_v is
real because K is Hermitian. It equals -Σ conj(z_v)|w_v|^2, so its imaginary part is Σ Im(z_v)|w_v|^2 = 0. Every term is
nonnegative, so for each v either z_v = 0 or w_v = 0. In both cases y_v = 0. So y = 0 and the matrix is invertible.

(b) Only row v of I + diag(z)K_f involves z_v, and it equals e_v + z_v (row v of K_f).

(c) If z_v = 0 then row v is e_v. A permutation σ contributes to the determinant only if it fixes v, and then no
off-diagonal entry of column v is used. No other entry depends on f(v).

## Step 2: the logarithmic derivative at 0

**Lemma 1.** Let c ≠ 0 and suppose c + tL ≠ 0 for all t in H. Then Im(L/c) ≤ 0.
Proof. If Im(L/c) > 0, then t = -c/L is in H and c + tL = 0. ∎

**Lemma 2.** Let c ≠ 0 and Im(L/c) ≤ 0. Then for t in H, |c + tL| ≥ (Im t/|t|)|c|. In particular c + tL ≠ 0 for t in H0.
Proof. c + tL = c t (1/t + L/c), and |1/t + L/c| ≥ -Im(1/t + L/c) ≥ -Im(1/t) = Im t/|t|^2. For t = 0 the last
claim is c ≠ 0. ∎

So if Φ is good, every z_v is in H0, and L is the slope in (b), then Im(L/Φ(z[v:=0],f)) ≤ 0. This uses (a) at the
points z[v:=t] with t in H0, and Lemma 1.

## Step 3: averaging one vertex keeps goodness

For a vertex v let (A_vΦ)(z,f) = Σ_{a=1}^N Φ(z, f[v:=a]).

**Lemma 3.** If Φ is good, so is A_vΦ.

Proof. (b) A sum of affine functions is affine.

(c) Let u be a vertex and set z_u = 0. If u = v, the sum over a does not see f(v). If u ≠ v, every summand is independent of
f(u) by (c) for Φ.

(a) Let all z_w be in H0 and let c = Φ(z[v:=0],f). By (c), Φ(z[v:=0],f[v:=a]) = c for every a. So
Φ(z,f[v:=a]) = c + z_v L_a with c ≠ 0 and Im(L_a/c) ≤ 0. Summing over a gives (A_vΦ)(z,f) = Nc + z_v Σ_a L_a. The ratio
(Σ_a L_a)/(Nc) is the mean of the L_a/c, so its imaginary part is ≤ 0. By Lemma 2, (A_vΦ)(z,f) ≠ 0. ∎

This is where the product structure of the set of all maps f is used: the value at z_v = 0 is the same for all a.

Applying A_v once for every vertex v to F gives a good function, and its value is Φ(z) = Σ_f F(z,f), over all N^n maps f.

**Lemma 4.** If Φ is good and every z_v is in H, then |Φ(z,f)| ≥ (Π_v Im z_v/|z_v|) |Φ(0,f)|.
Proof. Switch the coordinates from 0 to z_v one at a time. Each switch costs at most the factor of Lemma 2. ∎

Since F(0,f) = 1, taking all z_v = z in H gives, with θ = (Im z/|z|)^n > 0 independent of N,

  |Σ_f F(z,f)| ≥ θ N^n.                                                                                  (1)

(Here and below F(z,f) with a scalar z means z_v = z for all v.)

## Step 4: from maps to labellings

F(z,f) depends on f only through the comparisons f(u) < f(v). An injective f has the same comparisons as a unique labelling
λ_f. As σ runs over the permutations of V, λ_f∘σ runs once over all labellings. Hence for injective f

  Σ_σ F(z,f∘σ) = T(z), where T(z) = Σ_λ det(I + z s B(λ)).

For fixed σ, f ↦ f∘σ permutes the set of all maps, so

  n! Σ_f F(z,f) = Σ_f Σ_σ F(z,f∘σ) = #{injective f} T(z) + Σ_{f not injective} Σ_σ F(z,f∘σ).            (2)

All entries of I + zK_f have absolute value at most 1 + |z|, so |F(z,f)| ≤ M with M = n!(1+|z|)^n, independent of N and f.
For N ≥ max(n,1), Bernoulli's inequality bounds the number of non-injective maps:

  N^n - N(N-1)...(N-n+1) ≤ N^n - (N-n+1)^n ≤ N^n - N^n(1-n/N)^n ≤ n^2 N^{n-1}.

**T(z) ≠ 0 for z in H.** Suppose T(z) = 0. Then (1) and (2) give θN^n ≤ n^2 N^{n-1} M, that is Nθ ≤ n^2 M, for every
N ≥ max(n,1). This is false for large N.

## Step 5: conclusion

Let Im x < 0. Then z = 1/x is in H and Σ_λ det(xI + sB(λ)) = x^n T(1/x) ≠ 0.

Let Im x > 0. Then det(xI + sB) = (-1)^n det((-x)I + (-s)B), and (-s)^2 = -1, Im(-x) < 0. The previous case, applied with
-s in place of s, shows that the sum over λ is again nonzero.

So Abar(G; x, -1) has no root off the real axis. ∎

## Remarks

- No limit of polynomials, continuity of roots, Hurwitz theorem or multivariate stability theory is used.
- The proof uses only that K_f is Hermitian and that K_f(u,v) depends on f(u) and f(v) alone. So the statement also holds
  with real symmetric edge weights. The Lean file does not state that version.

## Lean

Solution.lean contains the full proof and Challenge.lean the statement alone. Correspondence: Step 1 is `good_det`; Step 2 is
`im_ratio_nonpos`, `ne_zero_of_im_ratio` and `norm_lower`; Step 3 is `Good.avg`, `exists_averaged`, `Good.lower` and
`Good.sum_lower`; Step 4 is `sum_perm_orderDet`, `sum_perm_sum`, `card_noninjective_le` and `sum_labellings_ne_zero`;
Step 5 is `sum_det_ne_zero` and `abar_real_rooted`.
