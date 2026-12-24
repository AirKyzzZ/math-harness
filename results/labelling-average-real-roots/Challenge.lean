import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

namespace TanhCycle

open Classical in
/-- The matching matrix `A(G, λ, w)` of arXiv 2612.29742, equation `eq:A`, with `s ^ 2 = w₂`. -/
noncomputable def matchingMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : V ≃ Fin (Fintype.card V)) {R : Type*} [CommRing R] (w₁ s : R) :
    Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) R :=
  Matrix.of fun i j =>
    if i = j then w₁
    else if G.Adj (lam.symm i) (lam.symm j) then (if i < j then s else -s)
    else 0

open Classical in
/-- `Ā(G; w₁, s ^ 2)`: the average of `det A(G, λ, w)` over all labellings `λ`. -/
noncomputable def abar {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Type*} [CommRing R] [Algebra ℚ R] (w₁ s : R) : R :=
  ((Fintype.card V).factorial : ℚ)⁻¹ •
    ∑ lam : V ≃ Fin (Fintype.card V), (matchingMatrix G lam w₁ s).det

/-- Conjecture `conj:Abar-real`: `Ā(G; x, -1)` has only real roots. -/
theorem abar_real_rooted {V : Type*} [Fintype V] (G : SimpleGraph V) {s : ℂ} (hs : s ^ 2 = -1)
    {z : ℂ} (hz : (abar G (Polynomial.X : Polynomial ℂ) (Polynomial.C s)).IsRoot z) :
    z.im = 0 := by
  sorry

end TanhCycle
