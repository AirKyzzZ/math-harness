import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Field

open Matrix

namespace Parter

variable {V : Type} [Fintype V] [DecidableEq V]

-- arXiv 2612.24884, definition of property (P), with S(G) unfolded.
def HasPropertyP (G : SimpleGraph V) : Prop :=
  ∃ A : Matrix V V ℝ, A.IsSymm ∧ (∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)) ∧
    A.det ≠ 0 ∧ ∀ i, A⁻¹ i i = 0

-- arXiv 2612.24884, Conjecture conj-1, for finite connected graphs.
def EdgeOnePerturbationConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → G ≠ ⊤ → HasPropertyP G →
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → HasPropertyP (G ⊔ SimpleGraph.edge u v)

def edgeList : List (Fin 10 × Fin 10) :=
  [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (4, 6),
   (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)]

-- u1,u2,u3,s1,s2 = 0,..,4 and a,b,w1,w2,w3 = 5,..,9.
def G32 : SimpleGraph (Fin 10) where
  Adj i j := (i, j) ∈ edgeList ∨ (j, i) ∈ edgeList
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G32.Adj := fun i j =>
  inferInstanceAs (Decidable ((i, j) ∈ edgeList ∨ (j, i) ∈ edgeList))

def witnessA : Fin 10 → Fin 10 → ℤ :=
  ![![3, 0, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 3, 0, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 3, 0, 0, 1, 1, 0, 0, 0],
    ![0, 0, 0, 3, 0, 1, 0, 1, 1, 1],
    ![0, 0, 0, 0, 3, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 0, 1, 0, 0, 0, 0],
    ![1, 1, 1, 0, 1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 1, 1, 0, 0, 0, 0, 1]]

def witnessC : Fin 10 → Fin 10 → ℤ :=
  ![![0, -2, -2, 1, 1, 3, 3, -2, -2, -2],
    ![-2, 0, -2, 1, 1, 3, 3, -2, -2, -2],
    ![-2, -2, 0, 1, 1, 3, 3, -2, -2, -2],
    ![1, 1, 1, 0, -3, -3, 0, 3, 3, 3],
    ![1, 1, 1, -3, 0, 0, -3, 3, 3, 3],
    ![3, 3, 3, -3, 0, 0, -9, 3, 3, 3],
    ![3, 3, 3, 0, -3, -9, 0, 3, 3, 3],
    ![-2, -2, -2, 3, 3, 3, 3, 0, -6, -6],
    ![-2, -2, -2, 3, 3, 3, 3, -6, 0, -6],
    ![-2, -2, -2, 3, 3, 3, 3, -6, -6, 0]]

lemma witness_mul (i j : Fin 10) :
    ∑ k, witnessA i k * witnessC k j = if i = j then 6 else 0 := by
  revert i j; decide +kernel

lemma witness_symm (i j : Fin 10) : witnessA j i = witnessA i j := by
  revert i j; decide +kernel

lemma witness_support (i j : Fin 10) : i ≠ j → (witnessA i j ≠ 0 ↔ G32.Adj i j) := by
  revert i j; decide +kernel

lemma witness_diag (i : Fin 10) : witnessC i i = 0 := by
  revert i; decide +kernel

theorem G32_hasPropertyP : HasPropertyP G32 := by
  let A : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => (witnessA i j : ℝ)
  let B : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => (witnessC i j : ℝ) / 6
  have hAB : A * B = 1 := by
    ext i j
    have h : (∑ k, (witnessA i k : ℝ) * witnessC k j) = if i = j then 6 else 0 := by
      exact_mod_cast witness_mul i j
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> norm_num
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp [A, witness_symm i j]
  · intro i j hij
    simpa [A] using witness_support i j hij
  · intro h
    have := congrArg Matrix.det hAB
    simp [Matrix.det_mul, h] at this
  · intro i
    rw [Matrix.inv_eq_right_inv hAB]
    simp [B, witness_diag i]

theorem G32_connected : G32.Connected := by
  have h : ∀ i, G32.Reachable 3 i := by
    have e : ∀ i j, G32.Adj i j → G32.Reachable i j := fun _ _ h => h.reachable
    have h5 := e 3 5 (by decide)
    have h7 := e 3 7 (by decide)
    have h4 := h7.trans (e 7 4 (by decide))
    intro i
    fin_cases i
    · exact h5.trans (e 5 0 (by decide))
    · exact h5.trans (e 5 1 (by decide))
    · exact h5.trans (e 5 2 (by decide))
    · exact .refl _
    · exact h4
    · exact h5
    · exact h4.trans (e 4 6 (by decide))
    · exact h7
    · exact e 3 8 (by decide)
    · exact e 3 9 (by decide)
  exact ⟨fun i j => (h i).symm.trans (h j)⟩

lemma no_three_rows_in_two_columns (x y p q : Fin 3 → ℝ)
    (h : ∀ i j, x i * p j + y i * q j = if i = j then 1 else 0) : False := by
  have key : ∀ m : Fin 3 → Fin 3 → ℝ, (∀ i j, m i j = x i * p j + y i * q j) →
      m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) - m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0)
        + m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0) = 0 := by
    intro m hm
    simp only [hm]
    ring
  have := key (fun i j => if i = j then 1 else 0) fun i j => (h i j).symm
  norm_num at this

lemma sum_ten (f : Fin 10 → ℝ) :
    ∑ k, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

theorem G32_edge_not_hasPropertyP : ¬ HasPropertyP (G32 ⊔ SimpleGraph.edge 3 4) := by
  rintro ⟨A, hsymm, hsupp, hdet, hdiag⟩
  obtain ⟨B, hB⟩ : ∃ B, B = A⁻¹ := ⟨_, rfl⟩
  have hAB : A * B = 1 := by rw [hB]; exact Matrix.mul_nonsing_inv A hdet.isUnit
  have hBs : B.IsSymm := by
    rw [hB, Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymm.eq]
  have hBd : ∀ i, B i i = 0 := by rw [hB]; exact hdiag
  have hA : ∀ i j, A i j = A j i := fun i j => hsymm.apply j i
  have hBc : ∀ i j, B i j = B j i := fun i j => hBs.apply j i
  have zero : ∀ i j, i ≠ j ∧ ¬ G32.Adj i j ∧ ¬ (i = 3 ∧ j = 4) ∧ ¬ (i = 4 ∧ j = 3) →
      A i j = 0 := by
    rintro i j ⟨hij, h, h1, h2⟩
    by_contra hne
    have := (hsupp i j hij).1 hne
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at this
    tauto
  have h34 : A 3 4 ≠ 0 := (hsupp 3 4 (by decide)).2 (by
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]; right; decide)
  have row : ∀ i j, ∑ k, A i k * B k j = if i = j then 1 else 0 := fun i j => by
    rw [← Matrix.mul_apply, hAB, Matrix.one_apply]
  have t0 := row 0 0
  have t1 := row 1 1
  have t2 := row 2 2
  have t3 := row 3 3
  have t4 := row 4 4
  have t5 := row 5 5
  have t6 := row 6 6
  have t7 := row 7 7
  have t8 := row 8 8
  have t9 := row 9 9
  simp (discharger := decide) only [sum_ten, zero, hBd, mul_zero, zero_mul, add_zero, zero_add,
    ite_true] at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  have hprod : A 3 4 * B 3 4 = 0 := by
    simp only [hA 5 0, hA 6 0, hA 5 1, hA 6 1, hA 5 2, hA 6 2, hA 5 3, hA 6 4, hA 7 3, hA 8 3, hA 9 3, hA 7 4, hA 8 4, hA 9 4, hA 4 3,
      hBc 5 0, hBc 6 0, hBc 5 1, hBc 6 1, hBc 5 2, hBc 6 2, hBc 5 3, hBc 6 4, hBc 7 3, hBc 8 3, hBc 9 3, hBc 7 4, hBc 8 4, hBc 9 4, hBc 4 3] at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
    linear_combination (t0 + t1 + t2 + t3 + t4 - t5 - t6 - t7 - t8 - t9) / 2
  have hB34 : B 3 4 = 0 := (mul_eq_zero.1 hprod).resolve_left h34
  have hB43 : B 4 3 = 0 := by rw [hBc, hB34]
  have d7 : A 7 7 = 0 := by
    have p := row 7 3
    have q := row 7 4
    simp (discharger := decide) only [sum_ten, zero, hBd, hB34, hB43, mul_zero, zero_mul,
      add_zero, zero_add, ite_eq_right] at p q
    by_contra hne
    have p' := (mul_eq_zero.1 p).resolve_left hne
    have q' := (mul_eq_zero.1 q).resolve_left hne
    rw [hBc 3 7, hBc 4 7, p', q'] at t7
    norm_num at t7
  have d8 : A 8 8 = 0 := by
    have p := row 8 3
    have q := row 8 4
    simp (discharger := decide) only [sum_ten, zero, hBd, hB34, hB43, mul_zero, zero_mul,
      add_zero, zero_add, ite_eq_right] at p q
    by_contra hne
    have p' := (mul_eq_zero.1 p).resolve_left hne
    have q' := (mul_eq_zero.1 q).resolve_left hne
    rw [hBc 3 8, hBc 4 8, p', q'] at t8
    norm_num at t8
  have d9 : A 9 9 = 0 := by
    have p := row 9 3
    have q := row 9 4
    simp (discharger := decide) only [sum_ten, zero, hBd, hB34, hB43, mul_zero, zero_mul,
      add_zero, zero_add, ite_eq_right] at p q
    by_contra hne
    have p' := (mul_eq_zero.1 p).resolve_left hne
    have q' := (mul_eq_zero.1 q).resolve_left hne
    rw [hBc 3 9, hBc 4 9, p', q'] at t9
    norm_num at t9
  let w : Fin 3 → Fin 10 := ![7, 8, 9]
  refine no_three_rows_in_two_columns (fun i => A (w i) 3) (fun i => A (w i) 4)
    (fun j => B 3 (w j)) (fun j => B 4 (w j)) fun i j => ?_
  have r := row (w i) (w j)
  fin_cases i <;> fin_cases j <;>
    simpa (discharger := decide) [w, sum_ten, zero, d7, d8, d9] using r

theorem edgeOnePerturbationConjecture_false : ¬ EdgeOnePerturbationConjecture := by
  intro h
  exact G32_edge_not_hasPropertyP
    (h (Fin 10) G32 G32_connected (fun e => absurd (e ▸ (by decide : ¬ G32.Adj 3 4)) (by simp))
      G32_hasPropertyP 3 4 (by decide) (by decide))

end Parter

#print axioms Parter.edgeOnePerturbationConjecture_false
