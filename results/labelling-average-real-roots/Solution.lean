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

open Matrix Finset Function

section Stability

def Upper (z : ℂ) : Prop := z = 0 ∨ 0 < z.im

structure Good {V Ω : Type*} [DecidableEq V] (F : (V → ℂ) → (V → Ω) → ℂ) : Prop where
  ne_zero : ∀ z f, (∀ v, Upper (z v)) → F z f ≠ 0
  affine : ∀ z f v, ∃ L, ∀ t, F (update z v t) f = F (update z v 0) f + t * L
  indep : ∀ z f v a, F (update z v 0) (update f v a) = F (update z v 0) f

lemma im_ratio_nonpos {c L : ℂ} (h : ∀ t : ℂ, 0 < t.im → c + t * L ≠ 0) :
    (L / c).im ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hr : L / c ≠ 0 := by
    intro h0
    rw [h0] at hpos
    simp at hpos
  have hL : L ≠ 0 := by
    rintro rfl
    simp at hr
  refine h (-(L / c)⁻¹) ?_ ?_
  · rw [Complex.neg_im, Complex.inv_im]
    have := Complex.normSq_pos.mpr hr
    rw [neg_div, neg_neg]
    positivity
  · field_simp
    ring

lemma ne_zero_of_im_ratio {c L t : ℂ} (hc : c ≠ 0) (h : (L / c).im ≤ 0) (ht : Upper t) :
    c + t * L ≠ 0 := by
  intro h0
  rcases ht with rfl | ht
  · simp at h0
    exact hc h0
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have h1 : L / c = -t⁻¹ := by
    field_simp
    linear_combination h0
  rw [h1, Complex.neg_im, Complex.inv_im, neg_div, neg_neg] at h
  have := div_pos ht (Complex.normSq_pos.mpr ht0)
  linarith

lemma norm_lower {c L t : ℂ} (hc : c ≠ 0) (h : (L / c).im ≤ 0) (ht : 0 < t.im) :
    t.im / ‖t‖ * ‖c‖ ≤ ‖c + t * L‖ := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  have h1 : c + t * L = c * (t * (t⁻¹ + L / c)) := by
    field_simp
  have h2 : t.im / ‖t‖ ≤ ‖t * (t⁻¹ + L / c)‖ := by
    have h3 : t.im / ‖t‖ ^ 2 ≤ ‖t⁻¹ + L / c‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      refine le_trans ?_ (neg_le_abs _)
      rw [Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div]
      linarith
    have hn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    rw [norm_mul]
    calc t.im / ‖t‖ = ‖t‖ * (t.im / ‖t‖ ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  rw [h1, norm_mul, mul_comm]
  gcongr

variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

omit [Fintype V] in
lemma upper_update {z : V → ℂ} (hz : ∀ v, Upper (z v)) (v : V) {t : ℂ} (ht : Upper t) :
    ∀ w, Upper (update z v t w) := by
  intro w
  by_cases h : w = v
  · subst h
    simpa using ht
  · simpa [h] using hz w

omit [Fintype V] [Fintype Ω] in
lemma Good.im_ratio {F : (V → ℂ) → (V → Ω) → ℂ} (hF : Good F) {z : V → ℂ}
    (hz : ∀ v, Upper (z v)) (f : V → Ω) (v : V) {L : ℂ}
    (hL : ∀ t, F (update z v t) f = F (update z v 0) f + t * L) :
    (L / F (update z v 0) f).im ≤ 0 := by
  refine im_ratio_nonpos ?_
  intro t ht
  rw [← hL t]
  exact hF.ne_zero _ _ (upper_update hz v (Or.inr ht))

def avg (v : V) (F : (V → ℂ) → (V → Ω) → ℂ) : (V → ℂ) → (V → Ω) → ℂ :=
  fun z f => ∑ a, F z (update f v a)

omit [Fintype V] in
lemma Good.avg [Nonempty Ω] {F : (V → ℂ) → (V → Ω) → ℂ} (hF : Good F) (v : V) :
    Good (avg v F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z f hz
    choose L hL using fun a => hF.affine z (update f v a) v
    set c := F (update z v 0) f with hc
    have hc0 : c ≠ 0 := hF.ne_zero _ _ (upper_update hz v (Or.inl rfl))
    have hr : ∀ a, (L a / c).im ≤ 0 := by
      intro a
      have := hF.im_ratio hz (update f v a) v (hL a)
      rwa [hF.indep] at this
    have hs : TanhCycle.avg v F z f = (Fintype.card Ω : ℂ) * c + z v * ∑ a, L a := by
      unfold TanhCycle.avg
      have : ∀ a, F z (update f v a) = c + z v * L a := by
        intro a
        have := hL a (z v)
        rwa [update_eq_self, hF.indep] at this
      simp_rw [this]
      rw [sum_add_distrib, ← mul_sum]
      simp
    have hN : (Fintype.card Ω : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [hs]
    refine ne_zero_of_im_ratio (mul_ne_zero hN hc0) ?_ (hz v)
    have : (∑ a, L a) / ((Fintype.card Ω : ℂ) * c)
        = ((Fintype.card Ω : ℝ)⁻¹ : ℝ) * ∑ a, L a / c := by
      rw [← sum_div]
      push_cast
      field_simp
    rw [this, Complex.im_ofReal_mul, Complex.im_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sum_nonpos fun a _ => hr a)
  · intro z f u
    choose L hL using fun a => hF.affine z (update f v a) u
    refine ⟨∑ a, L a, fun t => ?_⟩
    unfold TanhCycle.avg
    simp_rw [hL _ t]
    rw [sum_add_distrib, ← mul_sum]
  · intro z f u a
    unfold TanhCycle.avg
    refine sum_congr rfl fun b _ => ?_
    by_cases h : u = v
    · subst h
      rw [update_idem]
    · rw [update_comm h, hF.indep]

lemma sum_avg (F : (V → ℂ) → (V → Ω) → ℂ) (v : V) (z : V → ℂ) :
    ∑ f, avg v F z f = (Fintype.card Ω : ℂ) * ∑ f, F z f := by
  let e : ((V → Ω) × Ω) → ((V → Ω) × Ω) := fun p => (update p.1 v p.2, p.1 v)
  have he : Involutive e := by
    rintro ⟨f, a⟩
    simp [e]
  have h1 : ∑ f, avg v F z f = ∑ p : (V → Ω) × Ω, F z (e p).1 := by
    rw [Fintype.sum_prod_type]
    rfl
  have h2 : ∑ p : (V → Ω) × Ω, F z (e p).1 = ∑ p : (V → Ω) × Ω, F z p.1 :=
    Equiv.sum_comp he.toPerm (fun p : (V → Ω) × Ω => F z p.1)
  rw [h1, h2, Fintype.sum_prod_type]
  simp [mul_sum]

lemma exists_averaged [Nonempty Ω] {F : (V → ℂ) → (V → Ω) → ℂ} (hF : Good F) (U : Finset V) :
    ∃ Φ : (V → ℂ) → (V → Ω) → ℂ, Good Φ ∧
      (∃ c : ℂ, c ≠ 0 ∧ ∀ z, ∑ f, Φ z f = c * ∑ f, F z f) ∧
      ∀ z f g, (∀ v, v ∉ U → f v = g v) → Φ z f = Φ z g := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨F, hF, ⟨1, one_ne_zero, by simp⟩, fun z f g h => ?_⟩
    rw [funext fun v => h v (by simp)]
  | insert v U _ ih =>
    obtain ⟨Φ, hΦ, ⟨c, hc, hs⟩, hi⟩ := ih
    refine ⟨avg v Φ, hΦ.avg v, ⟨Fintype.card Ω * c, ?_, ?_⟩, ?_⟩
    · exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hc
    · intro z
      rw [sum_avg, hs, mul_assoc]
    · intro z f g h
      refine sum_congr rfl fun a _ => hi z _ _ fun w hw => ?_
      by_cases hwv : w = v
      · subst hwv
        simp
      · simpa [hwv] using h w (by simp [hwv, hw])

omit [Fintype Ω] in
lemma Good.lower {F : (V → ℂ) → (V → Ω) → ℂ} (hF : Good F) {z : V → ℂ}
    (hz : ∀ v, 0 < (z v).im) (f : V → Ω) :
    (∏ v, (z v).im / ‖z v‖) * ‖F 0 f‖ ≤ ‖F z f‖ := by
  have key : ∀ U : Finset V, (∏ v ∈ U, (z v).im / ‖z v‖) * ‖F 0 f‖
      ≤ ‖F (fun v => if v ∈ U then z v else 0) f‖ := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp [← Pi.zero_def]
    | insert v U hv ih =>
      set y : V → ℂ := fun v => if v ∈ U then z v else 0 with hy
      have hyu : ∀ w, Upper (y w) := by
        intro w
        by_cases h : w ∈ U
        · exact Or.inr (by simpa [hy, h] using hz w)
        · exact Or.inl (by simp [hy, h])
      have h0 : update y v 0 = y := by
        rw [update_eq_iff]
        simp [hy, hv]
      have h1 : (fun w => if w ∈ insert v U then z w else 0) = update y v (z v) := by
        funext w
        by_cases h : w = v
        · subst h
          simp
        · simp [hy, h]
      obtain ⟨L, hL⟩ := hF.affine y f v
      have hr := hF.im_ratio hyu f v hL
      have hc := hF.ne_zero _ f (upper_update hyu v (Or.inl rfl))
      rw [h1, hL, prod_insert hv, mul_assoc]
      refine le_trans ?_ (norm_lower hc hr (hz v))
      rw [h0]
      have := (hz v).le
      gcongr
  simpa using key univ

theorem Good.sum_lower [Nonempty Ω] {F : (V → ℂ) → (V → Ω) → ℂ} (hF : Good F) {z : V → ℂ}
    (hz : ∀ v, 0 < (z v).im) :
    (∏ v, (z v).im / ‖z v‖) * ‖∑ f, F 0 f‖ ≤ ‖∑ f, F z f‖ := by
  obtain ⟨Φ, hΦ, ⟨c, hc, hs⟩, hi⟩ := exists_averaged hF univ
  obtain ⟨f₀⟩ : Nonempty (V → Ω) := inferInstance
  have hconst : ∀ y, c * ∑ f, F y f = (Fintype.card (V → Ω) : ℂ) * Φ y f₀ := by
    intro y
    rw [← hs, sum_congr rfl fun f _ => hi y f f₀ (by simp)]
    simp
  have hl := hΦ.lower hz f₀
  have hn : ∀ y, ‖c‖ * ‖∑ f, F y f‖ = (Fintype.card (V → Ω) : ℝ) * ‖Φ y f₀‖ := by
    intro y
    rw [← norm_mul, hconst, norm_mul, Complex.norm_natCast]
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine le_of_mul_le_mul_left ?_ hcp
  rw [hn z, mul_left_comm, hn 0, mul_left_comm]
  gcongr

lemma det_one_add_diagonal_mul_ne_zero {K : Matrix V V ℂ} (hK : K.IsHermitian) {z : V → ℂ}
    (hz : ∀ v, Upper (z v)) : (1 + diagonal z * K).det ≠ 0 := by
  intro h0
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hy0
  set w := K *ᵥ y with hw
  have hyw : ∀ v, y v = -(z v * w v) := by
    intro v
    have := congrFun hy v
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec, Pi.add_apply, mulVec_diagonal] at this
    exact eq_neg_of_add_eq_zero_left this
  have him : (star y ⬝ᵥ w).im = 0 := hK.im_star_dotProduct_mulVec_self y
  have hsum : ∑ v, (z v).im * Complex.normSq (w v) = 0 := by
    rw [← him, dotProduct, Complex.im_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [Pi.star_apply, hyw v]
    simp [Complex.normSq_apply]
    ring
  have hnn : ∀ v ∈ univ, 0 ≤ (z v).im * Complex.normSq (w v) := by
    intro v _
    refine mul_nonneg ?_ (Complex.normSq_nonneg _)
    rcases hz v with h | h
    · simp [h]
    · exact h.le
  funext v
  have hv := (sum_eq_zero_iff_of_nonneg hnn).mp hsum v (mem_univ v)
  rw [hyw v]
  rcases hz v with h | h
  · simp [h]
  · rcases mul_eq_zero.mp hv with h' | h'
    · exact absurd h' h.ne'
    · simp [Complex.normSq_eq_zero.mp h']

lemma det_eq_of_row_unit {M M' : Matrix V V ℂ} (v : V) (hM : ∀ j, j ≠ v → M v j = 0)
    (hM' : ∀ j, j ≠ v → M' v j = 0) (h : ∀ i j, (j = v → i = v) → M i j = M' i j) :
    M.det = M'.det := by
  rw [det_apply, det_apply]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  by_cases hσ : σ v = v
  · exact prod_congr rfl fun i _ => h _ _ (by rintro rfl; exact hσ)
  · have hne : σ.symm v ≠ v := by
      intro h'
      exact hσ (by rw [← h', Equiv.apply_symm_apply, h'])
    rw [prod_eq_zero (mem_univ (σ.symm v)) (by simpa using hM _ hne),
      prod_eq_zero (mem_univ (σ.symm v)) (by simpa using hM' _ hne)]

omit [Fintype Ω] in
theorem good_det {K : (V → Ω) → Matrix V V ℂ} (hH : ∀ f, (K f).IsHermitian)
    (hloc : ∀ f v a i j, i ≠ v → j ≠ v → K (update f v a) i j = K f i j) :
    Good fun z f => (1 + diagonal z * K f).det := by
  refine ⟨fun z f hz => det_one_add_diagonal_mul_ne_zero (hH f) hz, ?_, ?_⟩
  · intro z f v
    refine ⟨((1 + diagonal z * K f).updateRow v (K f v)).det, fun t => ?_⟩
    have hrow : ∀ t, 1 + diagonal (update z v t) * K f
        = (1 + diagonal z * K f).updateRow v ((1 : Matrix V V ℂ) v + t • K f v) := by
      intro t
      ext i j
      by_cases h : i = v
      · subst h
        simp
      · simp [h]
    rw [hrow t, hrow 0, det_updateRow_add, det_updateRow_smul]
    simp
  · intro z f v a
    refine det_eq_of_row_unit v ?_ ?_ ?_
    · intro j hj
      simp [hj.symm]
    · intro j hj
      simp [hj.symm]
    · intro i j hij
      by_cases hi : i = v
      · subst hi
        simp
      · have hj : j ≠ v := fun h => hi (hij h)
        simp [hi, hloc f v a i j hi hj]

end Stability

section Orders

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
noncomputable def orderKernel (G : SimpleGraph V) (s : ℂ) {N : ℕ} (f : V → Fin N) : Matrix V V ℂ :=
  Matrix.of fun i j =>
    if G.Adj i j then (if f i < f j then s else if f j < f i then -s else 0) else 0

noncomputable def orderDet (G : SimpleGraph V) (s z : ℂ) {N : ℕ} (f : V → Fin N) : ℂ :=
  (1 + diagonal (fun _ => z) * orderKernel G s f).det

lemma star_eq_neg {s : ℂ} (hs : s ^ 2 = -1) : star s = -s := by
  have h : (s - Complex.I) * (s + Complex.I) = 0 := by
    linear_combination hs - Complex.I_sq
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h]
    simp
  · rw [eq_neg_of_add_eq_zero_left h]
    simp

omit [Fintype V] [DecidableEq V] in
lemma orderKernel_isHermitian (G : SimpleGraph V) {s : ℂ} (hs : s ^ 2 = -1) {N : ℕ}
    (f : V → Fin N) : (orderKernel G s f).IsHermitian := by
  ext i j
  have h := star_eq_neg hs
  simp only [orderKernel, conjTranspose_apply, of_apply]
  by_cases hij : G.Adj i j
  · rcases lt_trichotomy (f i) (f j) with h1 | h1 | h1
    · simp only [hij, hij.symm, h1, h1.not_gt, ite_true, ite_false, star_neg, h, neg_neg]
    · simp [hij, h1]
    · simp only [hij, hij.symm, h1, h1.not_gt, ite_true, ite_false, h]
  · have hji : ¬ G.Adj j i := fun h' => hij h'.symm
    simp [hij, hji]

lemma orderDet_sum_lower (G : SimpleGraph V) {s z : ℂ} (hs : s ^ 2 = -1) (hz : 0 < z.im)
    {N : ℕ} (hN : 0 < N) :
    (z.im / ‖z‖) ^ Fintype.card V * (N : ℝ) ^ Fintype.card V
      ≤ ‖∑ f : V → Fin N, orderDet G s z f‖ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hgood : Good fun (z : V → ℂ) (f : V → Fin N) => (1 + diagonal z * orderKernel G s f).det := by
    refine good_det (orderKernel_isHermitian G hs) ?_
    intro f v a i j hi hj
    simp [orderKernel, hi, hj]
  have h := hgood.sum_lower (z := fun _ => z) (fun _ => hz)
  simpa [orderDet, ← Pi.zero_def, div_pow] using h

lemma orderDet_norm_le (G : SimpleGraph V) {s z : ℂ} (hs : s ^ 2 = -1) {N : ℕ} (f : V → Fin N) :
    ‖orderDet G s z f‖ ≤ (Fintype.card V).factorial * (1 + ‖z‖) ^ Fintype.card V := by
  have hsn : ‖s‖ = 1 := by
    have : ‖s‖ ^ 2 = 1 := by rw [← norm_pow, hs]; simp
    nlinarith [norm_nonneg s]
  have hb : ∀ i j, ‖(1 + diagonal (fun _ => z) * orderKernel G s f : Matrix V V ℂ) i j‖
      ≤ 1 + ‖z‖ := by
    intro i j
    rw [Matrix.add_apply, diagonal_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Matrix.one_apply]
      split_ifs <;> simp
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      simp only [orderKernel, of_apply]
      split_ifs <;> simp [hsn]
  have h := Matrix.det_le (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) hb
  rw [nsmul_eq_mul] at h
  exact h

omit [DecidableEq V] in
lemma exists_labelling {N : ℕ} {f : V → Fin N} (hf : Injective f) :
    ∃ lam : V ≃ Fin (Fintype.card V), ∀ i j, lam i < lam j ↔ f i < f j := by
  have hc : (univ.image f).card = Fintype.card V := card_image_of_injective _ hf
  let e := (univ.image f).orderIsoOfFin hc
  let g : V → univ.image f := fun v => ⟨f v, mem_image_of_mem f (mem_univ v)⟩
  have hg : Bijective g := by
    constructor
    · intro a b hab
      exact hf (congrArg Subtype.val hab)
    · rintro ⟨y, hy⟩
      obtain ⟨v, _, rfl⟩ := mem_image.mp hy
      exact ⟨v, rfl⟩
  refine ⟨(Equiv.ofBijective g hg).trans e.symm.toEquiv, fun i j => ?_⟩
  change e.symm (g i) < e.symm (g j) ↔ _
  rw [e.symm.lt_iff_lt]
  rfl

lemma sum_perm_orderDet (G : SimpleGraph V) (s z : ℂ) {N : ℕ} {f : V → Fin N} (hf : Injective f) :
    ∑ σ : Equiv.Perm V, orderDet G s z (f ∘ σ)
      = ∑ lam : V ≃ Fin (Fintype.card V), orderDet G s z lam := by
  obtain ⟨lam, hlam⟩ := exists_labelling hf
  let e : Equiv.Perm V ≃ (V ≃ Fin (Fintype.card V)) :=
    ⟨fun σ => σ.trans lam, fun μ => μ.trans lam.symm, fun σ => by ext; simp, fun μ => by ext; simp⟩
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun σ _ => ?_
  have : orderKernel G s (f ∘ σ) = orderKernel G s (e σ) := by
    ext i j
    simp [orderKernel, e, hlam]
  rw [orderDet, orderDet, this]

lemma card_noninjective_le {N : ℕ} (hN : 0 < N) (hn : Fintype.card V ≤ N) :
    (N : ℝ) * (univ.filter fun f : V → Fin N => ¬ Injective f).card
      ≤ (Fintype.card V : ℝ) ^ 2 * (N : ℝ) ^ Fintype.card V := by
  set n := Fintype.card V with hnd
  have h1 : (univ.filter fun f : V → Fin N => Injective f).card = N.descFactorial n := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding V (Fin N)),
      Fintype.card_embedding_eq, Fintype.card_fin]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (V → Fin N))) (fun f => Injective f)
  rw [h1, card_univ, Fintype.card_fun, Fintype.card_fin, ← hnd] at h2
  have h3 : ((N + 1 - n : ℕ) : ℝ) ^ n ≤ (N.descFactorial n : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial N n
  have h2' : (N.descFactorial n : ℝ) + (univ.filter fun f : V → Fin N => ¬ Injective f).card
      = (N : ℝ) ^ n := by exact_mod_cast h2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h4 : (N : ℝ) ^ n * (1 + n * (-(n / N) : ℝ)) ≤ ((N + 1 - n : ℕ) : ℝ) ^ n := by
    have hb : (1 + n * (-(n / N) : ℝ)) ≤ (1 + -(n / N) : ℝ) ^ n := by
      refine one_add_mul_le_pow ?_ n
      have : (n / N : ℝ) ≤ 1 := (div_le_one hN').mpr hn'
      linarith
    calc (N : ℝ) ^ n * (1 + n * (-(n / N) : ℝ)) ≤ (N : ℝ) ^ n * (1 + -(n / N) : ℝ) ^ n := by gcongr
      _ = ((N : ℝ) - n) ^ n := by
        rw [← mul_pow]
        congr 1
        field_simp
        ring
      _ ≤ _ := by
        have : 0 ≤ (N : ℝ) - n := by linarith
        gcongr
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith
  have h5 : ((univ.filter fun f : V → Fin N => ¬ Injective f).card : ℝ)
      ≤ (N : ℝ) ^ n * (n * (n / N)) := by linarith
  calc (N : ℝ) * (univ.filter fun f : V → Fin N => ¬ Injective f).card
      ≤ N * ((N : ℝ) ^ n * (n * (n / N))) := by gcongr
    _ = _ := by field_simp

lemma sum_perm_sum (G : SimpleGraph V) (s z : ℂ) (N : ℕ) :
    ((Fintype.card V).factorial : ℂ) * ∑ f : V → Fin N, orderDet G s z f
      = ∑ f : V → Fin N, ∑ σ : Equiv.Perm V, orderDet G s z (f ∘ σ) := by
  rw [sum_comm]
  have h : ∀ σ : Equiv.Perm V, ∑ f : V → Fin N, orderDet G s z (f ∘ σ)
      = ∑ f : V → Fin N, orderDet G s z f := by
    intro σ
    exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin N))) _ _ fun f => rfl
  rw [sum_congr rfl fun σ _ => h σ, sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]

lemma sum_perm_norm_le (G : SimpleGraph V) {s z : ℂ} (N : ℕ)
    (h0 : ∑ lam : V ≃ Fin (Fintype.card V), orderDet G s z lam = 0)
    {M : ℝ} (hM : ∀ f : V → Fin N, ‖orderDet G s z f‖ ≤ M) :
    ‖∑ f : V → Fin N, ∑ σ : Equiv.Perm V, orderDet G s z (f ∘ σ)‖
      ≤ (univ.filter fun f : V → Fin N => ¬ Injective f).card * ((Fintype.card V).factorial * M) := by
  have hinj : ∑ f ∈ univ.filter (fun f : V → Fin N => Injective f),
      ∑ σ : Equiv.Perm V, orderDet G s z (f ∘ σ) = 0 := by
    refine sum_eq_zero fun f hf => ?_
    rw [sum_perm_orderDet G s z (mem_filter.mp hf).2, h0]
  rw [← sum_filter_add_sum_filter_not univ (fun f : V → Fin N => Injective f), hinj, zero_add]
  have hσ : ∀ f : V → Fin N, ‖∑ σ : Equiv.Perm V, orderDet G s z (f ∘ σ)‖
      ≤ (Fintype.card V).factorial * M := by
    intro f
    calc ‖∑ σ : Equiv.Perm V, orderDet G s z (f ∘ σ)‖
        ≤ ∑ σ : Equiv.Perm V, ‖orderDet G s z (f ∘ σ)‖ := norm_sum_le _ _
      _ ≤ ∑ _σ : Equiv.Perm V, M := sum_le_sum fun σ _ => hM _
      _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  refine (norm_sum_le_of_le _ fun f _ => hσ f).trans ?_
  rw [sum_const, nsmul_eq_mul]

theorem sum_labellings_ne_zero (G : SimpleGraph V) {s z : ℂ} (hs : s ^ 2 = -1) (hz : 0 < z.im) :
    ∑ lam : V ≃ Fin (Fintype.card V), orderDet G s z lam ≠ 0 := by
  intro h0
  set n := Fintype.card V with hnd
  set M : ℝ := n.factorial * (1 + ‖z‖) ^ n with hM
  have hM0 : 0 ≤ M := by positivity
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  set θ : ℝ := (z.im / ‖z‖) ^ n with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((n : ℝ) ^ 2 * M / θ)
  set N := N₀ + n + 1 with hNd
  have hN : 0 < N := by omega
  have hsym := sum_perm_sum G s z N
  have hupper := sum_perm_norm_le G N h0 (orderDet_norm_le G hs)
  rw [← hsym, norm_mul, Complex.norm_natCast, mul_left_comm] at hupper
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hu := le_of_mul_le_mul_left hupper hfac
  have hl := (orderDet_sum_lower G hs hz hN).trans hu
  have hc := card_noninjective_le (V := V) hN (by omega)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : (0 : ℝ) < (N : ℝ) ^ n := by positivity
  have h1 : (N : ℝ) ^ n * (N * θ) ≤ (N : ℝ) ^ n * (n ^ 2 * M) := by
    calc (N : ℝ) ^ n * (N * θ) = N * (θ * (N : ℝ) ^ n) := by ring
      _ ≤ N * ((univ.filter fun f : V → Fin N => ¬ Injective f).card * M) := by gcongr
      _ = (N * (univ.filter fun f : V → Fin N => ¬ Injective f).card) * M := by ring
      _ ≤ ((n : ℝ) ^ 2 * (N : ℝ) ^ n) * M := by gcongr
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_left h1 hpow
  rw [div_lt_iff₀ hθ0] at hN₀
  have h3 : (N₀ : ℝ) * θ ≤ N * θ := by
    gcongr
    omega
  linarith

lemma det_matchingMatrix (G : SimpleGraph V) (s : ℂ) {x : ℂ} (hx : x ≠ 0)
    (lam : V ≃ Fin (Fintype.card V)) :
    (matchingMatrix G lam x s).det = x ^ Fintype.card V * orderDet G s x⁻¹ lam := by
  rw [orderDet, ← det_smul, ← det_submatrix_equiv_self lam]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [matchingMatrix, orderKernel]
  · by_cases ha : G.Adj i j
    · rcases lt_or_gt_of_ne (fun h => hij (lam.injective h) : lam i ≠ lam j) with h | h
      · simp [matchingMatrix, orderKernel, hij, ha, h, hx]
      · simp [matchingMatrix, orderKernel, hij, ha, h, h.not_gt, hx]
    · simp [matchingMatrix, orderKernel, hij, ha]

omit [DecidableEq V] in
lemma matchingMatrix_neg (G : SimpleGraph V) (x s : ℂ) (lam : V ≃ Fin (Fintype.card V)) :
    matchingMatrix G lam (-x) (-s) = -matchingMatrix G lam x s := by
  ext i j
  simp only [matchingMatrix, of_apply, Matrix.neg_apply]
  split_ifs <;> simp

lemma sum_det_ne_zero_of_im_neg (G : SimpleGraph V) {s x : ℂ} (hs : s ^ 2 = -1) (hx : x.im < 0) :
    ∑ lam : V ≃ Fin (Fintype.card V), (matchingMatrix G lam x s).det ≠ 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  simp_rw [det_matchingMatrix G s hx0]
  rw [← mul_sum]
  refine mul_ne_zero (pow_ne_zero _ hx0) (sum_labellings_ne_zero G hs ?_)
  rw [Complex.inv_im]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr hx0)

lemma sum_det_ne_zero (G : SimpleGraph V) {s x : ℂ} (hs : s ^ 2 = -1) (hx : x.im ≠ 0) :
    ∑ lam : V ≃ Fin (Fintype.card V), (matchingMatrix G lam x s).det ≠ 0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact sum_det_ne_zero_of_im_neg G hs h
  · have h1 := sum_det_ne_zero_of_im_neg G (s := -s) (x := -x) (by simpa using hs) (by simpa using h)
    simp_rw [matchingMatrix_neg, det_neg] at h1
    rw [← mul_sum] at h1
    exact right_ne_zero_of_mul h1

end Orders

lemma eval_abar {V : Type*} [Fintype V] (G : SimpleGraph V) (s z : ℂ) :
    (abar G (Polynomial.X : Polynomial ℂ) (Polynomial.C s)).eval z = abar G z s := by
  classical
  rw [← Polynomial.coe_evalRingHom, abar, abar, map_rat_smul, map_sum]
  congr 1
  refine sum_congr (by congr) fun lam _ => ?_
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [matchingMatrix, RingHom.mapMatrix_apply, map_apply, of_apply]
  split_ifs <;> simp

/-- Conjecture `conj:Abar-real`: `Ā(G; x, -1)` has only real roots. -/
theorem abar_real_rooted {V : Type*} [Fintype V] (G : SimpleGraph V) {s : ℂ} (hs : s ^ 2 = -1)
    {z : ℂ} (hz : (abar G (Polynomial.X : Polynomial ℂ) (Polynomial.C s)).IsRoot z) :
    z.im = 0 := by
  classical
  by_contra him
  rw [Polynomial.IsRoot, eval_abar, abar] at hz
  rcases smul_eq_zero.mp hz with h | h
  · exact inv_ne_zero (by exact_mod_cast (Fintype.card V).factorial_ne_zero) h
  · refine sum_det_ne_zero G hs him ?_
    convert h

end TanhCycle

#print axioms TanhCycle.abar_real_rooted
