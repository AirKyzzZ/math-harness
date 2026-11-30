import Mathlib

section

section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

end SimpleGraph

end

end

section

section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

end SimpleGraph

end

end

namespace WrittenOnTheWallII.GraphConjecture372

open SimpleGraph



/-- index `k` has a neighbour (`k-1` or `k+1`) in `X` lying in `[lo, hi)` -/
def NbrIn (X : Finset ℕ) (lo hi k : ℕ) : Prop :=
  ∃ m ∈ X, lo ≤ m ∧ m < hi ∧ (m + 1 = k ∨ k + 1 = m)

/-- `Y` covers all consecutive pairs of `[lo, hi)` -/
def Cov (Y : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ k, lo ≤ k → k + 1 < hi → k ∈ Y ∨ k + 1 ∈ Y

lemma count_le (X E : Finset ℕ) (lo hi : ℕ)
    (h : ∀ k, lo ≤ k → k < hi → k ∉ E → NbrIn X lo hi k) :
    hi - lo ≤ 2 * (X.filter (fun m => lo ≤ m ∧ m < hi)).card + E.card := by
  set X' := X.filter (fun m => lo ≤ m ∧ m < hi) with hX'
  have hsub : Finset.Ico lo hi ⊆ E ∪ (X'.image (· + 1) ∪ X'.image (· - 1)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    by_cases hkE : k ∈ E
    · exact Finset.mem_union_left _ hkE
    · obtain ⟨m, hmX, hlo, hhi, hm⟩ := h k hk.1 hk.2 hkE
      have hm' : m ∈ X' := Finset.mem_filter.mpr ⟨hmX, hlo, hhi⟩
      rcases hm with hm | hm
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, hm', hm⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm', by omega⟩))
  have := Finset.card_le_card hsub
  have h1 := Finset.card_union_le E (X'.image (· + 1) ∪ X'.image (· - 1))
  have h2 := Finset.card_union_le (X'.image (· + 1)) (X'.image (· - 1))
  have h3 := Finset.card_image_le (s := X') (f := (· + 1))
  have h4 := Finset.card_image_le (s := X') (f := (· - 1))
  simp only [Nat.card_Ico] at this
  omega

lemma cov_floor (lo hi : ℕ) : ∃ Y : Finset ℕ, Cov Y lo hi ∧ 2 * Y.card ≤ hi - lo := by
  refine ⟨(Finset.range ((hi - lo) / 2)).image (fun t => lo + 2 * t + 1), ?_, ?_⟩
  · intro k hk1 hk2
    rcases Nat.even_or_odd (k - lo) with ⟨r, hr⟩ | ⟨r, hr⟩
    · right
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨r, by omega, by omega⟩
    · left
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨r, by omega, by omega⟩
  · have := Finset.card_image_le (s := Finset.range ((hi - lo) / 2))
      (f := fun t => lo + 2 * t + 1)
    simp only [Finset.card_range] at this
    omega

lemma cov_mem (lo hi s : ℕ) (h1 : lo ≤ s) (h2 : s < hi) :
    ∃ Y : Finset ℕ, Cov Y lo hi ∧ s ∈ Y ∧ 2 * Y.card ≤ hi - lo + 1 := by
  rcases Nat.even_or_odd (s - lo) with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨(Finset.range ((hi - lo + 1) / 2)).image (fun t => lo + 2 * t), ?_, ?_, ?_⟩
    · intro k hk1 hk2
      rcases Nat.even_or_odd (k - lo) with ⟨q, hq⟩ | ⟨q, hq⟩
      · left
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨q, by omega, by omega⟩
      · right
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨q + 1, by omega, by omega⟩
    · simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨r, by omega, by omega⟩
    · have := Finset.card_image_le (s := Finset.range ((hi - lo + 1) / 2))
        (f := fun t => lo + 2 * t)
      simp only [Finset.card_range] at this
      omega
  · refine ⟨(Finset.range ((hi - lo) / 2)).image (fun t => lo + 2 * t + 1), ?_, ?_, ?_⟩
    · intro k hk1 hk2
      rcases Nat.even_or_odd (k - lo) with ⟨q, hq⟩ | ⟨q, hq⟩
      · right
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨q, by omega, by omega⟩
      · left
        simp only [Finset.mem_image, Finset.mem_range]
        exact ⟨q, by omega, by omega⟩
    · simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨r, by omega, by omega⟩
    · have := Finset.card_image_le (s := Finset.range ((hi - lo) / 2))
        (f := fun t => lo + 2 * t + 1)
      simp only [Finset.card_range] at this
      omega

/-- the special case: `j ∈ X` but `j` has no neighbour in `X`. -/
lemma special (X : Finset ℕ) (b j : ℕ) (hjb : j < b) (hjX : j ∈ X)
    (hjn : ¬ NbrIn X 0 b j) (hk : ∀ k < b, k ≠ j → NbrIn X 0 b k) :
    ∃ Y : Finset ℕ, Cov Y 0 b ∧ j ∈ Y ∧ Y.card ≤ X.card := by
  have hl : ∀ m ∈ X, m < b → m + 1 ≠ j := fun m hm hmb he =>
    hjn ⟨m, hm, Nat.zero_le _, hmb, Or.inl he⟩
  have hr : ∀ m ∈ X, m < b → j + 1 ≠ m := fun m hm hmb he =>
    hjn ⟨m, hm, Nat.zero_le _, hmb, Or.inr he⟩
  -- left segment [0, j)
  have cL := count_le X {j - 1} 0 j (by
    intro k _ hkj hkE
    have hk1 : k ≠ j - 1 := by simpa using hkE
    obtain ⟨m, hm, -, hmb, hmk⟩ := hk k (by omega) (by omega)
    refine ⟨m, hm, Nat.zero_le _, ?_, hmk⟩
    rcases hmk with h | h
    · omega
    · have := hl m hm hmb
      omega)
  have cR := count_le X {j + 1} (j + 1) b (by
    intro k hjk hkb hkE
    have hk1 : k ≠ j + 1 := by simpa using hkE
    obtain ⟨m, hm, -, hmb, hmk⟩ := hk k (by omega) (by omega)
    refine ⟨m, hm, ?_, hmb, hmk⟩
    rcases hmk with h | h
    · have := hr m hm hmb
      omega
    · omega)
  obtain ⟨Y1, hY1, hY1c⟩ := cov_floor 0 j
  obtain ⟨Y2, hY2, hY2c⟩ := cov_floor (j + 1) b
  refine ⟨insert j (Y1 ∪ Y2), ?_, Finset.mem_insert_self _ _, ?_⟩
  · intro k _ hk2
    by_cases h1 : k + 1 < j
    · rcases hY1 k (Nat.zero_le _) h1 with h | h
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    · by_cases h2 : k ≤ j
      · by_cases h3 : k = j
        · left; rw [h3]; exact Finset.mem_insert_self _ _
        · right; rw [show k + 1 = j by omega]; exact Finset.mem_insert_self _ _
      · rcases hY2 k (by omega) hk2 with h | h
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
        · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  · have e1 := Finset.card_insert_le j (Y1 ∪ Y2)
    have e2 := Finset.card_union_le Y1 Y2
    set X1 := X.filter (fun m => 0 ≤ m ∧ m < j)
    set X2 := X.filter (fun m => j + 1 ≤ m ∧ m < b)
    have hsub : insert j (X1 ∪ X2) ⊆ X := by
      intro m hm
      rw [Finset.mem_insert, Finset.mem_union] at hm
      rcases hm with h | h | h
      · rw [h]; exact hjX
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hjn1 : j ∉ X1 ∪ X2 := by
      intro h
      rw [Finset.mem_union] at h
      rcases h with h | h
      · have := (Finset.mem_filter.mp h).2; omega
      · have := (Finset.mem_filter.mp h).2; omega
    have hdis : Disjoint X1 X2 := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hjn1, Finset.card_union_of_disjoint hdis] at this
    simp only [Finset.card_singleton] at cL cR
    omega

lemma comb (XA XB : Finset ℕ) (a b i j : ℕ) (hia : i < a) (hjb : j < b)
    (hA : ∀ k < a, k ≠ i → NbrIn XA 0 a k) (hAi : NbrIn XA 0 a i ∨ j ∈ XB)
    (hB : ∀ k < b, k ≠ j → NbrIn XB 0 b k) :
    ∃ YA YB : Finset ℕ, Cov YA 0 a ∧ Cov YB 0 b ∧ (i ∈ YA ∨ j ∈ YB) ∧
      YA.card + YB.card ≤ XA.card + XB.card := by
  have fA := Finset.card_filter_le XA (fun m => 0 ≤ m ∧ m < a)
  have fB := Finset.card_filter_le XB (fun m => 0 ≤ m ∧ m < b)
  -- counts with one exemption
  have cA1 := count_le XA {i} 0 a (fun k _ hk hkE => hA k hk (by simpa using hkE))
  have cB1 := count_le XB {j} 0 b (fun k _ hk hkE => hB k hk (by simpa using hkE))
  simp only [Finset.card_singleton] at cA1 cB1
  by_cases hjs : j ∈ XB ∧ ¬ NbrIn XB 0 b j
  · obtain ⟨YB, hYB, hjY, hYBc⟩ := special XB b j hjb hjs.1 hjs.2 hB
    obtain ⟨YA, hYA, hYAc⟩ := cov_floor 0 a
    exact ⟨YA, YB, hYA, hYB, Or.inr hjY, by omega⟩
  · by_cases hi : NbrIn XA 0 a i
    · have cA0 := count_le XA ∅ 0 a (fun k _ hk _ => by
        by_cases h : k = i
        · rw [h]; exact hi
        · exact hA k hk h)
      simp only [Finset.card_empty] at cA0
      obtain ⟨YA, hYA, hiY, hYAc⟩ := cov_mem 0 a i (Nat.zero_le _) hia
      obtain ⟨YB, hYB, hYBc⟩ := cov_floor 0 b
      exact ⟨YA, YB, hYA, hYB, Or.inl hiY, by omega⟩
    · have hjX : j ∈ XB := hAi.resolve_left hi
      have hj : NbrIn XB 0 b j := by
        by_contra h
        exact hjs ⟨hjX, h⟩
      have cB0 := count_le XB ∅ 0 b (fun k _ hk _ => by
        by_cases h : k = j
        · rw [h]; exact hj
        · exact hB k hk h)
      simp only [Finset.card_empty] at cB0
      obtain ⟨YB, hYB, hjY, hYBc⟩ := cov_mem 0 b j (Nat.zero_le _) hjb
      obtain ⟨YA, hYA, hYAc⟩ := cov_floor 0 a
      exact ⟨YA, YB, hYA, hYB, Or.inr hjY, by omega⟩


section GraphPart

variable {α : Type*} [Fintype α] [DecidableEq α] (T : SimpleGraph α)

lemma abstract_cover (g h : ℕ → α) (la lb i j : ℕ) (hi : i ≤ la) (hj : j ≤ lb)
    (hg : ∀ k ≤ la, ∀ m ≤ la, g k = g m → k = m)
    (hh : ∀ k ≤ lb, ∀ m ≤ lb, h k = h m → k = m)
    (hgh : ∀ k ≤ la, ∀ m ≤ lb, g k ≠ h m)
    (hedge : ∀ u v, T.Adj u v → (∃ k < la, s(u, v) = s(g k, g (k + 1))) ∨
      (∃ k < lb, s(u, v) = s(h k, h (k + 1))) ∨ s(u, v) = s(g i, h j))
    (D : Finset α) (hD : T.IsTotalDominating (D : Set α)) :
    ∃ C : Finset α, T.IsVertexCover (C : Set α) ∧ C.card ≤ D.card := by
  set XA := (Finset.range (la + 1)).filter (fun k => g k ∈ D) with hXA
  set XB := (Finset.range (lb + 1)).filter (fun k => h k ∈ D) with hXB
  have memXA : ∀ k, k ∈ XA ↔ k ≤ la ∧ g k ∈ D := by
    intro k; simp [XA, Nat.lt_succ_iff]
  have memXB : ∀ k, k ∈ XB ↔ k ≤ lb ∧ h k ∈ D := by
    intro k; simp [XB, Nat.lt_succ_iff]
  have domA : ∀ k ≤ la, NbrIn XA 0 (la + 1) k ∨ (k = i ∧ j ∈ XB) := by
    intro k hk
    obtain ⟨w, hwD, hadj⟩ := hD (g k)
    rcases hedge _ _ hadj with ⟨m, hm, he⟩ | ⟨m, hm, he⟩ | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hg k hk m (by omega) h1
        left
        exact ⟨m + 1, (memXA _).2 ⟨by omega, by rw [← h2]; exact hwD⟩, Nat.zero_le _,
          by omega, Or.inr (by omega)⟩
      · have := hg k hk (m + 1) (by omega) h1
        left
        exact ⟨m, (memXA _).2 ⟨by omega, by rw [← h2]; exact hwD⟩, Nat.zero_le _,
          by omega, Or.inl (by omega)⟩
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 (hgh k hk m (by omega))
      · exact absurd h1 (hgh k hk (m + 1) (by omega))
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, -⟩
      · right
        exact ⟨hg k hk i hi h1, (memXB _).2 ⟨hj, by rw [← h2]; exact hwD⟩⟩
      · exact absurd h1 (hgh k hk j hj)
  have domB : ∀ k ≤ lb, NbrIn XB 0 (lb + 1) k ∨ (k = j ∧ i ∈ XA) := by
    intro k hk
    obtain ⟨w, hwD, hadj⟩ := hD (h k)
    rcases hedge _ _ hadj with ⟨m, hm, he⟩ | ⟨m, hm, he⟩ | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1.symm (hgh m (by omega) k hk)
      · exact absurd h1.symm (hgh (m + 1) (by omega) k hk)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hh k hk m (by omega) h1
        left
        exact ⟨m + 1, (memXB _).2 ⟨by omega, by rw [← h2]; exact hwD⟩, Nat.zero_le _,
          by omega, Or.inr (by omega)⟩
      · have := hh k hk (m + 1) (by omega) h1
        left
        exact ⟨m, (memXB _).2 ⟨by omega, by rw [← h2]; exact hwD⟩, Nat.zero_le _,
          by omega, Or.inl (by omega)⟩
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact absurd h1.symm (hgh i hi k hk)
      · right
        exact ⟨hh k hk j hj h1, (memXA _).2 ⟨hi, by rw [← h2]; exact hwD⟩⟩
  obtain ⟨YA, YB, hYA, hYB, hij, hcard⟩ := comb XA XB (la + 1) (lb + 1) i j (by omega) (by omega)
    (fun k hk hki => (domA k (by omega)).resolve_right (fun h => hki h.1))
    (by
      rcases domA i hi with h | h
      · exact Or.inl h
      · exact Or.inr h.2)
    (fun k hk hkj => (domB k (by omega)).resolve_right (fun h => hkj h.1))
  refine ⟨YA.image g ∪ YB.image h, ?_, ?_⟩
  · intro u v hadj
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
    rcases hedge _ _ hadj with ⟨m, hm, he⟩ | ⟨m, hm, he⟩ | he
    · rw [Sym2.eq_iff] at he
      rcases hYA m (Nat.zero_le _) (by omega) with hy | hy
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; left; exact ⟨m, hy, rfl⟩
        · right; left; exact ⟨m, hy, rfl⟩
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; left; exact ⟨m + 1, hy, rfl⟩
        · left; left; exact ⟨m + 1, hy, rfl⟩
    · rw [Sym2.eq_iff] at he
      rcases hYB m (Nat.zero_le _) (by omega) with hy | hy
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; right; exact ⟨m, hy, rfl⟩
        · right; right; exact ⟨m, hy, rfl⟩
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; right; exact ⟨m + 1, hy, rfl⟩
        · left; right; exact ⟨m + 1, hy, rfl⟩
    · rw [Sym2.eq_iff] at he
      rcases hij with hy | hy
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; left; exact ⟨i, hy, rfl⟩
        · right; left; exact ⟨i, hy, rfl⟩
      · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; right; exact ⟨j, hy, rfl⟩
        · left; right; exact ⟨j, hy, rfl⟩
  · have c1 := Finset.card_union_le (YA.image g) (YB.image h)
    have c2 := Finset.card_image_le (s := YA) (f := g)
    have c3 := Finset.card_image_le (s := YB) (f := h)
    have hsub : XA.image g ∪ XB.image h ⊆ D := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_image] at hx
      rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · exact ((memXA k).1 hk).2
      · exact ((memXB k).1 hk).2
    have hdis : Disjoint (XA.image g) (XB.image h) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx1 hx2
      obtain ⟨k, hk, rfl⟩ := hx1
      obtain ⟨m, hm, hme⟩ := hx2
      exact hgh k ((memXA k).1 hk).1 m ((memXB m).1 hm).1 hme.symm
    have e1 : (XA.image g).card = XA.card := Finset.card_image_of_injOn
      (fun k hk m hm hkm => hg k ((memXA k).1 hk).1 m ((memXA m).1 hm).1 hkm)
    have e2 : (XB.image h).card = XB.card := Finset.card_image_of_injOn
      (fun k hk m hm hkm => hh k ((memXB k).1 hk).1 m ((memXB m).1 hm).1 hkm)
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, e1, e2] at this
    omega

lemma walk_side (S : Set α) (hS : ∀ u v, T.Adj u v → (u ∈ S ↔ v ∈ S)) {u v : α}
    (p : T.Walk u v) : u ∈ S ↔ v ∈ S := by
  induction p with
  | nil => exact Iff.rfl
  | cons hadj p ih => exact (hS _ _ hadj).trans ih

/-- edges of a path, as an image of indices -/
lemma path_edges_card {u v : α} (p : T.Walk u v) (hp : p.IsPath) :
    ((Finset.range p.length).image (fun k => s(p.getVert k, p.getVert (k + 1)))).card
      = p.length := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro k hk m hm hkm
  simp only [Finset.coe_range, Set.mem_Iio] at hk hm
  have inj := hp.getVert_injOn
  simp only at hkm
  rw [Sym2.eq_iff] at hkm
  rcases hkm with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact inj (by simp; omega) (by simp; omega) h1
  · have := inj (by simp; omega) (by simp; omega) h1
    have := inj (by simp; omega) (by simp; omega) h2
    omega

lemma path_edges_sub [DecidableRel T.Adj] {u v : α} (p : T.Walk u v) :
    (Finset.range p.length).image (fun k => s(p.getVert k, p.getVert (k + 1)))
      ⊆ T.edgeFinset := by
  intro e he
  simp only [Finset.mem_image, Finset.mem_range] at he
  obtain ⟨k, hk, rfl⟩ := he
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact p.adj_getVert_succ hk

lemma support_card {u v : α} (p : T.Walk u v) (hp : p.IsPath) :
    p.support.toFinset.card = p.length + 1 := by
  rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]

lemma cover_two (hT : T.IsTree) {uA vA uB vB : α} (pA : T.Walk uA vA) (pB : T.Walk uB vB)
    (hpA : pA.IsPath) (hpB : pB.IsPath)
    (hdisj : Disjoint pA.support.toFinset pB.support.toFinset)
    (hcov : ∀ v, v ∈ pA.support ∨ v ∈ pB.support)
    (D : Finset α) (hD : T.IsTotalDominating (D : Set α)) :
    ∃ C : Finset α, T.IsVertexCover (C : Set α) ∧ C.card ≤ D.card := by
  classical
  set g := pA.getVert with hgdef
  set h := pB.getVert with hhdef
  set la := pA.length
  set lb := pB.length
  have hg : ∀ k ≤ la, ∀ m ≤ la, g k = g m → k = m := fun k hk m hm hkm =>
    hpA.getVert_injOn (by simpa using hk) (by simpa using hm) hkm
  have hh : ∀ k ≤ lb, ∀ m ≤ lb, h k = h m → k = m := fun k hk m hm hkm =>
    hpB.getVert_injOn (by simpa using hk) (by simpa using hm) hkm
  have hdisj' : ∀ x, x ∈ pA.support → x ∉ pB.support := by
    intro x hxA hxB
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hxA) (List.mem_toFinset.mpr hxB)
  have hgh : ∀ k ≤ la, ∀ m ≤ lb, g k ≠ h m := by
    intro k _ m _ hkm
    exact hdisj' (g k) (pA.getVert_mem_support k) (hkm ▸ pB.getVert_mem_support m)
  set EA := (Finset.range la).image (fun k => s(g k, g (k + 1))) with hEA
  set EB := (Finset.range lb).image (fun k => s(h k, h (k + 1))) with hEB
  have cEA : EA.card = la := path_edges_card T pA hpA
  have cEB : EB.card = lb := path_edges_card T pB hpB
  have sEA : EA ⊆ T.edgeFinset := path_edges_sub T pA
  have sEB : EB ⊆ T.edgeFinset := path_edges_sub T pB
  have dE : Disjoint EA EB := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [EA, EB, Finset.mem_image, Finset.mem_range] at he1 he2
    obtain ⟨k, hk, rfl⟩ := he1
    obtain ⟨m, hm, hme⟩ := he2
    rw [Sym2.eq_iff] at hme
    rcases hme with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hgh k (by omega) m (by omega) h1.symm
    · exact hgh (k + 1) (by omega) m (by omega) h1.symm
  have hn : Fintype.card α = (la + 1) + (lb + 1) := by
    rw [← support_card T pA hpA, ← support_card T pB hpB, ← Finset.card_union_of_disjoint hdisj,
      ← Finset.card_univ]
    congr 1
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, List.mem_toFinset, true_iff]
    exact hcov x
  have hTE := hT.card_edgeFinset
  have hsubE : EA ∪ EB ⊆ T.edgeFinset := Finset.union_subset sEA sEB
  have hc := Finset.card_sdiff_add_card_eq_card hsubE
  rw [Finset.card_union_of_disjoint dE, cEA, cEB] at hc
  obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp (show (T.edgeFinset \ (EA ∪ EB)).card = 1 by omega)
  have he0mem : e0 ∈ T.edgeFinset := by
    have : e0 ∈ T.edgeFinset \ (EA ∪ EB) := by rw [he0]; exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.mp this).1
  have hclass : ∀ e ∈ T.edgeFinset, e ∈ EA ∨ e ∈ EB ∨ e = e0 := by
    intro e he
    by_cases h1 : e ∈ EA ∪ EB
    · rcases Finset.mem_union.mp h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · right; right
      have : e ∈ T.edgeFinset \ (EA ∪ EB) := Finset.mem_sdiff.mpr ⟨he, h1⟩
      rw [he0] at this
      exact Finset.mem_singleton.mp this
  -- vertices on A / B
  have memA : ∀ x, x ∈ pA.support → ∃ k ≤ la, g k = x := by
    intro x hx
    obtain ⟨n, hn, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact ⟨n, hle, hn⟩
  have memB : ∀ x, x ∈ pB.support → ∃ k ≤ lb, h k = x := by
    intro x hx
    obtain ⟨n, hn, hle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    exact ⟨n, hle, hn⟩
  have EAin : ∀ e ∈ EA, ∀ x ∈ e, x ∈ pA.support := by
    intro e he x hx
    simp only [EA, Finset.mem_image, Finset.mem_range] at he
    obtain ⟨k, -, rfl⟩ := he
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact pA.getVert_mem_support _
    · exact pA.getVert_mem_support _
  have EBin : ∀ e ∈ EB, ∀ x ∈ e, x ∈ pB.support := by
    intro e he x hx
    simp only [EB, Finset.mem_image, Finset.mem_range] at he
    obtain ⟨k, -, rfl⟩ := he
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact pB.getVert_mem_support _
    · exact pB.getVert_mem_support _
  -- the extra edge crosses
  have hcross : ∃ i ≤ la, ∃ j ≤ lb, e0 = s(g i, h j) := by
    induction e0 using Sym2.ind with
    | h x y =>
      have hxy : T.Adj x y := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he0mem; exact he0mem
      by_cases hx : x ∈ pA.support <;> by_cases hy : y ∈ pA.support
      · exfalso
        have hS : ∀ u v, T.Adj u v → (u ∈ {z | z ∈ pA.support} ↔ v ∈ {z | z ∈ pA.support}) := by
          intro u v huv
          have huvE : s(u, v) ∈ T.edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact huv
          simp only [Set.mem_ofPred_eq]
          rcases hclass _ huvE with h1 | h1 | h1
          · exact ⟨fun _ => EAin _ h1 v (Sym2.mem_mk_right u v),
              fun _ => EAin _ h1 u (Sym2.mem_mk_left u v)⟩
          · exact ⟨fun hu => absurd (EBin _ h1 u (Sym2.mem_mk_left u v)) (hdisj' u hu),
              fun hv => absurd (EBin _ h1 v (Sym2.mem_mk_right u v)) (hdisj' v hv)⟩
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨fun _ => hy, fun _ => hx⟩
            · exact ⟨fun _ => hx, fun _ => hy⟩
        obtain ⟨p⟩ := hT.connected.preconnected uA uB
        have := (walk_side T _ hS p).mp pA.start_mem_support
        exact hdisj' uB this pB.start_mem_support
      · obtain ⟨i, hi, rfl⟩ := memA x hx
        obtain ⟨j, hj, rfl⟩ := memB y ((hcov y).resolve_left hy)
        exact ⟨i, hi, j, hj, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := memA y hy
        obtain ⟨j, hj, rfl⟩ := memB x ((hcov x).resolve_left hx)
        exact ⟨i, hi, j, hj, Sym2.eq_swap⟩
      · exfalso
        have hx' := (hcov x).resolve_left hx
        have hy' := (hcov y).resolve_left hy
        have hS : ∀ u v, T.Adj u v → (u ∈ {z | z ∈ pA.support} ↔ v ∈ {z | z ∈ pA.support}) := by
          intro u v huv
          have huvE : s(u, v) ∈ T.edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact huv
          simp only [Set.mem_ofPred_eq]
          rcases hclass _ huvE with h1 | h1 | h1
          · exact ⟨fun _ => EAin _ h1 v (Sym2.mem_mk_right u v),
              fun _ => EAin _ h1 u (Sym2.mem_mk_left u v)⟩
          · exact ⟨fun hu => absurd (EBin _ h1 u (Sym2.mem_mk_left u v)) (hdisj' u hu),
              fun hv => absurd (EBin _ h1 v (Sym2.mem_mk_right u v)) (hdisj' v hv)⟩
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨fun hu => absurd hx' (hdisj' _ hu), fun hv => absurd hy' (hdisj' _ hv)⟩
            · exact ⟨fun hu => absurd hy' (hdisj' _ hu), fun hv => absurd hx' (hdisj' _ hv)⟩
        obtain ⟨p⟩ := hT.connected.preconnected uA uB
        have := (walk_side T _ hS p).mp pA.start_mem_support
        exact hdisj' uB this pB.start_mem_support
  obtain ⟨i, hi, j, hj, he0eq⟩ := hcross
  refine abstract_cover T g h la lb i j hi hj hg hh hgh ?_ D hD
  intro u v huv
  have huvE : s(u, v) ∈ T.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact huv
  rcases hclass _ huvE with h1 | h1 | h1
  · left
    simp only [EA, Finset.mem_image, Finset.mem_range] at h1
    obtain ⟨k, hk, hke⟩ := h1
    exact ⟨k, hk, hke.symm⟩
  · right; left
    simp only [EB, Finset.mem_image, Finset.mem_range] at h1
    obtain ⟨k, hk, hke⟩ := h1
    exact ⟨k, hk, hke.symm⟩
  · right; right
    rw [h1, he0eq]

lemma cover_one (hT : T.IsTree) (hn : 2 ≤ Fintype.card α) {u v : α} (p : T.Walk u v)
    (hp : p.IsPath) (hcov : ∀ x, x ∈ p.support)
    (D : Finset α) (hD : T.IsTotalDominating (D : Set α)) :
    ∃ C : Finset α, T.IsVertexCover (C : Set α) ∧ C.card ≤ D.card := by
  classical
  set L := p.length with hL
  have hcard : Fintype.card α = L + 1 := by
    rw [← support_card T p hp, ← Finset.card_univ]
    congr 1
    ext x
    simp only [Finset.mem_univ, List.mem_toFinset, true_iff]
    exact hcov x
  have hL1 : 1 ≤ L := by omega
  set E := (Finset.range L).image (fun k => s(p.getVert k, p.getVert (k + 1))) with hE
  have cE : E.card = L := path_edges_card T p hp
  have sE : E ⊆ T.edgeFinset := path_edges_sub T p
  have hTE := hT.card_edgeFinset
  have hEq : E = T.edgeFinset := Finset.eq_of_subset_of_card_le sE (by omega)
  have inj := hp.getVert_injOn
  refine abstract_cover T p.getVert (fun k => p.getVert (L + k)) (L - 1) 0 (L - 1) 0
    le_rfl le_rfl ?_ ?_ ?_ ?_ D hD
  · intro k hk m hm hkm
    exact inj (by simp; omega) (by simp; omega) hkm
  · intro k hk m hm _
    omega
  · intro k hk m hm hkm
    have := inj (by simp; omega) (by simp; omega) hkm
    omega
  · intro x y hxy
    have hxyE : s(x, y) ∈ T.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hxy
    rw [← hEq] at hxyE
    simp only [E, Finset.mem_image, Finset.mem_range] at hxyE
    obtain ⟨k, hk, hke⟩ := hxyE
    by_cases hkl : k < L - 1
    · left
      exact ⟨k, hkl, hke.symm⟩
    · right; right
      have hk' : k = L - 1 := by omega
      rw [← hke, hk', show L - 1 + 1 = L + 0 by omega]

end GraphPart

open SimpleGraph in
lemma pathCover_exists {α : Type*} [Fintype α] [DecidableEq α] (T : SimpleGraph α) :
    ∃ P : Finset (Finset α), P.card = T.pathCoverNumber ∧ IsPathCover T P := by
  have hne : { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover T P }.Nonempty := by
    refine ⟨_, Finset.univ.image (fun v => ({v} : Finset α)), rfl, ?_, ?_, ?_⟩
    · intro s1 hs1 s2 hs2 hne
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hs1 hs2
      obtain ⟨a, rfl⟩ := hs1
      obtain ⟨b, rfl⟩ := hs2
      rw [Finset.disjoint_singleton]
      intro hab
      exact hne (by rw [hab])
    · intro v _
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id]
      exact ⟨{v}, ⟨v, rfl⟩, Finset.mem_singleton_self v⟩
    · intro s hs
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hs
      obtain ⟨a, rfl⟩ := hs
      exact ⟨a, a, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  exact Nat.sInf_mem hne


variable {α : Type*} [Fintype α] [DecidableEq α] (T : SimpleGraph α)

theorem conjecture372.variants.two_paths (hT : T.IsTree)
    (hn : 2 ≤ Fintype.card α) (hp : T.pathCoverNumber ≤ 2) :
    T.vertexCoverNum.toNat ≤ T.totalDominationNumber := by
  classical
  have hne : {n | ∃ D : Finset α, T.IsTotalNDominatingSet n D}.Nonempty := by
    refine ⟨Finset.univ.card, Finset.univ, ⟨?_, rfl⟩⟩
    intro v
    obtain ⟨w, hw⟩ : ∃ w, w ≠ v := by
      by_contra h
      push Not at h
      have : Fintype.card α ≤ 1 :=
        Fintype.card_le_one_iff.mpr (fun a b => (h a).trans (h b).symm)
      omega
    obtain ⟨q⟩ := hT.connected.preconnected v w
    have hlen : 0 < q.length := by
      rcases Nat.eq_zero_or_pos q.length with h0 | h0
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h0) (Ne.symm hw)
      · exact h0
    refine ⟨q.getVert 1, by simp, ?_⟩
    have := q.adj_getVert_succ hlen
    simpa using this
  obtain ⟨D, hD⟩ := Nat.sInf_mem hne
  have hDc : D.card = T.totalDominationNumber := hD.card_eq
  obtain ⟨P, hPc, hPcov⟩ := pathCover_exists T
  have key : ∃ C : Finset α, T.IsVertexCover (C : Set α) ∧ C.card ≤ D.card := by
    obtain ⟨hP1, hP2, hP3⟩ := hPcov
    have hP : P.card ≤ 2 := hPc ▸ hp
    rcases (by omega : P.card = 0 ∨ P.card = 1 ∨ P.card = 2) with h0 | h1 | h2
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      have : 0 < Fintype.card α := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp this
      have := hP2 (Finset.mem_univ v)
      simp at this
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
      obtain ⟨u, v, p, hpp, hs⟩ := hP3 s (Finset.mem_singleton_self s)
      refine cover_one T hT hn p hpp (fun x => ?_) D hD.isTotalDominating
      have := hP2 (Finset.mem_univ x)
      simpa [hs] using this
    · obtain ⟨s1, s2, hne12, rfl⟩ := Finset.card_eq_two.mp h2
      obtain ⟨u1, v1, p1, hp1, hs1⟩ := hP3 s1 (by simp)
      obtain ⟨u2, v2, p2, hp2, hs2⟩ := hP3 s2 (by simp)
      have hdisj := hP1 s1 (by simp) s2 (by simp) hne12
      rw [hs1, hs2] at hdisj
      refine cover_two T hT p1 p2 hp1 hp2 hdisj (fun x => ?_) D hD.isTotalDominating
      have := hP2 (Finset.mem_univ x)
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id] at this
      obtain ⟨s, hs, hxs⟩ := this
      rcases hs with rfl | rfl
      · left; rw [hs1] at hxs; exact List.mem_toFinset.mp hxs
      · right; rw [hs2] at hxs; exact List.mem_toFinset.mp hxs
  obtain ⟨C, hC, hCc⟩ := key
  have h1 : T.vertexCoverNum ≤ (C.card : ℕ∞) := by
    have := hC.vertexCoverNum_le
    rwa [Set.encard_coe_eq_coe_finsetCard] at this
  have := ENat.toNat_le_of_le_natCast h1
  omega

end WrittenOnTheWallII.GraphConjecture372
