import Mathlib

namespace RudinsConjecture

noncomputable abbrev Q (N q a : ℕ) : ℕ := {n : ℕ | n < N ∧ IsSquare (q * n + a)}.ncard

def IsNontrivial (q a : ℕ) : Prop :=
  1 ≤ q ∧ 1 ≤ a ∧ Nat.Coprime q a ∧ (q, a) ≠ (1, 1)

noncomputable def Qmax (N : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ q a : ℕ, IsNontrivial q a ∧ Q N q a = m}

theorem Q_six_120_49 : Q 6 120 49 = 4 := by
  show ({n : ℕ | n < 6 ∧ IsSquare (120 * n + 49)}).ncard = 4
  have hset : {n : ℕ | n < 6 ∧ IsSquare (120 * n + 49)} = ({0, 1, 2, 4} : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, hsq⟩
      interval_cases n
      · omega
      · omega
      · omega
      · exfalso; obtain ⟨r, hr⟩ := hsq
        have hb : r < 21 := by nlinarith
        interval_cases r <;> omega
      · omega
      · exfalso; obtain ⟨r, hr⟩ := hsq
        have hb : r < 26 := by nlinarith
        interval_cases r <;> omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by norm_num, 7, by norm_num⟩
      · exact ⟨by norm_num, 13, by norm_num⟩
      · exact ⟨by norm_num, 17, by norm_num⟩
      · exact ⟨by norm_num, 23, by norm_num⟩
  rw [hset]
  have hcoe : ({0, 1, 2, 4} : Set ℕ) = ↑({0, 1, 2, 4} : Finset ℕ) := by simp
  rw [hcoe, Set.ncard_coe_finset]
  decide

theorem Q_six_24_1 : Q 6 24 1 = 4 := by
  show ({n : ℕ | n < 6 ∧ IsSquare (24 * n + 1)}).ncard = 4
  have hset : {n : ℕ | n < 6 ∧ IsSquare (24 * n + 1)} = ({0, 1, 2, 5} : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, hsq⟩
      interval_cases n
      · omega
      · omega
      · omega
      · exfalso; obtain ⟨r, hr⟩ := hsq
        have hb : r < 9 := by nlinarith
        interval_cases r <;> omega
      · exfalso; obtain ⟨r, hr⟩ := hsq
        have hb : r < 10 := by nlinarith
        interval_cases r <;> omega
      · omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by norm_num, 1, by norm_num⟩
      · exact ⟨by norm_num, 5, by norm_num⟩
      · exact ⟨by norm_num, 7, by norm_num⟩
      · exact ⟨by norm_num, 11, by norm_num⟩
  rw [hset]
  have hcoe : ({0, 1, 2, 5} : Set ℕ) = ↑({0, 1, 2, 5} : Finset ℕ) := by simp
  rw [hcoe, Set.ncard_coe_finset]
  decide

theorem strong_and_unique_contradict
    (strong : ∀ N, 6 ≤ N → Q N 24 1 = Qmax N)
    (unique : ∀ N, 6 ≤ N → ∀ q a, IsNontrivial q a → Q N q a = Qmax N → q = 24) : False := by
  have h := unique 6 le_rfl 120 49 ⟨by norm_num, by norm_num, by norm_num, by decide⟩
    (by rw [Q_six_120_49, ← strong 6 le_rfl, Q_six_24_1])
  omega

end RudinsConjecture

#print axioms RudinsConjecture.strong_and_unique_contradict
