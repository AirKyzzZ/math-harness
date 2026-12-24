import Mathlib.Data.PNat.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.Shortlex
import Mathlib.Data.List.Dedup
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace DoubleOccurrenceWords

-- arXiv 2612.00880, Section 2: words over the positive integers.
abbrev Word := List ℕ+

def IsDOW (w : Word) : Prop := ∀ s ∈ w, w.count s = 2

def size (w : Word) : ℕ := w.toFinset.card

def Reduces (w w' : Word) : Prop :=
  ∃ u α v z : Word, α ≠ [] ∧ w' = u ++ v ++ z ∧
    (w = u ++ α ++ v ++ α ++ z ∨ w = u ++ α ++ v ++ α.reverse ++ z)

inductive HasReductionSequence : ℕ → Word → Prop
  | nil : HasReductionSequence 0 []
  | cons {t : ℕ} {w w' : Word} :
      Reduces w w' → HasReductionSequence t w' → HasReductionSequence (t + 1) w

-- arXiv 2612.00880, Section 2: PI(w), the least length of a reduction sequence of w.
noncomputable def patternRecurrenceIndex (w : Word) : ℕ :=
  sInf {t | HasReductionSequence t w}

-- arXiv 2612.00880, Section 4.1: w is the lexicographically least word of its relabelling class.
def IsLeximin (w : Word) : Prop := ∀ σ : Equiv.Perm ℕ+, w ≤ w.map σ

-- arXiv 2612.00880, Conjecture conj:two.
theorem card_index_two (n : ℕ) (hn : 3 ≤ n) :
    ({w : Word | IsDOW w ∧ size w = n ∧ IsLeximin w ∧ patternRecurrenceIndex w = 2}.ncard : ℚ) =
      7 / 3 * n ^ 3 - 6 * n ^ 2 - 7 / 3 * n + 10 := by
  sorry

end DoubleOccurrenceWords
