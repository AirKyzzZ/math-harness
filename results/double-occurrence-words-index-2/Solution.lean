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

abbrev Letter := ℕ × Bool

abbrev Skel := List Letter × List ℕ

def templates : List (List Letter) :=
  [false, true].flatMap fun u => [false, true].flatMap fun t =>
    let c : List Letter := if u then [(2, true), (1, true), (0, true)]
      else [(0, false), (1, false), (2, false)]
    let c1 := c.take 1
    let c2 := (c.drop 1).take 1
    let c3 := c.drop 2
    [[(0, false), (3, false), (1, false), (3, t), (2, false)] ++ c,
     [(0, false), (3, false), (1, false), (2, false)] ++
       (if u then c1 ++ [(3, t)] ++ c2 ++ c3 else c1 ++ c2 ++ [(3, t)] ++ c3),
     [(0, false), (1, false), (3, false), (2, false)] ++
       (if u then c1 ++ c2 ++ [(3, t)] ++ c3 else c1 ++ [(3, t)] ++ c2 ++ c3),
     [(0, false), (1, false), (2, false)] ++ c1 ++ [(3, false)] ++ c2 ++ [(3, t)] ++ c3]

def markLists : List (List ℕ) :=
  ([0, 1, 2].flatMap fun a => [0, 1, 2].flatMap fun b => [0, 1, 2].flatMap fun c =>
    [1, 2].map fun d => [a, b, c, d]).filter fun m => m.take 3 ≠ [0, 0, 0]

def states : List Skel := templates.flatMap fun K => markLists.map fun m => (K, m)

def mrg (i j : ℕ) (m : List ℕ) : Bool → List Letter → Option (List Letter)
  | _, [] => some []
  | seen, (a, r) :: t =>
    bif !(Nat.beq a i) && !(Nat.beq a j) then
      (mrg i j m seen t).map ((a, r) :: ·)
    else match t with
      | [] => none
      | (b, r') :: t' =>
        bif Nat.beq a i && (Nat.beq b j && (!r && !r')) then
      (mrg i j m true t').map ((i, false) :: ·)
        else bif seen && (Nat.beq a j && (Nat.beq b i && ((r || Nat.beq (m.getD j 0) 1) &&
            (r' || Nat.beq (m.getD i 0) 1)))) then
      (mrg i j m true t').map ((i, true) :: ·)
        else none

def pairs : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]

def tryMerge (S : Skel) (p : ℕ × ℕ) : Option Skel :=
  bif Nat.beq (S.2.getD p.1 0) 0 || Nat.beq (S.2.getD p.2 0) 0 then none
  else match mrg p.1 p.2 S.2 false S.1 with
    | none => none
    | some K => some (K, (S.2.set p.1 2).set p.2 0)

def step (S : Skel) : Skel := (pairs.findSome? (tryMerge S)).getD S

def clean (S : Skel) : Skel :=
  ((S.1.filter fun x => !Nat.beq (S.2.getD x.1 0) 0).map fun x => (x.1, x.2 && Nat.beq (S.2.getD x.1 0) 2), S.2)

def firsts : List ℕ → List ℕ
  | [] => []
  | a :: l => a :: (firsts l).filter fun b => !Nat.beq b a

def renumber (S : Skel) : Skel :=
  let o := firsts (S.1.map Prod.fst)
  (S.1.map fun x => (o.idxOf x.1, x.2), o.map fun i => S.2.getD i 0)

def norm (S : Skel) : Skel := renumber (step (step (step (clean S))))

def adjp (K : List Letter) : List (Letter × Letter) := K.zip K.tail

def mergeable (m : List ℕ) (x y : Letter) (p : Letter × Letter) : Bool :=
  (Nat.beq p.1.1 x.1 && (Nat.beq p.2.1 y.1 &&
    ((x.2 == p.1.2 || Nat.beq (m.getD x.1 0) 1) && (y.2 == p.2.2 || Nat.beq (m.getD y.1 0) 1)))) ||
  (Nat.beq p.1.1 y.1 && (Nat.beq p.2.1 x.1 &&
    ((y.2 != p.1.2 || Nat.beq (m.getD y.1 0) 1) && (x.2 != p.2.2 || Nat.beq (m.getD x.1 0) 1))))

def reducedFrom (m : List ℕ) : List Letter → List Letter → Bool
  | _, [] => true
  | _, [_] => true
  | P, x :: y :: Q =>
    (adjp P ++ adjp Q).all (fun p => !mergeable m x y p) && reducedFrom m (P ++ [x]) (y :: Q)

structure WF (S : Skel) : Prop where
  lt : ∀ x ∈ S.1, x.1 < S.2.length
  cnt : ∀ i < S.2.length, (S.1.map Prod.fst).count i = 2
  mark : ∀ a ∈ S.2, a = 1 ∨ a = 2
  short : ∀ x ∈ S.1, S.2.getD x.1 0 = 1 → x.2 = false
  red : reducedFrom S.2 [] S.1 = true

instance (S) : Decidable (WF S) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

def oneBlock : List (List Letter) := [[], [(0, false), (0, false)], [(0, false), (0, true)]]

def TwoStep (S : Skel) : Prop :=
  ∃ i ∈ List.range S.2.length,
    (S.1.filter fun x => x.1 = i) ∈ [[(i, false), (i, false)], [(i, false), (i, true)]] ∧
    (norm (S.1.filter fun x => x.1 ≠ i, S.2.set i 0)).1 ∈ oneBlock

instance (S) : Decidable (TwoStep S) := by unfold TwoStep; infer_instance

def sig (S : Skel) : List (ℕ × ℕ × ℕ) :=
  S.1.map fun x => ((S.1.map fun y => decide (x.1 = y.1)).idxOf true,
    (S.1.map fun y => decide (x = y)).idxOf true, S.2.getD x.1 0)

def skels1 : List Skel :=
  [([(0, false), (0, false)], [1]),
   ([(0, false), (0, false)], [2]),
   ([(0, false), (0, true)], [2])]

def skels2 : List Skel :=
  [([(0, false), (0, false), (1, false), (1, false)], [1, 1]),
   ([(0, false), (0, false), (1, false), (1, false)], [1, 2]),
   ([(0, false), (0, false), (1, false), (1, false)], [2, 1]),
   ([(0, false), (0, false), (1, false), (1, true)], [1, 2]),
   ([(0, false), (0, true), (1, false), (1, false)], [2, 1]),
   ([(0, false), (1, false), (0, false), (1, true)], [1, 2]),
   ([(0, false), (1, false), (0, true), (1, false)], [2, 1]),
   ([(0, false), (1, false), (1, false), (0, false)], [1, 2]),
   ([(0, false), (1, false), (1, false), (0, false)], [2, 1]),
   ([(0, false), (0, false), (1, false), (1, false)], [2, 2]),
   ([(0, false), (0, false), (1, false), (1, true)], [2, 2]),
   ([(0, false), (0, true), (1, false), (1, false)], [2, 2]),
   ([(0, false), (0, true), (1, false), (1, true)], [2, 2]),
   ([(0, false), (1, false), (0, false), (1, true)], [2, 2]),
   ([(0, false), (1, false), (0, true), (1, false)], [2, 2]),
   ([(0, false), (1, false), (0, true), (1, true)], [2, 2]),
   ([(0, false), (1, false), (1, false), (0, false)], [2, 2]),
   ([(0, false), (1, false), (1, false), (0, true)], [2, 2]),
   ([(0, false), (1, false), (1, true), (0, false)], [2, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, false)], [1, 1, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (2, false), (1, false)], [1, 1, 1]),
   ([(0, false), (1, false), (1, false), (2, false), (0, false), (2, false)], [1, 1, 1]),
   ([(0, false), (1, false), (1, false), (2, false), (2, false), (0, false)], [1, 1, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, false)], [1, 1, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, false)], [1, 2, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, false)], [2, 1, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, true)], [1, 1, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (2, false), (1, false)], [1, 1, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (2, false), (1, false)], [1, 2, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (2, false), (1, false)], [2, 1, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (2, false), (1, true)], [1, 2, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (2, true), (1, false)], [1, 1, 2]),
   ([(0, false), (1, false), (0, true), (2, false), (1, false), (2, false)], [2, 1, 1]),
   ([(0, false), (1, false), (0, true), (2, false), (2, false), (1, false)], [2, 1, 1]),
   ([(0, false), (1, false), (1, false), (2, false), (0, false), (2, false)], [1, 1, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (0, false), (2, false)], [1, 2, 1]),
   ([(0, false), (1, false), (1, false), (2, false), (0, false), (2, false)], [2, 1, 1]),
   ([(0, false), (1, false), (1, false), (2, false), (0, false), (2, true)], [1, 1, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (0, true), (2, false)], [2, 1, 1]),
   ([(0, false), (1, false), (1, false), (2, false), (2, false), (0, false)], [1, 1, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (2, false), (0, false)], [1, 2, 1]),
   ([(0, false), (1, false), (1, false), (2, false), (2, false), (0, true)], [2, 1, 1]),
   ([(0, false), (1, false), (1, false), (2, false), (2, true), (0, false)], [1, 1, 2]),
   ([(0, false), (1, false), (1, true), (2, false), (0, false), (2, false)], [1, 2, 1]),
   ([(0, false), (1, false), (1, true), (2, false), (2, false), (0, false)], [1, 2, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (1, true), (2, false)], [1, 2, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (2, false), (1, false)], [1, 1, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (2, false), (1, false)], [1, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (0, false), (2, false)], [1, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (0, false), (2, false)], [2, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (2, true), (0, false)], [1, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (2, false), (0, false)], [1, 2, 1]),
   ([(0, false), (1, false), (2, false), (2, false), (0, false), (1, true)], [1, 2, 1]),
   ([(0, false), (1, false), (2, false), (2, false), (0, true), (1, false)], [2, 1, 1]),
   ([(0, false), (1, false), (2, false), (2, false), (1, false), (0, false)], [1, 2, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, false)], [1, 2, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, false)], [2, 1, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, false)], [2, 2, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, true)], [1, 2, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, true)], [2, 1, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (2, false), (1, false)], [1, 2, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (2, false), (1, false)], [2, 1, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (2, false), (1, false)], [2, 2, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (2, false), (1, true)], [2, 2, 1]),
   ([(0, false), (1, false), (0, false), (2, false), (2, true), (1, false)], [1, 2, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (2, true), (1, false)], [2, 1, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (2, true), (1, true)], [1, 2, 2]),
   ([(0, false), (1, false), (0, true), (2, false), (1, false), (2, false)], [2, 1, 2]),
   ([(0, false), (1, false), (0, true), (2, false), (1, false), (2, false)], [2, 2, 1]),
   ([(0, false), (1, false), (0, true), (2, false), (2, false), (1, true)], [2, 2, 1]),
   ([(0, false), (1, false), (0, true), (2, false), (2, true), (1, false)], [2, 1, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (0, false), (2, false)], [1, 2, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (0, false), (2, false)], [2, 1, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (0, false), (2, false)], [2, 2, 1]),
   ([(0, false), (1, false), (1, false), (2, false), (0, true), (2, false)], [2, 1, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (0, true), (2, true)], [2, 1, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (2, false), (0, true)], [2, 1, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (2, false), (0, true)], [2, 2, 1]),
   ([(0, false), (1, false), (1, false), (2, false), (2, true), (0, false)], [1, 2, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (2, true), (0, true)], [2, 1, 2]),
   ([(0, false), (1, false), (1, true), (2, false), (0, false), (2, false)], [1, 2, 2]),
   ([(0, false), (1, false), (1, true), (2, false), (0, false), (2, false)], [2, 2, 1]),
   ([(0, false), (1, false), (1, true), (2, false), (0, false), (2, true)], [1, 2, 2]),
   ([(0, false), (1, false), (1, true), (2, false), (0, true), (2, false)], [2, 2, 1]),
   ([(0, false), (1, false), (1, true), (2, false), (2, false), (0, false)], [1, 2, 2]),
   ([(0, false), (1, false), (1, true), (2, false), (2, false), (0, true)], [2, 2, 1]),
   ([(0, false), (1, false), (1, true), (2, false), (2, true), (0, false)], [1, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (1, true), (2, false)], [1, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (1, true), (2, false)], [2, 2, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (2, false), (1, false)], [1, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (2, false), (1, false)], [2, 1, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (2, false), (1, false)], [2, 2, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (2, false), (1, true)], [1, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (2, true), (1, false)], [1, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (0, false), (2, false)], [1, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (0, false), (2, false)], [2, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (0, false), (2, false)], [2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (0, true), (2, false)], [2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (2, true), (0, false)], [1, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (2, true), (0, true)], [2, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (0, false), (2, false)], [2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, true), (2, false), (0, false)], [1, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (2, false), (0, true)], [2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, true), (2, true), (0, false)], [1, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, false), (0, false), (1, true)], [2, 2, 1]),
   ([(0, false), (1, false), (2, false), (2, false), (0, true), (1, false)], [2, 2, 1]),
   ([(0, false), (1, false), (2, false), (2, false), (0, true), (1, true)], [2, 2, 1]),
   ([(0, false), (1, false), (2, false), (2, false), (1, false), (0, true)], [2, 2, 1]),
   ([(0, false), (1, false), (2, false), (2, true), (0, false), (1, true)], [1, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (0, true), (1, false)], [2, 1, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (1, false), (0, false)], [1, 2, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, false)], [2, 2, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (1, false), (2, true)], [2, 2, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (2, false), (1, false)], [2, 2, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (2, true), (1, false)], [2, 2, 2]),
   ([(0, false), (1, false), (0, false), (2, false), (2, true), (1, true)], [2, 2, 2]),
   ([(0, false), (1, false), (0, true), (2, false), (1, false), (2, false)], [2, 2, 2]),
   ([(0, false), (1, false), (0, true), (2, false), (2, true), (1, true)], [2, 2, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (0, false), (2, false)], [2, 2, 2]),
   ([(0, false), (1, false), (1, false), (2, false), (2, true), (0, true)], [2, 2, 2]),
   ([(0, false), (1, false), (1, true), (2, false), (0, false), (2, false)], [2, 2, 2]),
   ([(0, false), (1, false), (1, true), (2, false), (0, true), (2, false)], [2, 2, 2]),
   ([(0, false), (1, false), (1, true), (2, false), (0, true), (2, true)], [2, 2, 2]),
   ([(0, false), (1, false), (1, true), (2, false), (2, false), (0, true)], [2, 2, 2]),
   ([(0, false), (1, false), (1, true), (2, false), (2, true), (0, true)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (1, true), (2, false)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (2, false), (1, false)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (2, false), (1, true)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (2, true), (1, false)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (0, false), (2, false)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (0, true), (2, false)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (2, true), (0, true)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (0, false), (2, false)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (2, false), (0, true)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (2, true), (0, true)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (0, false), (1, true)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (0, true), (1, false)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (0, true), (1, true)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (1, false), (0, true)], [2, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [1, 1, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [1, 1, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, false), (2, false), (0, false)], [1, 1, 1, 1]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, false), (3, false), (0, false)], [1, 1, 1, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [1, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [1, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [1, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [2, 1, 1, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, true), (2, false)], [1, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [1, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [1, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [1, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [2, 1, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, false), (2, false), (0, false)], [1, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, false), (2, false), (0, true)], [2, 1, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, false), (2, true), (0, false)], [1, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, true), (2, false), (0, false)], [1, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (0, false), (2, false), (3, false)], [1, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (3, false), (2, false), (0, false)], [1, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, false), (3, false), (0, false)], [1, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, false), (3, false), (0, true)], [2, 1, 1, 1]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, false), (3, true), (0, false)], [1, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, true), (3, false), (0, false)], [1, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, false), (3, false), (0, false)], [1, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [1, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [1, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, false), (1, false), (2, true), (0, false)], [1, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, false), (1, true), (2, false), (0, false)], [1, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [1, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [1, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [2, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [2, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [2, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, true), (2, false)], [1, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, true), (2, false)], [1, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, true), (2, false)], [2, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [1, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [1, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [2, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [2, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [2, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, false), (2, false), (0, true)], [2, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, false), (2, true), (0, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, false), (2, true), (0, true)], [2, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, true), (2, false), (0, false)], [1, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, true), (2, false), (0, true)], [2, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, true), (2, true), (0, false)], [1, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (0, false), (2, false), (3, false)], [1, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (0, false), (2, false), (3, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (0, false), (2, false), (3, false)], [2, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (3, false), (2, false), (0, true)], [2, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (3, false), (2, true), (0, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (3, true), (2, false), (0, false)], [1, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, false), (3, false), (0, true)], [2, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, false), (3, true), (0, true)], [2, 1, 1, 2]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, true), (3, false), (0, false)], [1, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, true), (3, false), (0, true)], [2, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, true), (3, true), (0, false)], [1, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, false), (3, false), (0, false)], [1, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, false), (3, false), (0, true)], [2, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, false), (3, true), (0, false)], [1, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, true), (3, false), (0, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [1, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [1, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [2, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [2, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, true), (3, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, true), (1, false), (3, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, false), (1, false), (2, true), (0, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, false), (1, false), (2, true), (0, true)], [2, 1, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, false), (1, true), (2, false), (0, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, false), (1, true), (2, false), (0, true)], [2, 2, 1, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, false), (1, true), (2, true), (0, false)], [1, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, true), (1, false), (2, true), (0, false)], [1, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (3, true), (1, true), (2, false), (0, false)], [1, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [2, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [2, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, true), (2, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, true), (2, false)], [2, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, true), (2, false)], [2, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [2, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [2, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, false), (2, true), (0, true)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, true), (2, false), (0, true)], [2, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, true), (2, true), (0, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, true), (2, true), (0, true)], [2, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (0, false), (2, false), (3, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (0, false), (2, false), (3, false)], [2, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (0, false), (2, false), (3, false)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (3, false), (2, true), (0, true)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (3, true), (2, false), (0, true)], [2, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (3, true), (2, true), (0, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, true), (3, false), (0, true)], [2, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (2, false), (3, false), (1, true), (3, true), (0, true)], [2, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, false), (3, false), (0, true)], [2, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, false), (3, true), (0, true)], [2, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, true), (3, false), (0, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, true), (3, false), (0, true)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, true), (3, true), (0, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [2, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [2, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, true), (3, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, true), (3, false)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, true), (1, false), (3, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, true), (1, false), (3, false)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, false), (1, false), (2, true), (0, true)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, false), (1, true), (2, false), (0, true)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, false), (1, true), (2, true), (0, true)], [2, 2, 2, 1]),
   ([(0, false), (1, false), (2, false), (3, false), (3, true), (1, false), (2, true), (0, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (3, true), (1, false), (2, true), (0, true)], [2, 1, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (3, true), (1, true), (2, false), (0, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (3, true), (1, true), (2, false), (0, true)], [2, 2, 1, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (3, true), (1, true), (2, true), (0, false)], [1, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, false), (2, false)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (0, false), (3, false), (1, false), (3, true), (2, false)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (0, false), (2, false), (3, false)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, false), (3, false), (3, true), (2, true), (0, true)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (0, false), (2, false), (3, false)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (1, true), (3, false), (3, true), (2, true), (0, true)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, true), (3, false), (0, true)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (2, true), (3, false), (1, true), (3, true), (0, true)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, false), (3, false)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, false), (1, true), (3, false)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (0, false), (2, true), (1, false), (3, false)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (3, true), (1, false), (2, true), (0, true)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (3, true), (1, true), (2, false), (0, true)], [2, 2, 2, 2]),
   ([(0, false), (1, false), (2, false), (3, false), (3, true), (1, true), (2, true), (0, true)], [2, 2, 2, 2])]

theorem norm_states : ∀ S ∈ states, norm S ∈ skels1 ++ skels2 := by decide +kernel

theorem wf_skels : ∀ S ∈ skels1 ++ skels2, WF S := by decide +kernel

theorem twoStep_skels : ∀ S ∈ skels2, TwoStep S := by decide +kernel

theorem sig_nodup : ((skels1 ++ skels2).map sig).Nodup := by decide +kernel

theorem length_skels1 : ∀ S ∈ skels1, S.2.length = 1 := by decide +kernel

theorem length_skels2 : ∀ S ∈ skels2, 2 ≤ S.2.length := by decide +kernel

theorem oneBlock_skels :
    (([(0, false), (0, false)], [1]) : Skel) ∈ skels1 ∧
    (([(0, false), (0, false)], [2]) : Skel) ∈ skels1 ∧
    (([(0, false), (0, true)], [2]) : Skel) ∈ skels1 := by decide +kernel

def table : List (ℕ × ℕ × ℕ) :=
  [(2, 0, 1), (2, 1, 8), (2, 2, 10), (3, 0, 4), (3, 1, 32), (3, 2, 56), (3, 3, 28),
   (4, 0, 4), (4, 1, 24), (4, 2, 50), (4, 3, 44), (4, 4, 14)]

theorem skels2_table : (skels2.map fun S => (S.2.length, S.2.count 2)) =
    table.flatMap fun x => List.replicate x.2.2 (x.1, x.2.1) := by decide +kernel

theorem skels2_nodup : skels2.Nodup := by decide +kernel

theorem skels1_oneBlock : ∀ S ∈ skels1, S.1 ∈ oneBlock := by decide +kernel

def blk (f : ℕ → Word) (x : Letter) : Word := if x.2 then (f x.1).reverse else f x.1

def Ex (K : List Letter) (f : ℕ → Word) : Word := K.flatMap (blk f)

structure Sys (f : ℕ → Word) : Prop where
  nodup : ∀ i, (f i).Nodup
  disj : ∀ i j, i ≠ j → ∀ a ∈ f i, a ∉ f j

def Fits (m : List ℕ) (f : ℕ → Word) : Prop := ∀ i, min (f i).length 2 = m.getD i 0

@[simp] theorem Ex_nil (f) : Ex [] f = [] := rfl
@[simp] theorem Ex_cons (x K f) : Ex (x :: K) f = blk f x ++ Ex K f := rfl
@[simp] theorem Ex_append (K L f) : Ex (K ++ L) f = Ex K f ++ Ex L f := by simp [Ex]
@[simp] theorem mem_blk {f x a} : a ∈ blk f x ↔ a ∈ f x.1 := by unfold blk; split <;> simp
@[simp] theorem length_blk {f x} : (blk f x).length = (f x.1).length := by unfold blk; split <;> simp

theorem mem_Ex {K f a} : a ∈ Ex K f ↔ ∃ x ∈ K, a ∈ f x.1 := by simp [Ex]

theorem Ex_congr {K f g} (h : ∀ x ∈ K, f x.1 = g x.1) : Ex K f = Ex K g := by
  induction K with
  | nil => rfl
  | cons x K ih =>
    simp only [Ex_cons]
    rw [ih fun y hy => h y (by simp [hy])]
    simp [blk, h x (by simp)]

def Refines (S S' : Skel) : Prop :=
  ∀ f, Sys f → Fits S.2 f → ∃ f', Sys f' ∧ Fits S'.2 f' ∧ Ex S'.1 f' = Ex S.1 f

theorem Refines.refl (S) : Refines S S := fun f h h' => ⟨f, h, h', rfl⟩

theorem Refines.trans {S T U} (h : Refines S T) (h' : Refines T U) : Refines S U := by
  intro f hf hm
  obtain ⟨g, hg, hgm, e⟩ := h f hf hm
  obtain ⟨g', hg', hgm', e'⟩ := h' g hg hgm
  exact ⟨g', hg', hgm', e'.trans e⟩

theorem beq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem beq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, beq_true]

theorem beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_true, decide_eq_true_iff]

theorem clean_refines (S) : Refines S (clean S) := by
  intro f hf hm
  refine ⟨f, hf, hm, ?_⟩
  obtain ⟨K, m⟩ := S
  simp only [clean]
  change Fits m f at hm
  induction K with
  | nil => rfl
  | cons x K ih =>
    have hx := hm x.1
    by_cases h0 : m.getD x.1 0 = 0
    · have : f x.1 = [] := by
        rw [← List.length_eq_zero_iff]; omega
      have hb : blk f x = [] := by simp [blk, this]
      rw [List.filter_cons_of_neg (by simpa [beq_true] using h0)]
      simpa [hb] using ih
    · rw [List.filter_cons_of_pos (by simpa [beq_false] using h0)]
      simp only [List.map_cons, Ex_cons]
      rw [ih]
      congr 1
      by_cases h2 : m.getD x.1 0 = 2
      · rw [h2]; simp [blk]
      · have h1 : (f x.1).length = 1 := by omega
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
        simp [blk, ha]

theorem blk_of_true_or_short {m f i r} (hm : Fits m f) (h : r = true ∨ m.getD i 0 = 1) :
    blk f (i, r) = (f i).reverse := by
  rcases h with rfl | h
  · simp [blk]
  · have h1 : (f i).length = 1 := by have := hm i; omega
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
    simp [blk, ha]

def join (i j : ℕ) (f : ℕ → Word) : ℕ → Word :=
  fun l => if l = i then f i ++ f j else if l = j then [] else f l

theorem mrg_sound {i j m f} (hij : i ≠ j) (hm : Fits m f) :
    ∀ (n : ℕ) (K : List Letter), K.length ≤ n → ∀ (s : Bool) (K' : List Letter),
      mrg i j m s K = some K' → Ex K' (join i j f) = Ex K f := by
  intro n
  induction n with
  | zero =>
    intro K hK s K' h
    have : K = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp [mrg] at h
    subst h; rfl
  | succ n ih =>
    intro K hK s K' h
    match K with
    | [] => simp [mrg] at h; subst h; rfl
    | (a, r) :: t =>
      simp only [List.length_cons] at hK
      rw [mrg.eq_def] at h
      simp only [Bool.cond_eq_ite] at h
      split at h
      · next hne =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_false] at hne
        obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [Ex_cons, Ex_cons, ih t (by omega) _ _ hL]
        simp [blk, join, hne.1, hne.2]
      · match t with
        | [] => simp at h
        | (b, r') :: t' =>
          simp only [List.length_cons] at hK
          simp only at h
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_true] at hc
            obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
            rw [Ex_cons, Ex_cons, Ex_cons, ih t' (by omega) _ _ hL]
            simp [blk, join]
          · split at h
            · next hc =>
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_true] at hc
              obtain ⟨L, hL, rfl⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨-, rfl, rfl, h1, h2⟩ := hc
              rw [Ex_cons, Ex_cons, Ex_cons, ih t' (by omega) _ _ hL,
                blk_of_true_or_short hm h1, blk_of_true_or_short hm h2]
              simp [blk, join]
            · simp at h

theorem join_sys {i j f} (hij : i ≠ j) (hf : Sys f) : Sys (join i j f) := by
  constructor
  · intro l
    unfold join
    split
    · rw [List.nodup_append]
      refine ⟨hf.nodup i, hf.nodup j, ?_⟩
      rintro a ha b hb rfl
      exact hf.disj i j hij a ha hb
    · split
      · simp
      · exact hf.nodup l
  · intro k l hkl a hk hl
    unfold join at hk hl
    split at hk
    · subst_vars
      rw [ite_eq_right (Ne.symm hkl)] at hl
      split at hl
      · simp at hl
      · rcases List.mem_append.mp hk with h | h
        · exact hf.disj _ _ hkl a h hl
        · exact hf.disj _ _ (Ne.symm ‹_›) a h hl
    · split at hk
      · simp at hk
      · split at hl
        · rcases List.mem_append.mp hl with h | h
          · exact hf.disj _ _ ‹_› a hk h
          · exact hf.disj _ _ ‹_› a hk h
        · split at hl
          · simp at hl
          · exact hf.disj _ _ hkl a hk hl

theorem lt_of_getD_ne {m : List ℕ} {i} (h : m.getD i 0 ≠ 0) : i < m.length := by
  by_contra hc
  exact h (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hc)])

theorem join_fits {i j m f} (hij : i ≠ j) (hm : Fits m f) (hi : m.getD i 0 ≠ 0)
    (hj : m.getD j 0 ≠ 0) : Fits ((m.set i 2).set j 0) (join i j f) := by
  intro l
  have li := lt_of_getD_ne hi
  have lj := lt_of_getD_ne hj
  have h1 := hm i
  have h2 := hm j
  have h3 := hm l
  unfold join
  by_cases hli : l = i
  · subst hli
    simp [List.getD_eq_getElem?_getD, li, Ne.symm hij]
    omega
  · by_cases hlj : l = j
    · subst hlj
      simp [List.getD_eq_getElem?_getD, lj, hli]
    · rw [ite_eq_right hli, ite_eq_right hlj, h3]
      simp [List.getD_eq_getElem?_getD, Ne.symm hli, Ne.symm hlj]

theorem pairs_ne : ∀ p ∈ pairs, p.1 ≠ p.2 := by decide

theorem step_refines (S) : Refines S (step S) := by
  unfold step
  cases h : pairs.findSome? (tryMerge S) with
  | none => exact Refines.refl S
  | some T =>
    obtain ⟨p, hp, hT⟩ := List.exists_of_findSome?_eq_some h
    have hne := pairs_ne p hp
    unfold tryMerge at hT
    rw [Bool.cond_eq_ite] at hT
    split at hT
    · simp at hT
    · next hc =>
      simp only [Bool.or_eq_true, beq_true, not_or] at hc
      split at hT
      · simp at hT
      · next K hK =>
        obtain rfl := Option.some.inj hT
        intro f hf hm
        exact ⟨join p.1 p.2 f, join_sys hne hf, join_fits hne hm hc.1 hc.2,
          mrg_sound hne hm _ _ le_rfl _ _ hK⟩

theorem mem_firsts {l a} : a ∈ firsts l ↔ a ∈ l := by
  induction l with
  | nil => simp [firsts]
  | cons b l ih =>
    simp only [firsts, List.mem_cons, List.mem_filter, ih, beq_dec]
    by_cases h : a = b <;> simp [h]

theorem nodup_firsts (l) : (firsts l).Nodup := by
  induction l with
  | nil => simp [firsts]
  | cons b l ih =>
    simp only [firsts, List.nodup_cons, beq_dec]
    exact ⟨by simp, ih.filter _⟩

theorem renumber_refines (S) : Refines S (renumber S) := by
  intro f hf hm
  obtain ⟨K, m⟩ := S
  set o := firsts (K.map Prod.fst) with ho
  have hnd : o.Nodup := nodup_firsts _
  refine ⟨fun i => (o[i]?).elim [] f, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    cases h : o[i]? <;> simp [hf.nodup]
  · intro i j hij a ha hb
    cases h : o[i]? with
    | none => simp [h] at ha
    | some x =>
      cases h' : o[j]? with
      | none => simp [h'] at hb
      | some y =>
        simp only [h, Option.elim] at ha
        simp only [h', Option.elim] at hb
        refine hf.disj x y ?_ a ha hb
        rintro rfl
        obtain ⟨li, _⟩ := List.getElem?_eq_some_iff.mp h
        exact hij ((hnd.getElem?_inj li).mp (h.trans h'.symm))
  · intro i
    simp only [renumber, ← ho]
    cases h : o[i]? with
    | none => simp [List.getD_eq_getElem?_getD, h]
    | some x => simpa [List.getD_eq_getElem?_getD, h] using hm x
  · simp only [renumber, ← ho]
    have key : ∀ L : List Letter, (∀ x ∈ L, x.1 ∈ o) →
        Ex (L.map fun x => (o.idxOf x.1, x.2)) (fun i => (o[i]?).elim [] f) = Ex L f := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x L ih =>
        simp only [List.map_cons, Ex_cons]
        rw [ih fun y hy => hL y (by simp [hy])]
        have hx := hL x (by simp)
        have : o[o.idxOf x.1]? = some x.1 := by
          rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hx)]
          simp
        simp [blk, this]
    exact key K fun x hx => mem_firsts.mpr (List.mem_map_of_mem hx)

theorem norm_refines (S) : Refines S (norm S) :=
  (clean_refines S).trans <| (step_refines _).trans <| (step_refines _).trans <|
    (step_refines _).trans <| renumber_refines _

theorem count_Ex (K f) (s : ℕ+) :
    (Ex K f).count s = ((K.map Prod.fst).map fun i => (f i).count s).sum := by
  induction K with
  | nil => rfl
  | cons x K ih =>
    have : (blk f x).count s = (f x.1).count s := by unfold blk; split <;> simp
    simp [ih, this]

theorem seq_zero {w} (h : HasReductionSequence 0 w) : w = [] := by cases h; rfl

theorem seq_one {w} (h : HasReductionSequence 1 w) :
    ∃ (r : Bool) (β : Word), β ≠ [] ∧ w = β ++ (if r then β.reverse else β) := by
  cases h with
  | cons h1 h2 =>
    have := seq_zero h2
    subst this
    obtain ⟨u, α, v, z, hα, he, hw⟩ := h1
    simp only [List.nil_eq, List.append_eq_nil_iff] at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
    rcases hw with rfl | rfl
    · exact ⟨false, α, hα, by simp⟩
    · exact ⟨true, α, hα, by simp⟩

def fam (a b c d : Word) : ℕ → Word
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => []

theorem templates_perm : ∀ T ∈ templates, (T.map Prod.fst).Perm [0, 1, 2, 3, 0, 1, 2, 3] := by
  decide +kernel

theorem mem_markLists : ∀ a ∈ List.range 3, ∀ b ∈ List.range 3, ∀ c ∈ List.range 3,
    ∀ d ∈ List.range 3, a + b + c ≠ 0 → d ≠ 0 → [a, b, c, d] ∈ markLists := by decide +kernel

theorem cover_mk {T : List Letter} (hT : T ∈ templates) {a b c d w : Word} (hw : IsDOW w)
    (hne : a ++ b ++ c ≠ []) (hd : d ≠ []) (he : Ex T (fam a b c d) = w) :
    ∃ S ∈ states, ∃ f, Sys f ∧ Fits S.2 f ∧ Ex S.1 f = w := by
  have hc : ∀ s, a.count s + b.count s + c.count s + d.count s ≤ 1 := by
    intro s
    have h1 := count_Ex T (fam a b c d) s
    rw [((templates_perm T hT).map _).sum_eq, he] at h1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fam] at h1
    by_cases hs : s ∈ w
    · have := hw s hs
      omega
    · have := List.count_eq_zero_of_not_mem hs
      omega
  refine ⟨(T, [min a.length 2, min b.length 2, min c.length 2, min d.length 2]), ?_,
    fam a b c d, ⟨?_, ?_⟩, ?_, he⟩
  · refine List.mem_flatMap.mpr ⟨T, hT, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
    have h1 : a.length + b.length + c.length ≠ 0 := by
      intro h
      apply hne
      rw [← List.length_eq_zero_iff]
      simp only [List.length_append]; omega
    have h2 : d.length ≠ 0 := by simpa using hd
    exact mem_markLists _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega))
      _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) (by omega) (by omega)
  · intro i
    rw [List.nodup_iff_count_le_one]
    intro s
    have := hc s
    match i with
    | 0 | 1 | 2 | 3 => simp only [fam]; omega
    | _ + 4 => simp [fam]
  · intro i j hij s hi hj
    have := hc s
    rw [← List.count_pos_iff] at hi hj
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact hij rfl
    | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      simp only [fam] at hi hj; omega
    | _ + 4, _ => simp [fam] at hi
    | 0, _ + 4 | 1, _ + 4 | 2, _ + 4 | 3, _ + 4 => simp [fam] at hj
  · intro i
    match i with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => simp [fam]

theorem cover {w : Word} (hw : IsDOW w) (h : HasReductionSequence 2 w) :
    ∃ S ∈ states, ∃ f, Sys f ∧ Fits S.2 f ∧ Ex S.1 f = w := by
  cases h with
  | cons h1 h2 =>
    obtain ⟨r, β, hβ, rfl⟩ := seq_one h2
    obtain ⟨u, α, v, z, hα, he, hw'⟩ := h1
    obtain ⟨t, hw''⟩ : ∃ t : Bool, w = u ++ α ++ v ++ (if t then α.reverse else α) ++ z := by
      rcases hw' with h | h
      · exact ⟨false, by simpa using h⟩
      · exact ⟨true, by simpa using h⟩
    clear hw' h2
    rw [List.append_assoc] at he
    rcases List.append_eq_append_iff.mp he.symm with ⟨c, rfl, h⟩ | ⟨c, rfl, h⟩
    · rcases List.append_eq_append_iff.mp h with ⟨d, rfl, h'⟩ | ⟨d, rfl, h'⟩
      · subst h'
        cases r
        · exact cover_mk (T := [(0, false), (3, false), (1, false), (3, t), (2, false),
            (0, false), (1, false), (2, false)]) (by cases t <;> decide)
            (a := u) (b := v) (c := d) (d := α) hw (by simpa using hβ) hα
            (by rw [hw'']; simp [blk, fam])
        · exact cover_mk (T := [(0, false), (3, false), (1, false), (3, t), (2, false),
            (2, true), (1, true), (0, true)]) (by cases t <;> decide)
            (a := u) (b := v) (c := d) (d := α) hw (by simpa using hβ) hα
            (by rw [hw'']; simp [blk, fam])
      · cases r
        · simp only [Bool.false_eq_true, ite_false] at h'
          rcases List.append_eq_append_iff.mp h' with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
          · exact cover_mk (T := [(0, false), (3, false), (1, false), (2, false),
              (0, false), (1, false), (3, t), (2, false)]) (by cases t <;> decide)
              (a := u) (b := e) (c := z) (d := α) hw (by simpa using hβ) hα
              (by rw [hw'']; simp [blk, fam])
          · exact cover_mk (T := [(0, false), (1, false), (3, false), (2, false),
              (0, false), (3, t), (1, false), (2, false)]) (by cases t <;> decide)
              (a := d) (b := e) (c := c) (d := α) hw (by simpa using hβ) hα
              (by rw [hw'']; simp [blk, fam])
        · simp only [ite_true] at h'
          obtain ⟨D, rfl⟩ : ∃ D, d = List.reverse D := ⟨d.reverse, by simp⟩
          obtain ⟨Z, rfl⟩ : ∃ Z, z = List.reverse Z := ⟨z.reverse, by simp⟩
          rw [← List.reverse_append, List.reverse_inj] at h'
          rcases List.append_eq_append_iff.mp h' with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
          · exact cover_mk (T := [(0, false), (3, false), (1, false), (2, false),
              (2, true), (3, t), (1, true), (0, true)]) (by cases t <;> decide)
              (a := u) (b := e) (c := D) (d := α) hw (by simpa using hβ) hα
              (by rw [hw'']; simp [blk, fam])
          · exact cover_mk (T := [(0, false), (1, false), (3, false), (2, false),
              (2, true), (1, true), (3, t), (0, true)]) (by cases t <;> decide)
              (a := Z) (b := e) (c := c) (d := α) hw (by simpa using hβ) hα
              (by rw [hw'']; simp [blk, fam])
    · cases r
      · simp only [Bool.false_eq_true, ite_false] at h
        subst h
        exact cover_mk (T := [(0, false), (1, false), (2, false), (0, false), (3, false),
          (1, false), (3, t), (2, false)]) (by cases t <;> decide)
          (a := c) (b := v) (c := z) (d := α) hw (by simpa using hβ) hα
          (by rw [hw'']; simp [blk, fam])
      · simp only [ite_true] at h
        obtain ⟨b1, rfl⟩ : ∃ b, z = List.reverse b := ⟨z.reverse, by simp⟩
        obtain ⟨b2, rfl⟩ : ∃ b, v = List.reverse b := ⟨v.reverse, by simp⟩
        obtain ⟨b3, rfl⟩ : ∃ b, c = List.reverse b := ⟨c.reverse, by simp⟩
        rw [← List.reverse_append, ← List.reverse_append, List.reverse_inj] at h
        subst h
        exact cover_mk (T := [(0, false), (1, false), (2, false), (2, true), (3, false),
          (1, true), (3, t), (0, true)]) (by cases t <;> decide)
          (a := b1) (b := b2) (c := b3) (d := α) hw (by simpa using hβ) hα
          (by rw [hw'']; simp [blk, fam])

theorem erase_sys {i f} (hf : Sys f) : Sys (fun l => if l = i then [] else f l) := by
  constructor
  · intro l
    by_cases h : l = i <;> simp [h, hf.nodup]
  · intro k l hkl a hk hl
    by_cases h : k = i
    · simp [h] at hk
    · by_cases h' : l = i
      · simp [h'] at hl
      · simp only [h, h', ite_false] at hk hl
        exact hf.disj k l hkl a hk hl

theorem erase_fits {i m f} (hm : Fits m f) :
    Fits (m.set i 0) (fun l => if l = i then [] else f l) := by
  intro l
  have h3 := hm l
  by_cases h : l = i
  · subst h
    by_cases hl : l < m.length
    · simp [List.getD_eq_getElem?_getD, hl]
    · simp [List.getD_eq_getElem?_getD, hl]
  · simp only [h, ite_false, h3]
    simp [List.getD_eq_getElem?_getD, Ne.symm h]

theorem oneBlock_sound {K g} (h : K ∈ oneBlock) : ∃ t ≤ 1, HasReductionSequence t (Ex K g) := by
  have key : ∀ (r : Bool) (β : Word),
      ∃ t ≤ 1, HasReductionSequence t (β ++ if r then β.reverse else β) := by
    intro r β
    by_cases hβ : β = []
    · subst hβ
      exact ⟨0, by omega, by cases r <;> exact .nil⟩
    · refine ⟨1, le_rfl, .cons (w' := []) ⟨[], β, [], [], hβ, rfl, ?_⟩ .nil⟩
      cases r <;> simp
  simp only [oneBlock, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨0, by omega, .nil⟩
  · simpa [blk] using key false (g 0)
  · simpa [blk] using key true (g 0)

theorem twoStep_sound {S f} (hS : TwoStep S) (hmk : ∀ a ∈ S.2, a = 1 ∨ a = 2) (hf : Sys f)
    (hm : Fits S.2 f) : ∃ t ≤ 2, HasReductionSequence t (Ex S.1 f) := by
  obtain ⟨i, hi, h1, h2⟩ := hS
  obtain ⟨r, h1⟩ : ∃ r, (S.1.filter fun x => x.1 = i) = [(i, false), (i, r)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hi' : i < S.2.length := List.mem_range.mp hi
  have hfi : f i ≠ [] := by
    intro h
    have h3 := hm i
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] at h3
    have := hmk _ (List.getElem_mem hi')
    simp at h3
    omega
  obtain ⟨K1, K', hK, n1, -, h1⟩ := List.filter_eq_cons_iff.mp h1
  obtain ⟨K2, K3, rfl, n2, -, h1⟩ := List.filter_eq_cons_iff.mp h1
  have n3 := List.filter_eq_nil_iff.mp h1
  have e1 : (S.1.filter fun x => x.1 ≠ i) = K1 ++ K2 ++ K3 := by
    rw [hK]
    simp only [List.filter_append, List.filter_cons]
    rw [List.filter_eq_self.mpr, List.filter_eq_self.mpr, List.filter_eq_self.mpr]
    · simp
    · intro x hx; simpa using n3 x hx
    · intro x hx; simpa using n2 x hx
    · intro x hx; simpa using n1 x hx
  obtain ⟨g, -, -, hg⟩ := norm_refines (S.1.filter fun x => x.1 ≠ i, S.2.set i 0) _
    (erase_sys (i := i) hf) (erase_fits hm)
  obtain ⟨t, ht, hs⟩ := oneBlock_sound (g := g) h2
  refine ⟨t + 1, by omega, .cons ⟨Ex K1 f, f i, Ex K2 f, Ex K3 f, hfi, ?_, ?_⟩ hs⟩
  · rw [hg]
    have : Ex (S.1.filter fun x => x.1 ≠ i) (fun l => if l = i then [] else f l) =
        Ex (S.1.filter fun x => x.1 ≠ i) f := by
      apply Ex_congr
      intro x hx
      have := (List.mem_filter.mp hx).2
      simp only [decide_eq_true_eq] at this
      simp [this]
    refine Eq.trans this ?_
    rw [e1, Ex_append, Ex_append]
  · rw [hK]
    cases r
    · left; simp [blk]
    · right; simp [blk]

def lnk (P : Word) (x y : ℕ+) (Q : Word) : Prop :=
  [x, y] <:+: P ∨ [y, x] <:+: P ∨ [x, y] <:+: Q ∨ [y, x] <:+: Q

def linkAt (w : Word) (p : ℕ) : Prop :=
  ∃ P x y Q, w = P ++ x :: y :: Q ∧ P.length = p ∧ lnk P x y Q

theorem linkAt_map {w p} (σ : Equiv.Perm ℕ+) (h : linkAt w p) : linkAt (w.map σ) p := by
  obtain ⟨P, x, y, Q, rfl, rfl, h⟩ := h
  refine ⟨P.map σ, σ x, σ y, Q.map σ, by simp, by simp, ?_⟩
  rcases h with h | h | h | h
  · exact .inl (by simpa using h.map σ)
  · exact .inr (.inl (by simpa using h.map σ))
  · exact .inr (.inr (.inl (by simpa using h.map σ)))
  · exact .inr (.inr (.inr (by simpa using h.map σ)))

theorem linkAt_map_iff {w p} (σ : Equiv.Perm ℕ+) : linkAt (w.map σ) p ↔ linkAt w p := by
  refine ⟨fun h => ?_, linkAt_map σ⟩
  have := linkAt_map σ.symm h
  simpa [Function.comp_def] using this

theorem lnk_of_linkAt {P x y Q} (h : linkAt (P ++ x :: y :: Q) P.length) : lnk P x y Q := by
  obtain ⟨P', x', y', Q', he, hl, h⟩ := h
  obtain ⟨rfl, h2⟩ := List.append_inj he hl.symm
  simp only [List.cons.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  exact h

def bdy (l : List ℕ) (p : ℕ) : Prop := ∃ l1 l2, l = l1 ++ l2 ∧ l1 ≠ [] ∧ p = l1.sum

theorem bdy_nil {p} : ¬ bdy [] p := by
  rintro ⟨l1, l2, h, h1, -⟩
  exact h1 (List.append_eq_nil_iff.mp h.symm).1

theorem bdy_cons {a l p} : bdy (a :: l) p ↔ p = a ∨ ∃ q, bdy l q ∧ p = a + q := by
  constructor
  · rintro ⟨l1, l2, h, h1, rfl⟩
    match l1 with
    | [] => exact absurd rfl h1
    | b :: l1 =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      by_cases h2 : l1 = []
      · subst h2; left; simp
      · right; exact ⟨l1.sum, ⟨l1, l2, rfl, h2, rfl⟩, by simp⟩
  · rintro (rfl | ⟨q, ⟨l1, l2, rfl, h1, rfl⟩, rfl⟩)
    · exact ⟨[p], l, rfl, by simp, by simp⟩
    · exact ⟨a :: l1, l2, rfl, by simp, by simp⟩

theorem bdy_pos {l q} (hl : ∀ a ∈ l, 0 < a) (h : bdy l q) : 0 < q := by
  obtain ⟨l1, l2, rfl, h1, rfl⟩ := h
  match l1 with
  | [] => exact absurd rfl h1
  | b :: l1 =>
    have := hl b (by simp)
    simp; omega

theorem lens_eq : ∀ l l' : List ℕ, (∀ a ∈ l, 0 < a) → (∀ a ∈ l', 0 < a) →
    (∀ p, bdy l p ↔ bdy l' p) → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l', _, _, h => absurd ((h a).mpr (bdy_cons.mpr (.inl rfl))) bdy_nil
  | a :: l, [], _, _, h => absurd ((h a).mp (bdy_cons.mpr (.inl rfl))) bdy_nil
  | a :: l, b :: l', h1, h2, h => by
    have t1 : ∀ x ∈ l, 0 < x := fun x hx => h1 x (by simp [hx])
    have t2 : ∀ x ∈ l', 0 < x := fun x hx => h2 x (by simp [hx])
    have e1 := bdy_cons.mp ((h a).mp (bdy_cons.mpr (.inl rfl)))
    have e2 := bdy_cons.mp ((h b).mpr (bdy_cons.mpr (.inl rfl)))
    have hab : a = b := by
      rcases e1 with e1 | ⟨q, -, e1⟩
      · exact e1
      · rcases e2 with e2 | ⟨q', -, e2⟩ <;> omega
    subst hab
    rw [lens_eq l l' t1 t2]
    intro p
    have h3 := h (a + p)
    rw [bdy_cons, bdy_cons] at h3
    constructor
    · intro hp
      have := bdy_pos t1 hp
      rcases h3.mp (.inr ⟨p, hp, rfl⟩) with h4 | ⟨q, hq, h4⟩
      · omega
      · obtain rfl : p = q := by omega
        exact hq
    · intro hp
      have := bdy_pos t2 hp
      rcases h3.mpr (.inr ⟨p, hp, rfl⟩) with h4 | ⟨q, hq, h4⟩
      · omega
      · obtain rfl : p = q := by omega
        exact hq

theorem length_Ex (K f) : (Ex K f).length = (K.map fun x => (f x.1).length).sum := by
  induction K with
  | nil => rfl
  | cons x K ih => simp [ih]

theorem length_one_of_head_last {l : Word} {a} (hn : l.Nodup) (h1 : l.head? = some a)
    (h2 : l.getLast? = some a) : l.length = 1 := by
  match l with
  | [] => simp at h1
  | [_] => rfl
  | b :: c :: t =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.getLast?_cons_cons] at h2
    exact absurd (List.mem_of_getLast? h2) (List.nodup_cons.mp hn).1

theorem head_blk {f i r} : (blk f (i, r)).head? = if r then (f i).getLast? else (f i).head? := by
  cases r <;> simp [blk]

theorem last_blk {f i r} : (blk f (i, r)).getLast? = if r then (f i).head? else (f i).getLast? := by
  cases r <;> simp [blk]

theorem last_last {f i r r' a} (hf : Sys f) (h : (blk f (i, r)).getLast? = some a)
    (h' : (blk f (i, r')).getLast? = some a) : r = r' ∨ (f i).length = 1 := by
  rw [last_blk] at h h'
  cases r <;> cases r' <;> simp at h h' ⊢
  · exact length_one_of_head_last (hf.nodup i) h' h
  · exact length_one_of_head_last (hf.nodup i) h h'

theorem head_head {f i r r' a} (hf : Sys f) (h : (blk f (i, r)).head? = some a)
    (h' : (blk f (i, r')).head? = some a) : r = r' ∨ (f i).length = 1 := by
  rw [head_blk] at h h'
  cases r <;> cases r' <;> simp at h h' ⊢
  · exact length_one_of_head_last (hf.nodup i) h h'
  · exact length_one_of_head_last (hf.nodup i) h' h

theorem head_last {f i r r' a} (hf : Sys f) (h : (blk f (i, r)).head? = some a)
    (h' : (blk f (i, r')).getLast? = some a) : r ≠ r' ∨ (f i).length = 1 := by
  rw [head_blk] at h
  rw [last_blk] at h'
  cases r <;> cases r' <;> simp at h h' ⊢
  · exact length_one_of_head_last (hf.nodup i) h h'
  · exact length_one_of_head_last (hf.nodup i) h' h

theorem infix_left {c d : ℕ+} {A B : Word} (h : [c, d] <:+: A ++ B) (hc : c ∉ B) (hd : d ∉ B) :
    [c, d] <:+: A := by
  rcases List.infix_append_iff.mp h with h | h | ⟨l1, l2, he, h1, h2⟩
  · exact h
  · exact absurd (h.subset (by simp)) hc
  · match l2 with
    | [] =>
      rw [List.append_nil] at he
      exact he ▸ h1.isInfix
    | e :: l2 =>
      have h3 : e ∈ [c, d] := by rw [he]; simp
      have h4 : e ∈ B := h2.subset (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl
      · exact absurd h4 hc
      · exact absurd h4 hd

theorem infix_right {c d : ℕ+} {A B : Word} (h : [c, d] <:+: B ++ A) (hc : c ∉ B) (hd : d ∉ B) :
    [c, d] <:+: A := by
  have h' : [d, c] <:+: A.reverse ++ B.reverse := by
    rw [← List.reverse_append]
    simpa using List.reverse_infix.mpr h
  have := infix_left h' (by simpa using hd) (by simpa using hc)
  simpa using List.reverse_infix.mpr this

theorem span {f i j c d} (hf : Sys f) (hij : i ≠ j) (hc : c ∈ f i) (hd : d ∈ f j) :
    ∀ K : List Letter, (∀ x ∈ K, f x.1 ≠ []) → [c, d] <:+: Ex K f →
      ∃ p ∈ adjp K, p.1.1 = i ∧ p.2.1 = j ∧ (blk f p.1).getLast? = some c ∧
        (blk f p.2).head? = some d := by
  have lab : ∀ {k l a}, a ∈ f k → a ∈ f l → k = l := by
    intro k l a h1 h2
    by_contra h
    exact hf.disj k l h a h1 h2
  intro K
  induction K with
  | nil => intro _ h; simp at h
  | cons x K ih =>
    intro hK h
    have nb : ¬ [c, d] <:+: blk f x := by
      intro h
      have h1 : c ∈ f x.1 := mem_blk.mp (h.subset (by simp))
      have h2 : d ∈ f x.1 := mem_blk.mp (h.subset (by simp))
      exact hij ((lab hc h1).trans (lab h2 hd))
    have tl : [c, d] <:+: Ex K f → ∃ p ∈ adjp (x :: K), p.1.1 = i ∧ p.2.1 = j ∧
        (blk f p.1).getLast? = some c ∧ (blk f p.2).head? = some d := by
      intro h
      obtain ⟨p, hp, h1⟩ := ih (fun y hy => hK y (by simp [hy])) h
      refine ⟨p, ?_, h1⟩
      match K with
      | [] => simp [adjp] at hp
      | z :: K => exact List.mem_cons_of_mem _ hp
    rw [Ex_cons] at h
    rcases List.infix_append_iff.mp h with h | h | ⟨l1, l2, he, h1, h2⟩
    · exact absurd h nb
    · exact tl h
    · match l1 with
      | [] =>
        rw [List.nil_append] at he
        exact tl (he ▸ h2.isInfix)
      | [e] =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        match K with
        | [] => simp at h2
        | z :: K =>
          have h3 : (blk f x).getLast? = some c := by
            obtain ⟨t, ht⟩ := h1
            rw [← ht]; simp
          have h4 : (blk f z).head? = some d := by
            obtain ⟨t, ht⟩ := h2
            have hz : blk f z ≠ [] := by
              intro h
              have := length_blk (f := f) (x := z)
              rw [h] at this
              exact hK z (by simp) (List.length_eq_zero_iff.mp this.symm)
            rw [Ex_cons] at ht
            have := congrArg List.head? ht
            rw [List.head?_append_of_ne_nil _ hz] at this
            simpa using this.symm
          exact ⟨(x, z), by simp [adjp], lab (mem_blk.mp (List.mem_of_getLast? h3)) hc,
            lab (mem_blk.mp (List.mem_of_head? h4)) hd, h3, h4⟩
      | e :: e' :: l1 =>
        simp only [List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        exact absurd h1.isInfix nb

theorem reducedFrom_split {m x y K2} : ∀ (K1 P : List Letter),
    reducedFrom m P (K1 ++ x :: y :: K2) = true →
      ∀ p ∈ adjp (P ++ K1) ++ adjp K2, mergeable m x y p = false
  | [], P, h => by
    simp only [List.nil_append, reducedFrom, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at h
    simpa using h.1
  | [z], P, h => by
    simp only [List.cons_append, List.nil_append] at h
    rw [reducedFrom, Bool.and_eq_true] at h
    simpa using reducedFrom_split [] (P ++ [z]) h.2
  | z :: z' :: K1, P, h => by
    simp only [List.cons_append] at h
    rw [reducedFrom, Bool.and_eq_true] at h
    have := reducedFrom_split (z' :: K1) (P ++ [z]) h.2
    simpa using this

theorem WF.ne_nil {S f} (hS : WF S) (hm : Fits S.2 f) : ∀ x ∈ S.1, f x.1 ≠ [] := by
  intro x hx h
  have h1 := hS.lt x hx
  have h3 := hm x.1
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at h3
  have := hS.mark _ (List.getElem_mem h1)
  simp at h3
  omega

theorem short_of_length {m f i} (hm : Fits m f) (h : (f i).length = 1) : m.getD i 0 = 1 := by
  have := hm i
  omega

theorem no_lnk {S f K1 K2 x y X Y a b} (hS : WF S) (hf : Sys f) (hm : Fits S.2 f)
    (hK : S.1 = K1 ++ x :: y :: K2) (hx : blk f x = X ++ [a]) (hy : blk f y = b :: Y) :
    ¬ lnk (Ex K1 f ++ X) a b (Y ++ Ex K2 f) := by
  intro h
  have hne := hS.ne_nil hm
  have nx : (X ++ [a]).Nodup := by
    rw [← hx]; unfold blk; split
    · exact List.nodup_reverse.mpr (hf.nodup _)
    · exact hf.nodup _
  have ny : (b :: Y).Nodup := by
    rw [← hy]; unfold blk; split
    · exact List.nodup_reverse.mpr (hf.nodup _)
    · exact hf.nodup _
  have aX : a ∉ X := by
    intro h
    exact (List.nodup_append.mp nx).2.2 a h a (by simp) rfl
  have bY : b ∉ Y := (List.nodup_cons.mp ny).1
  have ax : a ∈ f x.1 := mem_blk.mp (by rw [hx]; simp)
  have by' : b ∈ f y.1 := mem_blk.mp (by rw [hy]; simp)
  have lab : ∀ {k l a}, a ∈ f k → a ∈ f l → k = l := by
    intro k l a h1 h2
    by_contra h
    exact hf.disj k l h a h1 h2
  have hxy : x.1 ≠ y.1 := by
    intro e
    have hc := hS.cnt x.1 (hS.lt x (by rw [hK]; simp))
    rw [hK] at hc
    simp only [List.map_append, List.map_cons, List.count_append, List.count_cons, ← e,
      beq_self_eq_true, ite_true] at hc
    have c1 : ∀ K : List Letter, (∃ s ∈ f x.1, s ∈ Ex K f) → 0 < (K.map Prod.fst).count x.1 := by
      rintro K ⟨s, hs, hs'⟩
      obtain ⟨z, hz, hz'⟩ := mem_Ex.mp hs'
      rw [List.count_pos_iff, lab hs hz']
      exact List.mem_map_of_mem hz
    have h3 : (a ∈ Ex K1 f ++ X) ∨ (b ∈ Y ++ Ex K2 f) := by
      rcases h with h | h | h | h
      · exact .inl (h.subset (by simp))
      · exact .inl (h.subset (by simp))
      · exact .inr (h.subset (by simp))
      · exact .inr (h.subset (by simp))
    rcases h3 with h3 | h3
    · have := c1 K1 ⟨a, ax, (List.mem_append.mp h3).resolve_right aX⟩
      omega
    · have := c1 K2 ⟨b, e ▸ by', (List.mem_append.mp h3).resolve_left bY⟩
      omega
  have bX : b ∉ X := by
    intro h
    have : b ∈ f x.1 := mem_blk.mp (by rw [hx]; simp [h])
    exact hxy (lab this by')
  have aY : a ∉ Y := by
    intro h
    have : a ∈ f y.1 := mem_blk.mp (by rw [hy]; simp [h])
    exact hxy (lab ax this)
  have red := reducedFrom_split K1 [] (hK ▸ hS.red)
  rw [List.nil_append] at red
  have hx' : (blk f (x.1, x.2)).getLast? = some a := by
    change (blk f x).getLast? = some a
    rw [hx]; simp
  have hy' : (blk f (y.1, y.2)).head? = some b := by
    change (blk f y).head? = some b
    rw [hy]; simp
  have n1 : ∀ z ∈ K1, f z.1 ≠ [] := fun z hz => hne z (by rw [hK]; simp [hz])
  have n2 : ∀ z ∈ K2, f z.1 ≠ [] := fun z hz => hne z (by rw [hK]; simp [hz])
  have key1 : ∀ K : List Letter, (∀ z ∈ K, f z.1 ≠ []) →
      (∀ p ∈ adjp K, mergeable S.2 x y p = false) → ¬ [a, b] <:+: Ex K f := by
    intro K hn hr h
    obtain ⟨⟨⟨i, r⟩, ⟨j, s⟩⟩, hp, rfl, rfl, h1, h2⟩ := span hf hxy ax by' K hn h
    have t := hr _ hp
    have e1 : x.2 = r ∨ S.2.getD x.1 0 = 1 :=
      (last_last hf hx' h1).imp_right (short_of_length hm)
    have e2 : y.2 = s ∨ S.2.getD y.1 0 = 1 :=
      (head_head hf hy' h2).imp_right (short_of_length hm)
    rw [← Bool.not_eq_true] at t
    apply t
    simp only [mergeable, Bool.or_eq_true, Bool.and_eq_true, beq_true, beq_iff_eq]
    exact .inl ⟨trivial, trivial, e1, e2⟩
  have key2 : ∀ K : List Letter, (∀ z ∈ K, f z.1 ≠ []) →
      (∀ p ∈ adjp K, mergeable S.2 x y p = false) → ¬ [b, a] <:+: Ex K f := by
    intro K hn hr h
    obtain ⟨⟨⟨j, s⟩, ⟨i, r⟩⟩, hp, rfl, rfl, h1, h2⟩ := span hf (Ne.symm hxy) by' ax K hn h
    have t := hr _ hp
    have e1 : y.2 ≠ s ∨ S.2.getD y.1 0 = 1 :=
      (head_last hf hy' h1).imp_right (short_of_length hm)
    have e2 : x.2 ≠ r ∨ S.2.getD x.1 0 = 1 :=
      (head_last hf h2 hx').imp Ne.symm (short_of_length hm)
    rw [← Bool.not_eq_true] at t
    apply t
    simp only [mergeable, Bool.or_eq_true, Bool.and_eq_true, beq_true, bne_iff_ne]
    exact .inr ⟨trivial, trivial, e1, e2⟩
  have r1 : ∀ p ∈ adjp K1, mergeable S.2 x y p = false := fun p hp => red p (by simp [hp])
  have r2 : ∀ p ∈ adjp K2, mergeable S.2 x y p = false := fun p hp => red p (by simp [hp])
  rcases h with h | h | h | h
  · exact key1 K1 n1 r1 (infix_left h aX bX)
  · exact key2 K1 n1 r1 (infix_left h bX aX)
  · exact key1 K2 n2 r2 (infix_right h aY bY)
  · exact key2 K2 n2 r2 (infix_right h bY aY)

theorem locate {f} : ∀ (K : List Letter) (p : ℕ), 0 < p → p ≤ (Ex K f).length →
    (∃ K1 K2, K = K1 ++ K2 ∧ K1 ≠ [] ∧ p = (Ex K1 f).length) ∨
    ∃ K1 x K2 c d, K = K1 ++ x :: K2 ∧ blk f x = c ++ d ∧ c ≠ [] ∧ d ≠ [] ∧
      p = (Ex K1 f).length + c.length := by
  intro K
  induction K with
  | nil => intro p h1 h2; simp at h2; omega
  | cons x K ih =>
    intro p h1 h2
    rw [Ex_cons, List.length_append] at h2
    rcases lt_trichotomy p (blk f x).length with h | h | h
    · right
      refine ⟨[], x, K, (blk f x).take p, (blk f x).drop p, rfl, by simp, ?_, ?_, ?_⟩
      · intro h3
        have := congrArg List.length h3
        rw [List.length_take] at this
        simp only [List.length_nil] at this
        omega
      · intro h3
        have := congrArg List.length h3
        rw [List.length_drop] at this
        simp only [List.length_nil] at this
        omega
      · rw [List.length_take]; simp only [Ex_nil, List.length_nil]; omega
    · left
      exact ⟨[x], K, rfl, by simp, by simp only [Ex_cons, Ex_nil, List.append_nil]; exact h⟩
    · rcases ih (p - (blk f x).length) (by omega) (by omega) with
        ⟨K1, K2, rfl, h3, h4⟩ | ⟨K1, y, K2, c, d, rfl, h3, h4, h5, h6⟩
      · left
        refine ⟨x :: K1, K2, rfl, by simp, ?_⟩
        rw [Ex_cons, List.length_append]; omega
      · right
        refine ⟨x :: K1, y, K2, c, d, rfl, h3, h4, h5, ?_⟩
        rw [Ex_cons, List.length_append]; omega

theorem infix_partner {f x z a b} (h : [a, b] <:+: blk f x) (hz : z.1 = x.1) :
    [a, b] <:+: blk f z ∨ [b, a] <:+: blk f z := by
  obtain ⟨i, r⟩ := x
  obtain ⟨j, s⟩ := z
  simp only at hz
  subst hz
  have hr : [a, b] <:+: (blk f (j, r)).reverse ∨ [b, a] <:+: (blk f (j, r)).reverse :=
    .inr (by simpa using List.reverse_infix.mpr h)
  cases r <;> cases s
  · exact .inl h
  · simpa [blk] using hr
  · simpa [blk] using hr
  · exact .inl h

theorem blk_infix {f z K} (h : z ∈ K) : blk f z <:+: Ex K f := by
  obtain ⟨K1, K2, rfl⟩ := List.append_of_mem h
  exact ⟨Ex K1 f, Ex K2 f, by simp⟩

theorem bdy_iff {S f} (hS : WF S) (hf : Sys f) (hm : Fits S.2 f) (p : ℕ) :
    bdy (S.1.map fun x => (f x.1).length) p ↔
      0 < p ∧ p ≤ (Ex S.1 f).length ∧ ¬ linkAt (Ex S.1 f) (p - 1) := by
  have hne := hS.ne_nil hm
  constructor
  · rintro ⟨l1, l2, h, h1, rfl⟩
    obtain ⟨K1, K2, hK, rfl, rfl⟩ := List.map_eq_append_iff.mp h
    have h2 : K1 ≠ [] := by rintro rfl; exact h1 rfl
    rw [← length_Ex]
    obtain ⟨K0, x, rfl⟩ : ∃ K0 x, K1 = K0 ++ [x] :=
      ⟨K1.dropLast, K1.getLast h2, (List.dropLast_append_getLast h2).symm⟩
    have hx : f x.1 ≠ [] := hne x (by rw [hK]; simp)
    have hx' : 0 < (f x.1).length := List.length_pos_iff.mpr hx
    have hbx : blk f x ≠ [] := by
      rw [← List.length_pos_iff, length_blk]; exact hx'
    obtain ⟨X, a, hX⟩ : ∃ X a, blk f x = X ++ [a] :=
      ⟨_, _, (List.dropLast_append_getLast hbx).symm⟩
    refine ⟨by simp; omega, by rw [hK]; simp, ?_⟩
    match K2 with
    | [] =>
      rintro ⟨P, u, v, Q, he, hl, -⟩
      rw [hK, List.append_nil] at he
      have := congrArg List.length he
      simp at this hl
      omega
    | y :: K2 =>
      have hy : f y.1 ≠ [] := hne y (by rw [hK]; simp)
      obtain ⟨b, Y, hY⟩ : ∃ b Y, blk f y = b :: Y := by
        match h : blk f y with
        | [] =>
          have := length_blk (f := f) (x := y)
          rw [h] at this
          exact absurd (List.length_eq_zero_iff.mp this.symm) hy
        | b :: Y => exact ⟨b, Y, rfl⟩
      intro h
      have e1 : Ex S.1 f = (Ex K0 f ++ X) ++ a :: b :: (Y ++ Ex K2 f) := by
        rw [hK]; simp [hX, hY]
      have e2 : (Ex (K0 ++ [x]) f).length - 1 = (Ex K0 f ++ X).length := by
        simp only [Ex_append, Ex_cons, Ex_nil, hX, List.append_nil, List.length_append,
          List.length_cons, List.length_nil]
        omega
      rw [e1, e2] at h
      exact no_lnk hS hf hm (by rw [hK]; simp) hX hY (lnk_of_linkAt h)
  · rintro ⟨h1, h2, h3⟩
    rcases locate S.1 p h1 h2 with ⟨K1, K2, hK, h4, h5⟩ | ⟨K1, x, K2, c, d, hK, h4, h5, h6, h7⟩
    · refine ⟨_, K2.map fun x => (f x.1).length, by rw [hK, List.map_append], ?_,
        h5.trans (length_Ex K1 f)⟩
      simpa using h4
    · exfalso
      apply h3
      obtain ⟨c', a, rfl⟩ : ∃ c' a, c = c' ++ [a] :=
        ⟨_, _, (List.dropLast_append_getLast h5).symm⟩
      obtain ⟨b, d', rfl⟩ : ∃ b d', d = b :: d' := List.exists_cons_of_ne_nil h6
      refine ⟨Ex K1 f ++ c', a, b, d' ++ Ex K2 f, by rw [hK]; simp [h4], ?_, ?_⟩
      · rw [h7]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · have hab : [a, b] <:+: blk f x := ⟨c', d', by rw [h4]; simp⟩
        have hc := hS.cnt x.1 (hS.lt x (by rw [hK]; simp))
        rw [hK] at hc
        simp only [List.map_append, List.map_cons, List.count_append, List.count_cons_self] at hc
        have h8 : 0 < (K1.map Prod.fst).count x.1 ∨ 0 < (K2.map Prod.fst).count x.1 := by omega
        rcases h8 with h8 | h8
        · obtain ⟨z, hz, e⟩ := List.mem_map.mp (List.count_pos_iff.mp h8)
          have t := (blk_infix (f := f) hz).trans (List.infix_append_left (l₂ := c'))
          rcases infix_partner hab e with h | h
          · exact .inl (h.trans t)
          · exact .inr (.inl (h.trans t))
        · obtain ⟨z, hz, e⟩ := List.mem_map.mp (List.count_pos_iff.mp h8)
          have t := (blk_infix (f := f) hz).trans (List.infix_append_right (l₁ := d'))
          rcases infix_partner hab e with h | h
          · exact .inr (.inr (.inl (h.trans t)))
          · exact .inr (.inr (.inr (h.trans t)))

theorem blk_inj {S f} (hS : WF S) (hf : Sys f) (hm : Fits S.2 f) {x y : Letter}
    (hx : x ∈ S.1) (hy : y ∈ S.1) (h : blk f x = blk f y) : x = y := by
  have hne := hS.ne_nil hm x hx
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  have hl : x.1 = y.1 := by
    by_contra h1
    have h2 : a ∈ blk f y := h ▸ mem_blk.mpr ha
    exact hf.disj _ _ h1 a ha (mem_blk.mp h2)
  obtain ⟨i, r⟩ := x
  obtain ⟨j, s⟩ := y
  simp only at hl hne
  subst hl
  obtain ⟨b, t, hb⟩ := List.exists_cons_of_ne_nil hne
  have h1 : (blk f (i, r)).head? = (blk f (i, s)).head? := by rw [h]
  have h3 : r = s ∨ (f i).length = 1 := by
    cases hc : (blk f (i, s)).head? with
    | none =>
      rw [List.head?_eq_none_iff] at hc
      have := length_blk (f := f) (x := (i, s))
      rw [hc] at this
      exact absurd (List.length_eq_zero_iff.mp this.symm) hne
    | some c => exact head_head hf (h1.trans hc) hc
  rcases h3 with rfl | h3
  · rfl
  · have h4 := short_of_length hm h3
    have h5 := hS.short _ hx h4
    have h6 := hS.short _ hy h4
    simp only at h5 h6
    rw [h5, h6]

theorem skel_inj {S S' : Skel} (hS : S ∈ skels1 ++ skels2) (hS' : S' ∈ skels1 ++ skels2)
    {f f' : ℕ → Word} (hf : Sys f) (hm : Fits S.2 f) (hf' : Sys f') (hm' : Fits S'.2 f')
    {σ : Equiv.Perm ℕ+} (h : Ex S'.1 f' = (Ex S.1 f).map σ) :
    S = S' ∧ ∀ i < S.2.length, (f' i).length = (f i).length := by
  have w := wf_skels S hS
  have w' := wf_skels S' hS'
  have hne := w.ne_nil hm
  have hne' := w'.ne_nil hm'
  have hl : (S'.1.map fun x => (f' x.1).length) = S.1.map fun x => (f x.1).length := by
    apply lens_eq
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact List.length_pos_iff.mpr (hne' x hx)
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact List.length_pos_iff.mpr (hne x hx)
    · intro p
      rw [bdy_iff w hf hm, bdy_iff w' hf' hm', h, linkAt_map_iff, List.length_map]
  have hb : S'.1.map (blk f') = (S.1.map (blk f)).map (List.map σ) := by
    rw [List.eq_iff_flatten_eq]
    constructor
    · rw [← List.map_flatten, ← List.flatMap_def, ← List.flatMap_def]
      exact h
    · simpa [Function.comp_def] using hl
  have hlen : S'.1.length = S.1.length := by simpa using congrArg List.length hb
  have hR : ∀ p (h1 : p < S.1.length), blk f' (S'.1[p]'(hlen ▸ h1)) = (blk f S.1[p]).map σ := by
    intro p h1
    have := List.getElem_of_eq hb (i := p) (by simp [hlen, h1])
    simpa using this
  have lab : ∀ {g : ℕ → Word}, Sys g → ∀ {k l a}, a ∈ g k → a ∈ g l → k = l := by
    intro g hg k l a h1 h2
    by_contra h
    exact hg.disj k l h a h1 h2
  have h1 : ∀ p q (hp : p < S.1.length) (hq : q < S.1.length),
      (S.1[p].1 = S.1[q].1 ↔ (S'.1[p]'(hlen ▸ hp)).1 = (S'.1[q]'(hlen ▸ hq)).1) := by
    intro p q hp hq
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hne _ (List.getElem_mem hp))
    have m1 : ∀ q (hq : q < S.1.length), a ∈ f S.1[q].1 ↔ σ a ∈ f' (S'.1[q]'(hlen ▸ hq)).1 := by
      intro q hq
      rw [← mem_blk, ← mem_blk, hR q hq]
      simp
    constructor
    · intro e
      exact lab hf' ((m1 p hp).mp ha) ((m1 q hq).mp (e ▸ ha))
    · intro e
      exact lab hf ha ((m1 q hq).mpr (e ▸ (m1 p hp).mp ha))
  have h2 : ∀ p q (hp : p < S.1.length) (hq : q < S.1.length),
      (S.1[p] = S.1[q] ↔ S'.1[p]'(hlen ▸ hp) = S'.1[q]'(hlen ▸ hq)) := by
    intro p q hp hq
    constructor
    · intro e
      apply blk_inj w' hf' hm' (List.getElem_mem _) (List.getElem_mem _)
      rw [hR p hp, hR q hq, e]
    · intro e
      apply blk_inj w hf hm (List.getElem_mem _) (List.getElem_mem _)
      have := (hR p hp).symm.trans ((congrArg (blk f') e).trans (hR q hq))
      exact List.map_injective_iff.mpr σ.injective this
  have hsize : ∀ p (hp : p < S.1.length),
      (f' (S'.1[p]'(hlen ▸ hp)).1).length = (f S.1[p].1).length := by
    intro p hp
    have := congrArg List.length (hR p hp)
    simpa using this
  have hsig : sig S = sig S' := by
    apply List.ext_getElem
    · simp [sig, hlen]
    · intro p hp hp'
      have hp1 : p < S.1.length := by simpa [sig] using hp
      simp only [sig, List.getElem_map, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · congr 1
        apply List.ext_getElem
        · simp [hlen]
        · intro q hq hq'
          have hq1 : q < S.1.length := by simpa using hq
          simp only [List.getElem_map, decide_eq_decide]
          exact h1 p q hp1 hq1
      · congr 1
        apply List.ext_getElem
        · simp [hlen]
        · intro q hq hq'
          have hq1 : q < S.1.length := by simpa using hq
          simp only [List.getElem_map, decide_eq_decide]
          exact h2 p q hp1 hq1
      · rw [← hm, ← hm', hsize p hp1]
  have hSS : S = S' := List.inj_on_of_nodup_map sig_nodup hS hS' hsig
  refine ⟨hSS, ?_⟩
  intro i hi
  have hc : 0 < (S.1.map Prod.fst).count i := by rw [w.cnt i hi]; omega
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp hc)
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  subst hSS
  exact hsize p hp

def szs : List ℕ → ℕ → Finset (List ℕ)
  | [], n => if n = 0 then {[]} else ∅
  | a :: m, n =>
    if a = 1 then (if n = 0 then ∅ else (szs m (n - 1)).image (1 :: ·))
    else (Finset.range (n - 1)).biUnion fun j => (szs m j).image ((n - j) :: ·)

theorem mem_szs : ∀ (m : List ℕ) (n : ℕ) (s : List ℕ), (∀ a ∈ m, a = 1 ∨ a = 2) →
    (s ∈ szs m n ↔ (s.map fun x => min x 2) = m ∧ s.sum = n) := by
  intro m
  induction m with
  | nil =>
    intro n s _
    simp only [szs, List.map_eq_nil_iff]
    split
    · next h => subst h; simp only [Finset.mem_singleton]; constructor
                · rintro rfl; simp
                · exact fun h => h.1
    · next h => simp only [Finset.notMem_empty, false_iff, not_and]; rintro rfl h'; exact h h'.symm
  | cons a m ih =>
    intro n s hm
    have hm' : ∀ a ∈ m, a = 1 ∨ a = 2 := fun x hx => hm x (by simp [hx])
    simp only [szs]
    rcases hm a (by simp) with rfl | rfl
    · simp only [ite_true]
      by_cases hn : n = 0
      · subst hn
        simp only [ite_true, Finset.notMem_empty, false_iff, not_and]
        intro h
        match s with
        | [] => simp at h
        | x :: s =>
          simp only [List.map_cons, List.cons.injEq] at h
          simp only [List.sum_cons]
          omega
      · simp only [hn, ite_false, Finset.mem_image]
        constructor
        · rintro ⟨s, hs, rfl⟩
          obtain ⟨h1, h2⟩ := (ih _ _ hm').mp hs
          refine ⟨by simp [h1], by simp only [List.sum_cons]; omega⟩
        · rintro ⟨h1, h2⟩
          match s with
          | [] => simp at h1
          | x :: s =>
            simp only [List.map_cons, List.cons.injEq] at h1
            simp only [List.sum_cons] at h2
            obtain rfl : x = 1 := by omega
            exact ⟨s, (ih _ _ hm').mpr ⟨h1.2, by omega⟩, rfl⟩
    · simp only [OfNat.ofNat_ne_one, ite_false, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image]
      constructor
      · rintro ⟨j, hj, s, hs, rfl⟩
        obtain ⟨h1, h2⟩ := (ih _ _ hm').mp hs
        refine ⟨?_, by simp only [List.sum_cons]; omega⟩
        simp only [List.map_cons, h1, List.cons.injEq, and_true]
        omega
      · rintro ⟨h1, h2⟩
        match s with
        | [] => simp at h1
        | x :: s =>
          simp only [List.map_cons, List.cons.injEq] at h1
          simp only [List.sum_cons] at h2
          exact ⟨s.sum, by omega, s, (ih _ _ hm').mpr ⟨h1.2, rfl⟩, by congr 1; omega⟩

def F (k c n : ℕ) : ℕ := if k + c ≤ n then Nat.multichoose c (n - (k + c)) else 0

theorem sum_F (k c : ℕ) : ∀ n, ∑ j ∈ Finset.range n, F k c j =
    if k + c < n then Nat.multichoose (c + 1) (n - 1 - (k + c)) else 0
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_F k c n]
    unfold F
    rcases lt_trichotomy (k + c) n with h | h | h
    · obtain ⟨s, rfl⟩ : ∃ s, n = k + c + s + 1 := ⟨n - (k + c) - 1, by omega⟩
      have e1 : k + c + s + 1 - 1 - (k + c) = s := by omega
      have e2 : k + c + s + 1 - (k + c) = s + 1 := by omega
      have e3 : k + c + s + 1 + 1 - 1 - (k + c) = s + 1 := by omega
      rw [e1, e2, e3, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        Nat.multichoose_succ_succ]
      omega
    · subst h
      simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem card_szs : ∀ (m : List ℕ) (n : ℕ), (∀ a ∈ m, a = 1 ∨ a = 2) →
    (szs m n).card = F m.length (m.count 2) n := by
  intro m
  induction m with
  | nil =>
    intro n _
    cases n with
    | zero => simp [szs, F]
    | succ n => simp [szs, F]
  | cons a m ih =>
    intro n hm
    have hm' : ∀ a ∈ m, a = 1 ∨ a = 2 := fun x hx => hm x (by simp [hx])
    have inj : ∀ x : ℕ, Function.Injective (fun s : List ℕ => x :: s) := by
      intro x s t h
      simpa using h
    simp only [szs]
    rcases hm a (by simp) with rfl | rfl
    · simp only [ite_true]
      have hc : (1 :: m).count 2 = m.count 2 := by simp
      rw [hc, List.length_cons]
      by_cases hn : n = 0
      · subst hn
        simp [F]
      · rw [ite_eq_right hn, Finset.card_image_of_injective _ (inj 1), ih _ hm']
        unfold F
        by_cases h : m.length + m.count 2 ≤ n - 1
        · rw [ite_eq_left h, ite_eq_left (by omega)]
          congr 1; omega
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    · simp only [OfNat.ofNat_ne_one, ite_false]
      have hc : (2 :: m).count 2 = m.count 2 + 1 := by simp
      rw [hc, List.length_cons, Finset.card_biUnion]
      · rw [Finset.sum_congr rfl fun j _ => by
          rw [Finset.card_image_of_injective _ (inj (n - j)), ih j hm'], sum_F]
        unfold F
        by_cases h : m.length + m.count 2 < n - 1
        · rw [ite_eq_left h, ite_eq_left (by omega)]
          congr 1; omega
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      · intro i hi j hj hij
        rw [Finset.mem_coe, Finset.mem_range] at hi hj
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s hs hs'
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨t', -, h⟩ := Finset.mem_image.mp hs'
        simp only [List.cons.injEq] at h
        omega

theorem multichoose_three (k : ℕ) : 2 * Nat.multichoose 3 k = (k + 1) * (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.multichoose_succ_succ, Nat.mul_add, ih, Nat.multichoose_two]
    ring

theorem multichoose_four (k : ℕ) : 6 * Nat.multichoose 4 k = (k + 1) * (k + 2) * (k + 3) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := multichoose_three (k + 1)
    rw [Nat.multichoose_succ_succ, Nat.mul_add, ih]
    linear_combination 3 * this

theorem total (n : ℕ) (hn : 3 ≤ n) :
    3 * (((skels2.map fun S => F S.2.length (S.2.count 2) n).sum : ℕ) : ℤ) =
      7 * n ^ 3 - 18 * n ^ 2 - 7 * n + 30 := by
  have h1 : (skels2.map fun S => F S.2.length (S.2.count 2) n) =
      (skels2.map fun S => (S.2.length, S.2.count 2)).map fun x => F x.1 x.2 n := by
    simp [Function.comp_def]
  rw [h1, skels2_table]
  simp only [table, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append,
    List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  by_cases h8 : n < 8
  · interval_cases n <;> simp [F]
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 8 := ⟨n - 8, by omega⟩
    have e : ∀ k c j : ℕ, k + c + j = 8 → F k c (t + 8) = Nat.multichoose c (t + j) := by
      intro k c j h
      unfold F
      rw [ite_eq_left (by omega)]
      congr 1; omega
    rw [e 2 0 6 rfl, e 2 1 5 rfl, e 2 2 4 rfl, e 3 0 5 rfl, e 3 1 4 rfl, e 3 2 3 rfl,
      e 3 3 2 rfl, e 4 0 4 rfl, e 4 1 3 rfl, e 4 2 2 rfl, e 4 3 1 rfl, e 4 4 0 rfl]
    have a1 := multichoose_three (t + 2)
    have a2 := multichoose_three (t + 1)
    have a3 := multichoose_four (t + 0)
    simp only [Nat.multichoose_zero_succ, Nat.multichoose_one, Nat.multichoose_two]
    zify at a1 a2 a3 ⊢
    push_cast at a1 a2 a3 ⊢
    linear_combination 42 * a1 + 66 * a2 + 7 * a3

theorem IsDOW.map {w : Word} (hw : IsDOW w) (σ : Equiv.Perm ℕ+) : IsDOW (w.map σ) := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  rw [List.count_map_of_injective _ _ σ.injective]
  exact hw a ha

theorem size_map (w : Word) (σ : Equiv.Perm ℕ+) : size (w.map σ) = size w := by
  unfold size
  rw [List.toFinset_map, Finset.card_image_of_injective _ σ.injective]

theorem HasReductionSequence.map {t w} (h : HasReductionSequence t w) (σ : Equiv.Perm ℕ+) :
    HasReductionSequence t (w.map σ) := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih =>
    obtain ⟨u, α, v, z, hα, rfl, h⟩ := h1
    refine .cons ⟨u.map σ, α.map σ, v.map σ, z.map σ, by simpa using hα, by simp, ?_⟩ ih
    rcases h with rfl | rfl
    · left; simp
    · right; simp

theorem map_map_symm (w : Word) (σ : Equiv.Perm ℕ+) : (w.map σ).map σ.symm = w := by
  simp [Function.comp_def]

theorem index_map (w : Word) (σ : Equiv.Perm ℕ+) :
    patternRecurrenceIndex (w.map σ) = patternRecurrenceIndex w := by
  unfold patternRecurrenceIndex
  congr 1
  ext t
  exact ⟨fun h => map_map_symm w σ ▸ h.map σ.symm, fun h => h.map σ⟩

theorem length_eq_two_mul_size {w : Word} (hw : IsDOW w) : w.length = 2 * size w := by
  rw [← List.sum_toFinset_count_eq_length w,
    Finset.sum_congr rfl fun a ha => hw a (List.mem_toFinset.mp ha)]
  simp [size, mul_comm]

theorem exists_leximin (w : Word) : ∃ σ : Equiv.Perm ℕ+, IsLeximin (w.map σ) := by
  have wf : WellFounded (List.Shortlex (α := ℕ+) (· < ·)) := List.Shortlex.wf wellFounded_lt
  obtain ⟨v, ⟨σ, rfl⟩, hv⟩ := wf.has_min (Set.range fun σ : Equiv.Perm ℕ+ => w.map σ)
    ⟨_, ⟨1, rfl⟩⟩
  refine ⟨σ, fun τ => ?_⟩
  by_contra h
  rw [not_le] at h
  refine hv ((w.map σ).map τ) ⟨σ.trans τ, by simp [Function.comp_def]⟩ ?_
  exact List.Shortlex.of_lex (by simp) h

theorem leximin_unique {w : Word} {σ : Equiv.Perm ℕ+} (h : IsLeximin w)
    (h' : IsLeximin (w.map σ)) : w.map σ = w := by
  apply le_antisymm
  · have := h' σ.symm
    rwa [map_map_symm] at this
  · exact h σ

theorem exists_perm : ∀ F F' : Word, F.Nodup → F'.Nodup → F.length = F'.length →
    ∃ σ : Equiv.Perm ℕ+, F' = F.map σ
  | [], [], _, _, _ => ⟨1, rfl⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: t, b :: t', h1, h2, h => by
    rw [List.nodup_cons] at h1 h2
    obtain ⟨σ, rfl⟩ := exists_perm t t' h1.2 h2.2 (by simpa using h)
    refine ⟨σ.trans (Equiv.swap (σ a) b), ?_⟩
    simp only [List.map_cons, Equiv.trans_apply, Equiv.swap_apply_left, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro x hx
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne]
    · intro e
      exact h1.1 (σ.injective e ▸ hx)
    · rintro rfl
      exact h2.1 (List.mem_map_of_mem hx)

theorem all_nodup {f} (hf : Sys f) (k : ℕ) : ((List.range k).flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => hf.nodup i, ?_⟩
  refine List.nodup_range.imp ?_
  intro i j hij
  exact fun a ha hb => hf.disj i j hij a ha hb

theorem relabel {S : Skel} {f f'} (hS : WF S) (hf : Sys f) (hf' : Sys f')
    (h : ∀ i < S.2.length, (f' i).length = (f i).length) :
    ∃ σ : Equiv.Perm ℕ+, Ex S.1 f' = (Ex S.1 f).map σ := by
  set k := S.2.length with hk
  have hl : (List.range k).map (fun i => (f' i).length) =
      (List.range k).map fun i => (f i).length :=
    List.map_congr_left fun i hi => h i (List.mem_range.mp hi)
  obtain ⟨σ, hσ⟩ := exists_perm _ _ (all_nodup hf k) (all_nodup hf' k) (by
    rw [List.length_flatMap, List.length_flatMap, hl])
  have hb : (List.range k).map f' = ((List.range k).map f).map (List.map σ) := by
    rw [List.eq_iff_flatten_eq]
    constructor
    · rw [← List.map_flatten, ← List.flatMap_def, ← List.flatMap_def]
      exact hσ
    · simpa [Function.comp_def] using hl
  rw [List.map_map] at hb
  have hi : ∀ i < k, f' i = (f i).map σ := fun i hi =>
    List.map_inj_left.mp hb i (List.mem_range.mpr hi)
  refine ⟨σ, ?_⟩
  unfold Ex
  rw [List.map_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro x hx
  have := hi x.1 (hS.lt x hx)
  unfold blk
  split <;> simp [this]

theorem WF.perm {S} (hS : WF S) :
    (S.1.map Prod.fst).Perm (List.range S.2.length ++ List.range S.2.length) := by
  rw [List.perm_iff_count]
  intro i
  rw [List.count_append]
  by_cases h : i < S.2.length
  · rw [hS.cnt i h, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr h)]
  · rw [List.count_eq_zero_of_not_mem, List.count_eq_zero_of_not_mem]
    · simpa using h
    · intro hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      exact h (hS.lt x hx)

theorem Ex_perm {S f} (hS : WF S) :
    (Ex S.1 f).Perm ((List.range S.2.length).flatMap f ++ (List.range S.2.length).flatMap f) := by
  rw [List.perm_iff_count]
  intro s
  rw [count_Ex, (hS.perm.map _).sum_eq]
  simp [List.count_flatMap, Function.comp_def]

theorem Ex_isDOW {S f} (hS : WF S) (hf : Sys f) : IsDOW (Ex S.1 f) := by
  intro s hs
  rw [(Ex_perm hS).mem_iff, List.mem_append, or_self] at hs
  rw [(Ex_perm hS).count_eq, List.count_append,
    List.count_eq_one_of_mem (all_nodup hf _) hs]

theorem Ex_size {S f} (hS : WF S) (hf : Sys f) :
    size (Ex S.1 f) = ((List.range S.2.length).map fun i => (f i).length).sum := by
  have h1 := length_eq_two_mul_size (Ex_isDOW hS hf)
  rw [(Ex_perm hS).length_eq, List.length_append, List.length_flatMap] at h1
  omega

theorem one_block {w : Word} (hw : IsDOW w) (h : HasReductionSequence 1 w) :
    ∃ S ∈ skels1, ∃ f, Sys f ∧ Fits S.2 f ∧ Ex S.1 f = w := by
  obtain ⟨r, β, hβ, rfl⟩ := seq_one h
  have hn : β.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro s
    by_cases hs : s ∈ β
    · have := hw s (by simp [hs])
      cases r <;> simp at this <;> omega
    · rw [List.count_eq_zero_of_not_mem hs]; omega
  let f : ℕ → Word := fun i => if i = 0 then β else []
  have hf : Sys f := by
    constructor
    · intro i; by_cases h : i = 0 <;> simp [f, h, hn]
    · intro i j hij a ha hb
      by_cases h : i = 0
      · by_cases h' : j = 0
        · exact hij (h.trans h'.symm)
        · simp [f, h'] at hb
      · simp [f, h] at ha
  have hfit : Fits [min β.length 2] f := by
    intro i
    match i with
    | 0 => simp [f]
    | i + 1 => simp [f]
  have hl : β.length ≠ 0 := by simpa using hβ
  by_cases h1 : β.length = 1
  · refine ⟨_, oneBlock_skels.1, f, hf, by simpa [h1] using hfit, ?_⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    cases r <;> simp [blk, f]
  · have h2 : min β.length 2 = 2 := by omega
    rw [h2] at hfit
    cases r
    · exact ⟨_, oneBlock_skels.2.1, f, hf, hfit, by simp [blk, f]⟩
    · exact ⟨_, oneBlock_skels.2.2, f, hf, hfit, by simp [blk, f]⟩

theorem mem1 {S} (h : S ∈ skels1) : S ∈ skels1 ++ skels2 := List.mem_append_left _ h

theorem mem2 {S} (h : S ∈ skels2) : S ∈ skels1 ++ skels2 := List.mem_append_right _ h

theorem index_eq_two {S f} (hS : S ∈ skels2) (hf : Sys f) (hm : Fits S.2 f) :
    patternRecurrenceIndex (Ex S.1 f) = 2 := by
  have w := wf_skels S (mem2 hS)
  have hk := length_skels2 S hS
  have low : ∀ t, HasReductionSequence t (Ex S.1 f) → 2 ≤ t := by
    intro t ht
    match t with
    | 0 =>
      have h0 := congrArg List.length (seq_zero ht)
      rw [(Ex_perm w).length_eq, List.length_append, List.length_flatMap] at h0
      have h1 : 0 < (S.1.map Prod.fst).count 0 := by rw [w.cnt 0 (by omega)]; omega
      obtain ⟨x, hx, e⟩ := List.mem_map.mp (List.count_pos_iff.mp h1)
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (w.ne_nil hm x hx)
      have : a ∈ Ex S.1 f := mem_Ex.mpr ⟨x, hx, ha⟩
      rw [seq_zero ht] at this
      simp at this
    | 1 =>
      obtain ⟨T, hT, g, hg, hgm, e⟩ := one_block (Ex_isDOW w hf) ht
      have := (skel_inj (mem2 hS) (mem1 hT) hf hm hg hgm (σ := 1) (by simpa using e)).1
      subst this
      have := length_skels1 S hT
      omega
    | t + 2 => omega
  obtain ⟨t, ht, h⟩ := twoStep_sound (twoStep_skels S hS) w.mark hf hm
  obtain rfl : t = 2 := le_antisymm ht (low t h)
  exact le_antisymm (Nat.sInf_le h) (le_csInf ⟨2, h⟩ low)

def std (s : List ℕ) : ℕ → Word := fun i =>
  (List.range (s.getD i 0)).map fun j => (Nat.pair i j).succPNat

theorem length_std (s i) : (std s i).length = s.getD i 0 := by simp [std]

theorem std_sys (s) : Sys (std s) := by
  constructor
  · intro i
    refine List.nodup_range.map ?_
    intro j j' h
    exact (Nat.pair_eq_pair.mp (Nat.succPNat_injective h)).2
  · intro i i' hij a ha hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j', -, h⟩ := List.mem_map.mp hb
    exact hij (Nat.pair_eq_pair.mp (Nat.succPNat_injective h)).1.symm

theorem std_fits {s m : List ℕ} (h : (s.map fun x => min x 2) = m) : Fits m (std s) := by
  intro i
  subst h
  rw [length_std]
  by_cases hi : i < s.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, hi]

theorem map_getD_range (s : List ℕ) : ((List.range s.length).map fun i => s.getD i 0) = s := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

noncomputable def leximinOf (w : Word) : Word := w.map (exists_leximin w).choose

noncomputable def build (x : (_ : Skel) × List ℕ) : Word := leximinOf (Ex x.1.1 (std x.2))

def indexSet (n : ℕ) : Finset ((_ : Skel) × List ℕ) := skels2.toFinset.sigma fun S => szs S.2 n

theorem mem_indexSet {n S s} : ⟨S, s⟩ ∈ indexSet n ↔
    S ∈ skels2 ∧ (s.map fun x => min x 2) = S.2 ∧ s.sum = n := by
  unfold indexSet
  rw [Finset.mem_sigma, List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (mem_szs _ _ _ (wf_skels S (mem2 h1)).mark).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (mem_szs _ _ _ (wf_skels S (mem2 h1)).mark).mpr h2⟩

theorem card_indexSet (n : ℕ) :
    (indexSet n).card = (skels2.map fun S => F S.2.length (S.2.count 2) n).sum := by
  unfold indexSet
  rw [Finset.card_sigma, List.sum_toFinset _ skels2_nodup]
  congr 1
  apply List.map_congr_left
  intro S hS
  exact card_szs _ _ (wf_skels S (mem2 hS)).mark

def indexTwo (n : ℕ) : Set Word :=
  {w | IsDOW w ∧ size w = n ∧ IsLeximin w ∧ patternRecurrenceIndex w = 2}

attribute [irreducible] skels1 skels2 indexSet

theorem build_injOn (n : ℕ) : Set.InjOn build (indexSet n) := by
  intro x hx x' hx' h
  obtain ⟨S, s⟩ := x
  obtain ⟨S', s'⟩ := x'
  obtain ⟨h1, h2, h3⟩ := mem_indexSet.mp (Finset.mem_coe.mp hx)
  obtain ⟨h1', h2', h3'⟩ := mem_indexSet.mp (Finset.mem_coe.mp hx')
  simp only [build, leximinOf] at h
  set σ := (exists_leximin (Ex S.1 (std s))).choose
  set σ' := (exists_leximin (Ex S'.1 (std s'))).choose
  have e : Ex S'.1 (std s') = (Ex S.1 (std s)).map (σ.trans σ'.symm) := by
    have := congrArg (List.map σ'.symm) h
    rw [map_map_symm] at this
    rw [← this]
    simp [Function.comp_def]
  obtain ⟨rfl, hl⟩ := skel_inj (mem2 h1) (mem2 h1') (std_sys s) (std_fits h2) (std_sys s')
    (std_fits h2') e
  have l1 : s.length = S.2.length := by simpa using congrArg List.length h2
  have l2 : s'.length = S.2.length := by simpa using congrArg List.length h2'
  have : s = s' := by
    rw [← map_getD_range s, ← map_getD_range s', l1, l2]
    apply List.map_congr_left
    intro i hi
    have := hl i (List.mem_range.mp hi)
    rw [length_std, length_std] at this
    exact this.symm
  rw [this]

theorem image_build (n : ℕ) : build '' (indexSet n) = indexTwo n := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨S, s⟩ := x
    obtain ⟨h1, h2, h3⟩ := mem_indexSet.mp (Finset.mem_coe.mp hx)
    have wf := wf_skels S (mem2 h1)
    have l1 : s.length = S.2.length := by simpa using congrArg List.length h2
    refine ⟨(Ex_isDOW wf (std_sys s)).map _, ?_, (exists_leximin _).choose_spec, ?_⟩
    · change size (leximinOf _) = n
      unfold leximinOf
      rw [size_map, Ex_size wf (std_sys s), ← l1]
      simp only [length_std]
      rw [map_getD_range, h3]
    · change patternRecurrenceIndex (leximinOf _) = 2
      unfold leximinOf
      rw [index_map]
      exact index_eq_two h1 (std_sys s) (std_fits h2)
  · rintro ⟨hw, hsz, hlex, hidx⟩
    have hne : {t | HasReductionSequence t w}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      unfold patternRecurrenceIndex at hidx
      rw [h, Nat.sInf_empty] at hidx
      omega
    have h2 : HasReductionSequence 2 w := by
      have := Nat.sInf_mem hne
      unfold patternRecurrenceIndex at hidx
      rwa [hidx] at this
    obtain ⟨S0, hS0, f0, hf0, hm0, e0⟩ := cover hw h2
    obtain ⟨g, hg, hgm, e⟩ := norm_refines S0 f0 hf0 hm0
    rw [e0] at e
    have hS := norm_states S0 hS0
    set S := norm S0
    have hS2 : S ∈ skels2 := by
      rcases List.mem_append.mp hS with h | h
      · obtain ⟨t, ht, h3⟩ := oneBlock_sound (g := g) (skels1_oneBlock S h)
        rw [e] at h3
        have h4 : patternRecurrenceIndex w ≤ t := Nat.sInf_le h3
        omega
      · exact h
    have wf := wf_skels S hS
    have hs1 : ((List.range S.2.length).map fun i => (g i).length).map (fun x => min x 2) =
        S.2 := by
      rw [List.map_map]
      conv_rhs => rw [← map_getD_range S.2]
      exact List.map_congr_left fun i _ => hgm i
    have hs2 : ((List.range S.2.length).map fun i => (g i).length).sum = n := by
      rw [← Ex_size wf hg, e, hsz]
    refine ⟨⟨S, (List.range S.2.length).map fun i => (g i).length⟩,
      Finset.mem_coe.mpr (mem_indexSet.mpr ⟨hS2, hs1, hs2⟩), ?_⟩
    obtain ⟨σ, hσ⟩ := relabel wf hg (std_sys ((List.range S.2.length).map fun i => (g i).length))
      (fun i hi => by rw [length_std]; simp [List.getD_eq_getElem?_getD, hi])
    rw [e] at hσ
    unfold build leximinOf
    simp only
    have hl := (exists_leximin (Ex S.1
      (std ((List.range S.2.length).map fun i => (g i).length)))).choose_spec
    set τ := (exists_leximin (Ex S.1
      (std ((List.range S.2.length).map fun i => (g i).length)))).choose
    have e2 : (Ex S.1 (std ((List.range S.2.length).map fun i => (g i).length))).map τ =
        w.map (σ.trans τ) := by
      rw [hσ]; simp [Function.comp_def]
    rw [e2] at hl ⊢
    exact leximin_unique hlex hl

-- arXiv 2612.00880, Conjecture conj:two.
theorem card_index_two (n : ℕ) (hn : 3 ≤ n) :
    ({w : Word | IsDOW w ∧ size w = n ∧ IsLeximin w ∧ patternRecurrenceIndex w = 2}.ncard : ℚ) =
      7 / 3 * n ^ 3 - 6 * n ^ 2 - 7 / 3 * n + 10 := by
  have h1 : (indexTwo n).ncard = (indexSet n).card := by
    rw [← image_build n, (build_injOn n).ncard_image,
      Set.ncard_coe_finset]
  have h2 := total n hn
  rw [← card_indexSet, ← h1] at h2
  have h3 : 3 * ((indexTwo n).ncard : ℚ) = 7 * n ^ 3 - 18 * n ^ 2 - 7 * n + 30 := by
    exact_mod_cast h2
  change ((indexTwo n).ncard : ℚ) = _
  linarith

end DoubleOccurrenceWords

#print axioms DoubleOccurrenceWords.card_index_two
