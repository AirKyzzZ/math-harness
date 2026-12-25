abbrev Block := Nat × Nat × Nat × Nat

def Block.has (b : Block) (x : Nat) : Bool :=
  Nat.beq b.1 x || Nat.beq b.2.1 x || Nat.beq b.2.2.1 x || Nat.beq b.2.2.2 x

def IsDesign (v lam : Nat) (B : List Block) : Prop :=
  (∀ b ∈ B, b.1 < b.2.1 ∧ b.2.1 < b.2.2.1 ∧ b.2.2.1 < b.2.2.2 ∧ b.2.2.2 < v) ∧
  ∀ y < v, ∀ x < y, B.countP (fun b => b.has x && b.has y) = lam

def Indecomposable (v lam : Nat) (B : List Block) : Prop :=
  ∀ (S : List Block) (mu : Nat), S.Sublist B → 1 ≤ mu → mu < lam → ¬ IsDesign v mu S

theorem indecomposable_designs_exist :
    ∀ p ∈ [(16, 4), (19, 4), (22, 4), (25, 4), (28, 4), (34, 4), (16, 5), (25, 5),
      (28, 5), (37, 5), (12, 6), (13, 6), (16, 6), (17, 6), (20, 6)],
      ∃ B, IsDesign p.1 p.2 B ∧ B.Nodup ∧ Indecomposable p.1 p.2 B := by
  sorry
