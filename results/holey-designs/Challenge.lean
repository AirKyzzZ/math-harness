abbrev Block := Nat × Nat × Nat × Nat

def hole (n p : Nat) : Nat := if p < 2 * n then p / 2 else n

def ValidBlocks (n u : Nat) (B : List Block) : Prop :=
  ∀ b ∈ B, match b with
    | (a, b, c, d) => (∀ p ∈ [a, b, c, d], p < 2 * n + u) ∧ ([a, b, c, d].map (hole n)).Nodup

def CoversOnce (n u : Nat) (B : List Block) (pairs : Block → List (Nat × Nat)) : Prop :=
  ∀ x y, x < 2 * n + u → y < 2 * n + u → hole n x ≠ hole n y →
    (B.flatMap pairs).count (x, y) = 1

def IsHSD (n u : Nat) (B : List Block) : Prop :=
  ValidBlocks n u B ∧
  CoversOnce n u B (fun (a, b, c, d) => [(a, b), (b, a), (c, d), (d, c)]) ∧
  CoversOnce n u B (fun (a, b, c, d) => [(a, c), (c, a), (b, d), (d, b)]) ∧
  CoversOnce n u B (fun (a, b, c, d) => [(a, d), (d, a), (b, c), (c, b)])

def IsHPMD4 (n u : Nat) (B : List Block) : Prop :=
  ValidBlocks n u B ∧
  CoversOnce n u B (fun (a, b, c, d) => [(a, b), (b, c), (c, d), (d, a)]) ∧
  CoversOnce n u B (fun (a, b, c, d) => [(a, c), (b, d), (c, a), (d, b)]) ∧
  CoversOnce n u B (fun (a, b, c, d) => [(a, d), (b, a), (c, b), (d, c)])

theorem small_designs_exist :
    (∃ B, IsHSD 7 5 B) ∧
    (∃ B, IsHSD 7 6 B) ∧
    (∃ B, IsHSD 11 9 B) ∧
    (∃ B, IsHSD 11 10 B) ∧
    (∃ B, IsHPMD4 7 5 B) ∧
    (∃ B, IsHPMD4 7 6 B) ∧
    (∃ B, IsHPMD4 11 10 B) := by
  sorry
