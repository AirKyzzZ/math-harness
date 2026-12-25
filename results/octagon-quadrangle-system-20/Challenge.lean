abbrev Octagon := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def vertices : Octagon → List Nat
  | (a, b, c, d, e, f, g, h) => [a, b, c, d, e, f, g, h]

def edges : Octagon → List (Nat × Nat)
  | (a, b, c, d, e, f, g, h) =>
    [(a, b), (b, c), (c, d), (d, e), (e, f), (f, g), (g, h), (h, a), (a, d), (e, h)]

def IsOQS (v : Nat) (B : List Octagon) : Prop :=
  (∀ o ∈ B, (vertices o).Nodup ∧ ∀ x ∈ vertices o, x < v) ∧
  ∀ y < v, ∀ x < y, (B.flatMap edges).count (x, y) + (B.flatMap edges).count (y, x) = 1

theorem octagon_quadrangle_system_20 : ∃ B, IsOQS 20 B := by
  sorry
