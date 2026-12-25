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
  refine ⟨[
    (0, 4, 1, 6, 9, 3, 10, 16),
    (0, 17, 18, 3, 1, 16, 19, 2),
    (1, 5, 0, 7, 8, 2, 11, 17),
    (2, 6, 3, 4, 11, 1, 8, 18),
    (3, 7, 2, 5, 10, 0, 9, 19),
    (6, 19, 1, 10, 9, 2, 16, 5),
    (7, 18, 0, 11, 8, 3, 17, 4),
    (8, 0, 12, 5, 13, 16, 15, 19),
    (8, 6, 7, 9, 12, 2, 3, 13),
    (9, 1, 13, 4, 12, 17, 14, 18),
    (10, 2, 14, 7, 15, 18, 13, 17),
    (11, 3, 15, 6, 14, 19, 12, 16),
    (11, 5, 4, 10, 15, 1, 0, 14),
    (12, 7, 16, 3, 14, 4, 18, 10),
    (13, 6, 17, 2, 15, 5, 19, 11),
    (14, 5, 18, 1, 12, 6, 16, 8),
    (15, 4, 19, 0, 13, 7, 17, 9),
    (15, 8, 10, 13, 14, 9, 11, 12),
    (19, 7, 5, 17, 16, 4, 6, 18)], ?_, ?_⟩ <;> decide +kernel

#print axioms octagon_quadrangle_system_20
