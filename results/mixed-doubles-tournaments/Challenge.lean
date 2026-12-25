abbrev Game := Nat × Nat × Nat × Nat

def partners (G : List Game) : List (Nat × Nat) := G.flatMap fun (a, b, c, d) => [(a, b), (c, d)]
def mixedOpponents (G : List Game) : List (Nat × Nat) := G.flatMap fun (a, b, c, d) => [(a, d), (c, b)]
def menOpponents (G : List Game) : List (Nat × Nat) := G.flatMap fun (a, _, c, _) => [(a, c), (c, a)]
def womenOpponents (G : List Game) : List (Nat × Nat) := G.flatMap fun (_, b, _, d) => [(b, d), (d, b)]

def ValidGames (n : Nat) (G : List Game) : Prop :=
  ∀ g ∈ G, match g with
    | (a, b, c, d) => a < n ∧ b < n ∧ c < n ∧ d < n ∧ a ≠ c ∧ b ≠ d

def OnceUnlessSpouses (n k : Nat) (L : List (Nat × Nat)) : Prop :=
  ∀ i < n, ∀ j < n, L.count (i, j) = if i = j ∧ i < k then 0 else 1

def SameSex (n k : Nat) (L : List (Nat × Nat)) : Prop :=
  (∀ i < n, i < k → ∀ j < n, j ≠ i → L.count (i, j) = 1) ∧
  (∀ i < n, k ≤ i → ∃ r < n, k ≤ r ∧ r ≠ i ∧ L.count (i, r) = 2 ∧
    ∀ j < n, j ≠ i → j ≠ r → L.count (i, j) = 1)

def IsCMDRR (n k : Nat) (G : List Game) : Prop :=
  k ≤ n ∧ ValidGames n G ∧
  OnceUnlessSpouses n k (partners G) ∧ OnceUnlessSpouses n k (mixedOpponents G) ∧
  SameSex n k (menOpponents G) ∧ SameSex n k (womenOpponents G)

theorem tournaments_exist :
    ∀ p ∈ [(12, 2), (12, 6), (12, 8), (13, 3), (13, 7), (14, 2), (14, 6), (15, 3), (15, 7),
      (15, 9), (16, 2), (16, 10), (17, 3), (17, 7), (17, 11), (18, 2), (18, 10), (19, 3),
      (19, 11), (20, 2), (20, 14), (21, 11), (22, 2), (22, 14), (23, 15), (24, 2), (24, 14),
      (25, 15)],
      ∃ G, IsCMDRR p.1 p.2 G := by
  sorry
