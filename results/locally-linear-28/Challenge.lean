import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Chebyshev

open Finset

namespace T28

def EveryEdgeInUniqueTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v → ∃! w, G.Adj u w ∧ G.Adj v w

noncomputable def triangleCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  {s : Finset V | G.IsNClique 3 s}.ncard

theorem max_triangles_28 :
    IsGreatest {t | ∃ G : SimpleGraph (Fin 28), EveryEdgeInUniqueTriangle G ∧ triangleCount G = t}
      45 := by
  sorry

end T28
