import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric

open Matrix

namespace Parter

variable {V : Type} [Fintype V] [DecidableEq V]

-- arXiv 2612.24884, definition of property (P), with S(G) unfolded.
def HasPropertyP (G : SimpleGraph V) : Prop :=
  ∃ A : Matrix V V ℝ, A.IsSymm ∧ (∀ i j, i ≠ j → (A i j ≠ 0 ↔ G.Adj i j)) ∧
    A.det ≠ 0 ∧ ∀ i, A⁻¹ i i = 0

-- arXiv 2612.24884, Conjecture conj-1, for finite connected graphs.
def EdgeOnePerturbationConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → G ≠ ⊤ → HasPropertyP G →
      ∀ u v : V, u ≠ v → ¬ G.Adj u v → HasPropertyP (G ⊔ SimpleGraph.edge u v)

theorem edgeOnePerturbationConjecture_false : ¬ EdgeOnePerturbationConjecture := by
  sorry

end Parter
