from math_harness.catalogue.extract import extract_statements
from math_harness.catalogue.helpers import HelperLibrary

FULL = """module

public import Mathlib

@[expose] public section

namespace Nat

/-- `n` is `k`-full. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

instance Full.decide : ∀ k n, Decidable (Full k n) := by
  intro k n
  dsimp [Full]
  infer_instance

abbrev Powerful : ℕ → Prop := (2).Full

def Unrelated : ℕ := 3

theorem full_zero (k : ℕ) : Full k 0 := by
  simp [Full]

end Nat
"""

AP = """module

public import FormalConjecturesForMathlib.NumberTheory.Full

@[expose] public section

open Finset

variable {α : Type*} [AddCommMonoid α]

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s = {a + n • d | (n : ℕ) (_ : n < l)}

namespace Set.IsAPOfLength

theorem card {s : Set α} {l : ℕ∞} (h : s.IsAPOfLength l) : True := trivial

end Set.IsAPOfLength

def powerfulAP (s : Set ℕ) : Prop := s.IsAPOfLength 3 ∧ ∀ n ∈ s, Nat.Powerful n

scoped notation "𝟙_" A:max => Set.indicator A 1
"""

OTHER_PROBLEM = """module

public import FormalConjecturesUtil

@[expose] public section

namespace Legendre

def LegendreProp : Prop := ∀ n : ℕ, ∃ p, n ^ 2 < p ∧ p.Prime

@[category research open, AMS 11]
theorem legendre : LegendreProp := by
  sorry

end Legendre
"""

LIBRARY = HelperLibrary(
    {
        "FormalConjecturesForMathlib.NumberTheory.Full": FULL,
        "FormalConjecturesForMathlib.Combinatorics.AP": AP,
        "FormalConjectures.Wikipedia.Legendre": OTHER_PROBLEM,
    }
)


def challenge(body: str, imports: str = "") -> str:
    src = f"module\n\npublic import FormalConjecturesUtil\n{imports}\n@[expose] public section\n\n{body}"
    (s,) = extract_statements(src, "1", LIBRARY)
    return s.challenge


def test_dot_notation_helper_is_inlined_in_its_namespace_with_its_instance():
    c = challenge(
        "namespace Erdos1\n\n@[category research open, AMS 11]\ntheorem erdos_1 : ∃ n > 0, (2).Full n := by\n  sorry\n\nend Erdos1\n"
    )
    assert c.startswith("import Mathlib\n\nsection\n")
    assert "namespace Nat\n\ndef Full (k : ℕ) (n : ℕ) : Prop" in c
    assert "instance Full.decide" in c and "end Nat" in c
    assert "Unrelated" not in c and "full_zero" not in c and "Powerful" not in c
    assert "module" not in c and "@[expose]" not in c and "public" not in c
    assert c.index("end Nat") < c.index("namespace Erdos1")
    assert c.count("sorry") == 1


def test_helpers_are_pulled_transitively_in_import_order_with_their_context():
    c = challenge("open Set\n\n@[category research open, AMS 11]\ntheorem erdos_1 : ∃ s : Set ℕ, powerfulAP s := by\n  sorry\n")
    assert c.index("def Full") < c.index("abbrev Powerful") < c.index("def Set.IsAPOfLength") < c.index("def powerfulAP")
    assert "open Finset" in c and "variable {α : Type*} [AddCommMonoid α]" in c
    assert "theorem card" not in c and "𝟙_" not in c


def test_open_namespace_resolves_unqualified_helpers():
    c = challenge("open Nat\n\n@[category research open, AMS 11]\ntheorem erdos_1 : Powerful 4 := by\n  sorry\n")
    assert "abbrev Powerful" in c and "def Full" in c


def test_notation_is_inlined_when_its_token_is_used():
    c = challenge("@[category research open, AMS 11]\ntheorem erdos_1 : (𝟙_ {1} : ℕ → ℕ) 1 = 1 := by\n  sorry\n")
    assert 'scoped notation "𝟙_" A:max => Set.indicator A 1' in c


def test_imported_problem_defs_come_along_but_not_their_sorry_theorems():
    body = "@[category research open, AMS 11]\ntheorem erdos_1 : Legendre.LegendreProp := by\n  sorry\n"
    c = challenge(body, "public import FormalConjectures.Wikipedia.Legendre\n")
    assert "def LegendreProp" in c and "theorem legendre" not in c
    assert "def LegendreProp" not in challenge(body)


def test_no_library_means_no_prelude():
    src = "@[category research open, AMS 11]\ntheorem erdos_1 : (2).Full 4 := by\n  sorry\n"
    (s,) = extract_statements(src, "1")
    assert s.challenge == "import Mathlib\n\ntheorem erdos_1 : (2).Full 4 := by\n  sorry\n"


def test_proved_lemmas_citing_a_dropped_sorry_statement_are_dropped():
    src = (
        "@[category research solved, AMS 11]\ntheorem erdos_1.variants.aux : 2 = 2 := by\n  sorry\n\n"
        "theorem uses_aux : 2 = 2 := erdos_1.variants.aux\n\ntheorem uses_uses : 2 = 2 := uses_aux\n\n"
        "theorem fine : 3 = 3 := rfl\n\n"
        "@[category research open, AMS 11]\ntheorem erdos_1 : 1 = 1 := by\n  sorry\n"
    )
    c = {s.id: s for s in extract_statements(src, "1")}["erdos_1"].challenge
    assert "uses_aux" not in c and "uses_uses" not in c and "theorem fine" in c


QUAD = """namespace QuadraticMap

theorem Anisotropic.nondeg {Q : ℕ → ℕ} (h : Q 0 = 0) : Q 0 = 0 := h

theorem Anisotropic.unused {Q : ℕ → ℕ} (h : Q 0 = 0) : Q 0 = 0 := h

end QuadraticMap

namespace QuadraticForm

def dims : Set ℕ := {n | n = n}

theorem mem_dims_iff {n : ℕ} : n ∈ dims ↔ True := by simp [dims]

def usesLemmas : Prop := ∀ (h : (0 : ℕ) = 0), h.Anisotropic.nondeg = h ∧ mem_dims_iff.mpr trivial = mem_dims_iff.mpr trivial

end QuadraticForm

scoped[EuclideanGeometry] notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)
"""


def test_lemmas_used_by_dot_notation_or_with_a_projection_suffix_are_pulled_in():
    lib = HelperLibrary({"FormalConjecturesForMathlib.Quad": QUAD})
    selected = {lib.items[i].chunk.name for i in lib.select("theorem t : QuadraticForm.usesLemmas := by\n  sorry")}
    assert {"usesLemmas", "Anisotropic.nondeg", "mem_dims_iff", "dims"} <= selected
    assert "Anisotropic.unused" not in selected


def test_scoped_notation_needs_its_namespace_opened():
    lib = HelperLibrary({"FormalConjecturesForMathlib.Quad": QUAD})
    assert "ℝ^" not in lib.prelude("theorem t (s : Set (ℝ^2)) : s = s := rfl")
    opened = lib.prelude("open scoped EuclideanGeometry\n\ntheorem t (s : Set (ℝ^2)) : s = s := rfl")
    assert 'scoped[EuclideanGeometry] notation "ℝ^" n:65' in opened


def test_a_dotted_declaration_name_opens_its_namespace_for_the_body():
    src = "theorem Finset.base : True := trivial\n\ntheorem Finset.derived : True := base\n"
    lib = HelperLibrary({"FormalConjecturesForMathlib.Order": src})
    assert "theorem Finset.base" in lib.prelude("theorem t : True := Finset.derived")


def test_scoped_notation_used_by_a_helper_whose_file_opens_the_namespace():
    notation = 'namespace Set\n\ndef one (A : Set ℕ) : ℕ → ℕ := fun _ ↦ 1\n\nscoped notation "𝟙_" A:max => one A\n\nend Set\n'
    user = "open Set\n\ndef rep (A : Set ℕ) : ℕ → ℕ := 𝟙_A\n"
    lib = HelperLibrary({"FormalConjecturesForMathlib.A": notation, "FormalConjecturesForMathlib.B": user})
    out = lib.prelude("theorem t : rep ∅ 0 = 1 := sorry")
    assert out.index('scoped notation "𝟙_"') < out.index("def rep")


def test_end_of_a_dotted_name_closes_every_namespace_it_names():
    src = "namespace Set\n\nnamespace HasD\n\ndef a : ℕ := 1\n\nend Set.HasD\n\nnamespace Nat\n\ndef b : ℕ := 2\n\nend Nat\n"
    lib = HelperLibrary({"FormalConjecturesForMathlib.D": src})
    assert "Nat.b" in {n for item in lib.items for n in item.names}


def test_instances_about_mathlib_types_come_with_their_module():
    src = "def Dense' (s : Set ℕ) : Prop := s = s\n\ninstance : Nonempty {s : Set ℕ // Dense s} := ⟨⟨Set.univ, dense_univ⟩⟩\n"
    lib = HelperLibrary({"FormalConjecturesForMathlib.T": src, "FormalConjecturesForMathlib.U": "instance : Inhabited ℕ := ⟨0⟩\n"})
    out = lib.prelude("theorem t : Dense' ∅ := sorry")
    assert "instance : Nonempty" in out and "Inhabited" not in out


def test_examples_and_declarations_after_the_target_are_dropped():
    src = (
        "namespace E\n\ndef d : Nat := 1\n\nexample : d = 1 := by simp [d]\n\n"
        "@[category research open, AMS 11]\ntheorem erdos_1 : d = 1 := by\n  sorry\n\n"
        "theorem sanity : d = 1 := by simp\n\nend E\n"
    )
    (s,) = extract_statements(src, "1")
    assert "def d" in s.challenge and "example" not in s.challenge and "sanity" not in s.challenge
    assert s.challenge.rstrip().endswith("end E")
