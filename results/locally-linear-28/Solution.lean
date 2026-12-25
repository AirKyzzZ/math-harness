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

section Upper

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → V → V}

def IsPartner (G : SimpleGraph V) (p : V → V → V) : Prop :=
  ∀ u v, G.Adj u v → (G.Adj u (p u v) ∧ G.Adj v (p u v)) ∧
    ∀ w, G.Adj u w → G.Adj v w → w = p u v

theorem exists_partner (h : ∀ u v, G.Adj u v → ∃! w, G.Adj u w ∧ G.Adj v w) :
    ∃ p, IsPartner G p := by
  classical
  refine ⟨fun u v => if a : G.Adj u v then (h u v a).choose else u, fun u v a => ?_⟩
  have := (h u v a).choose_spec
  dsimp only
  rw [dite_eq_left a]
  exact ⟨this.1, fun w h1 h2 => this.2 w ⟨h1, h2⟩⟩

theorem partner_partner (hp : IsPartner G p) {u v : V} (a : G.Adj u v) : p u (p u v) = v :=
  ((hp _ _ (hp u v a).1.1).2 v a (hp u v a).1.2.symm).symm

theorem even_degree (hp : IsPartner G p) (v : V) : Even (G.degree v) := by
  have : ∑ _u ∈ G.neighborFinset v, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun u _ => p v u) (fun _ _ => by decide) ?_ ?_ ?_
    · intro u hu _ e
      have := (hp v u (by simpa using hu)).1.2
      rw [e] at this
      exact G.irrefl this
    · intro u hu
      simpa using (hp v u (by simpa using hu)).1.1
    · intro u hu
      exact partner_partner hp (by simpa using hu)
  rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at this
  simpa using this

theorem triangle_union (hp : IsPartner G p) {x y z : V} (a : G.Adj x y) (b : G.Adj x z)
    (c : G.Adj y z) :
    #(G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset z) + 3
      = G.degree x + G.degree y + G.degree z := by
  have key : ∀ {x y z : V}, G.Adj x y → G.Adj x z → G.Adj y z →
      G.neighborFinset x ∩ G.neighborFinset y = {z} := by
    intro x y z a b c
    ext w
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rw [(hp x y a).2 w h1 h2, (hp x y a).2 z b c]
    · rintro rfl
      exact ⟨b, c⟩
  have h1 := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  have h2 := card_union_add_card_inter (G.neighborFinset x ∪ G.neighborFinset y)
    (G.neighborFinset z)
  rw [key a b c] at h1
  rw [union_inter_distrib_right, key b a c.symm, key c a.symm b.symm,
    card_union_of_disjoint (disjoint_singleton.2 a.ne'), card_singleton, card_singleton] at h2
  simp only [SimpleGraph.card_neighborFinset_eq_degree, card_singleton] at h1 h2
  omega

theorem triangle_degree (hp : IsPartner G p) (hV : Fintype.card V = 28) {x y z : V}
    (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj y z) :
    G.degree x + G.degree y + G.degree z ≤ 30 := by
  have h1 := triangle_union hp a b c
  have h2 := card_le_univ (G.neighborFinset x ∪ G.neighborFinset y ∪ G.neighborFinset z)
  obtain ⟨i, hi⟩ := even_degree hp x
  obtain ⟨j, hj⟩ := even_degree hp y
  obtain ⟨k, hk⟩ := even_degree hp z
  omega

theorem sum_neighbor_swap (f : V → ℕ) :
    ∑ x, ∑ y ∈ G.neighborFinset x, f y = ∑ y, G.degree y * f y := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun y => G.neighborFinset y)
    (by intro x y; simp [G.adj_comm])]
  simp

theorem sum_partner (hp : IsPartner G p) (f : V → ℕ) (x : V) :
    ∑ y ∈ G.neighborFinset x, f (p x y) = ∑ y ∈ G.neighborFinset x, f y := by
  refine Finset.sum_nbij' (p x) (p x) ?_ ?_ ?_ ?_ ?_ <;> intro y hy <;>
    have a : G.Adj x y := by simpa using hy
  · simpa using (hp x y a).1.1
  · simpa using (hp x y a).1.1
  · exact partner_partner hp a
  · exact partner_partner hp a
  · rfl

theorem sum_sq_degree (hp : IsPartner G p) (hV : Fintype.card V = 28) :
    ∑ x, G.degree x * G.degree x ≤ 10 * ∑ x, G.degree x := by
  have h : ∑ x, ∑ y ∈ G.neighborFinset x, (G.degree x + G.degree y + G.degree (p x y))
      ≤ ∑ x, ∑ y ∈ G.neighborFinset x, 30 := by
    refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
    have a : G.Adj x y := by simpa using hy
    exact triangle_degree hp hV a (hp x y a).1.1 (hp x y a).1.2
  have e : ∀ x, ∑ y ∈ G.neighborFinset x, G.degree (p x y)
      = ∑ y ∈ G.neighborFinset x, G.degree y := sum_partner hp (fun y => G.degree y)
  simp only [sum_add_distrib, e, sum_neighbor_swap] at h
  simp only [sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul] at h
  rw [← sum_mul] at h
  omega

def codeg (G : SimpleGraph V) [DecidableRel G.Adj] (v y : V) : ℕ :=
  #(G.neighborFinset v ∩ G.neighborFinset y)

theorem codeg_comm (v y : V) : codeg G v y = codeg G y v := by
  simp [codeg, inter_comm]

def outer (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter fun y => y ≠ v ∧ ¬ G.Adj v y

theorem mem_outer {v y : V} : y ∈ outer G v ↔ y ≠ v ∧ ¬ G.Adj v y := by simp [outer]

theorem sum_split {M : Type*} [AddCommMonoid M] (f : V → M) (v : V) :
    ∑ y, f y = f v + ∑ y ∈ G.neighborFinset v, f y + ∑ y ∈ outer G v, f y := by
  have hd : Disjoint (insert v (G.neighborFinset v)) (outer G v) := by
    rw [disjoint_left]
    intro y hy hy'
    rw [mem_outer] at hy'
    simp only [mem_insert, SimpleGraph.mem_neighborFinset] at hy
    tauto
  have hu : (univ : Finset V) = insert v (G.neighborFinset v) ∪ outer G v := by
    ext y
    simp only [mem_univ, mem_union, mem_insert, SimpleGraph.mem_neighborFinset, mem_outer, true_iff]
    tauto
  rw [hu, sum_union hd, sum_insert (by simp)]

theorem card_outer (v : V) : Fintype.card V = 1 + G.degree v + #(outer G v) := by
  have := sum_split (G := G) (fun _ => 1) v
  simpa using this

theorem sum_codeg (hp : IsPartner G p) (v : V) :
    ∑ y ∈ outer G v, codeg G v y + 2 * G.degree v = ∑ u ∈ G.neighborFinset v, G.degree u := by
  have h1 : ∑ y ∈ outer G v, codeg G v y
      = ∑ u ∈ G.neighborFinset v, #(G.neighborFinset u ∩ outer G v) := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := outer G v)
      (t := G.neighborFinset v) (fun a b => G.Adj a b)
    simp only [bipartiteAbove, bipartiteBelow] at this
    convert this using 2 with y hy u hu
    · rw [codeg]; congr 1; ext w; simp
    · congr 1; ext w; simp [G.adj_comm, and_comm]
  have h2 : ∀ u ∈ G.neighborFinset v, G.degree u = #(G.neighborFinset u ∩ outer G v) + 2 := by
    intro u hu
    have a : G.Adj v u := by simpa using hu
    have e : G.neighborFinset u = (G.neighborFinset u ∩ outer G v) ∪ {v, p v u} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_inter, mem_outer, mem_insert,
        mem_singleton]
      constructor
      · intro b
        by_cases hw : w = v
        · tauto
        by_cases c : G.Adj v w
        · right; right; exact (hp v u a).2 w c b
        · tauto
      · rintro (⟨b, _⟩ | rfl | rfl)
        · exact b
        · exact a.symm
        · exact (hp v u a).1.2
    have dj : Disjoint (G.neighborFinset u ∩ outer G v) {v, p v u} := by
      rw [disjoint_right]
      intro w hw hw'
      simp only [mem_inter, mem_outer] at hw'
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hw'.2.1 rfl
      · exact hw'.2.2 (hp v u a).1.1
    have := congrArg card e
    rw [card_union_of_disjoint dj, card_pair (hp v u a).1.1.ne] at this
    simpa using this
  rw [h1, sum_congr rfl h2, sum_add_distrib]
  simp [mul_comm]

theorem two_codeg_add (hp : IsPartner G p) {v y : V} (hy : ¬ G.Adj v y) (hne : y ≠ v)
    (S : Finset V) (hS : ∀ a ∈ S, G.Adj y a ∧ ¬ G.Adj v a ∧ ¬ G.Adj v (p y a)) :
    2 * codeg G v y + #S ≤ G.degree y := by
  have h1 : #(G.neighborFinset v ∩ G.neighborFinset y)
      ≤ #((G.neighborFinset y \ G.neighborFinset v) \ S) := by
    refine card_le_card_of_injOn (p y) ?_ ?_
    · intro u hu
      simp only [coe_inter, Set.mem_inter_iff, mem_coe, SimpleGraph.mem_neighborFinset] at hu
      have q := hp y u hu.2
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, SimpleGraph.mem_neighborFinset]
      refine ⟨⟨q.1.1, fun c => ?_⟩, fun c => ?_⟩
      · have r := hp u (p y u) q.1.2
        exact hne ((r.2 y hu.2.symm q.1.1.symm).trans (r.2 v hu.1.symm c.symm).symm)
      · have := (hS _ c).2.2
        rw [partner_partner hp hu.2] at this
        exact this hu.1
    · intro u hu w hw e
      simp only [coe_inter, Set.mem_inter_iff, mem_coe, SimpleGraph.mem_neighborFinset] at hu hw
      rw [← partner_partner hp hu.2, ← partner_partner hp hw.2, e]
  have h2 := card_sdiff_add_card_inter (G.neighborFinset y) (G.neighborFinset v)
  have h3 : S ⊆ G.neighborFinset y \ G.neighborFinset v := fun a ha => by
    simpa using ⟨(hS a ha).1, (hS a ha).2.1⟩
  have h4 := card_sdiff_add_card_eq_card h3
  rw [inter_comm] at h2
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at h2
  unfold codeg
  omega

theorem two_codeg (hp : IsPartner G p) {v y : V} (hy : ¬ G.Adj v y) (hne : y ≠ v) :
    2 * codeg G v y ≤ G.degree y := by
  simpa using two_codeg_add hp hy hne ∅ (by simp)

theorem two_codeg_lt (hp : IsPartner G p) {v y a b : V} (hy : ¬ G.Adj v y) (hne : y ≠ v)
    (h1 : G.Adj y a) (h2 : G.Adj y b) (h3 : G.Adj a b) (ha : ¬ G.Adj v a) (hb : ¬ G.Adj v b) :
    2 * codeg G v y < G.degree y := by
  have := two_codeg_add hp hy hne {a} (by
    intro c hc
    rw [mem_singleton] at hc
    subst hc
    exact ⟨h1, ha, by rwa [← (hp y c h1).2 b h2 h3]⟩)
  simpa using this

theorem codeg_cover (hp : IsPartner G p) {v y : V}
    (h : ∀ u, G.Adj v u → G.Adj y u ∨ G.Adj y (p v u)) :
    G.degree v ≤ 2 * codeg G v y := by
  have h1 : #(G.neighborFinset v \ G.neighborFinset y)
      ≤ #(G.neighborFinset v ∩ G.neighborFinset y) := by
    refine card_le_card_of_injOn (p v) ?_ ?_
    · intro u hu
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, SimpleGraph.mem_neighborFinset] at hu
      simp only [coe_inter, Set.mem_inter_iff, mem_coe, SimpleGraph.mem_neighborFinset]
      exact ⟨(hp v u hu.1).1.1, (h u hu.1).resolve_left hu.2⟩
    · intro u hu w hw e
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe, SimpleGraph.mem_neighborFinset] at hu hw
      rw [← partner_partner hp hu.1, ← partner_partner hp hw.1, e]
  have h2 := card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset y)
  simp only [SimpleGraph.card_neighborFinset_eq_degree] at h2
  unfold codeg
  omega

theorem exists_off (hp : IsPartner G p) {v y : V} (h : 2 * codeg G v y < G.degree y) :
    ∃ a, G.Adj y a ∧ ¬ G.Adj v a ∧ ¬ G.Adj v (p y a) := by
  by_contra hc
  push Not at hc
  have := codeg_cover hp (v := y) (y := v) (fun u hu => by
    by_cases c : G.Adj v u
    · exact Or.inl c
    · exact Or.inr (hc u hu c))
  rw [codeg_comm] at this
  omega

theorem pick {a b c d e f : Prop} (h1 : ¬ (a ∧ b)) (h2 : ¬ (a ∧ c)) (h3 : ¬ (b ∧ c))
    (h4 : ¬ (d ∧ e)) (h5 : ¬ (d ∧ f)) (h6 : ¬ (e ∧ f)) :
    (¬ a ∧ ¬ d) ∨ (¬ b ∧ ¬ e) ∨ (¬ c ∧ ¬ f) := by
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> by_cases e <;> simp_all

theorem far_triangle (hp : IsPartner G p) (hV : Fintype.card V = 28)
    (hS : ∑ x, G.degree x = 276) {v : V} (hv : G.degree v = 10)
    (hn : ∀ u, G.Adj v u → G.degree u = 10) :
    ∃ a b c, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ ¬ G.Adj v a ∧ ¬ G.Adj v b ∧ ¬ G.Adj v c ∧
      ∀ y, G.degree y < 10 → y = a ∨ y = b ∨ y = c := by
  have hs : ∑ u ∈ G.neighborFinset v, G.degree u = 100 := by
    rw [sum_congr rfl (g := fun _ => 10) (fun u hu => hn u (by simpa using hu))]
    simp [hv]
  have h1 := sum_split (G := G) (fun y => G.degree y) v
  have h2 := sum_codeg hp v
  obtain ⟨y, hy, hlt⟩ : ∃ y ∈ outer G v, 2 * codeg G v y < G.degree y := by
    by_contra hc
    push Not at hc
    have := sum_le_sum hc
    rw [← mul_sum] at this
    omega
  rw [mem_outer] at hy
  obtain ⟨b, hb, hvb, hvc⟩ := exists_off hp hlt
  have q := hp y b hb
  refine ⟨y, b, p y b, hb, q.1.1, q.1.2, hy.2, hvb, hvc, ?_⟩
  generalize p y b = c at q hvc
  obtain ⟨⟨hc, hbc⟩, -⟩ := q
  have two : ∀ {i j k w : V}, G.Adj i j → G.Adj i k → G.Adj j k → G.Adj v w → ¬ G.Adj v k →
      ¬ (G.Adj w i ∧ G.Adj w j) := by
    rintro i j k w h1 h2 h3 h4 h5 ⟨h6, h7⟩
    rw [(hp i j h1).2 k h2 h3, ← (hp i j h1).2 w h6.symm h7.symm] at h5
    exact h5 h4
  intro z hz
  by_contra hne
  push Not at hne
  have hvz : ¬ G.Adj v z := fun h => by have := hn z h; omega
  have hzv : z ≠ v := by rintro rfl; omega
  have := codeg_cover hp (v := v) (y := z) (fun u hu => by
    by_contra hno
    push Not at hno
    have r := hp v u hu
    have t1 := fun w (hw : G.Adj v w) => two hb hc hbc hw hvc
    have t2 := fun w (hw : G.Adj v w) => two hc hb hbc.symm hw hvb
    have t3 := fun w (hw : G.Adj v w) => two hbc hb.symm hc.symm hw hy.2
    obtain ⟨m, hm, hvm, h3, h4⟩ : ∃ m, m ≠ z ∧ ¬ G.Adj v m ∧ ¬ G.Adj u m ∧ ¬ G.Adj (p v u) m := by
      rcases pick (t1 u hu) (t2 u hu) (t3 u hu) (t1 _ r.1.1) (t2 _ r.1.1) (t3 _ r.1.1) with
        m | m | m
      · exact ⟨y, hne.1.symm, hy.2, m⟩
      · exact ⟨b, hne.2.1.symm, hvb, m⟩
      · exact ⟨c, hne.2.2.symm, hvc, m⟩
    have hU := triangle_union hp hu r.1.1 r.1.2
    rw [hv, hn u hu, hn _ r.1.1] at hU
    have hd : Disjoint (G.neighborFinset v ∪ G.neighborFinset u ∪ G.neighborFinset (p v u))
        {m, z} := by
      rw [disjoint_right]
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      simp only [mem_union, SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | rfl
      · rintro ((h | h) | h)
        exacts [hvm h, h3 h, h4 h]
      · rintro ((h | h) | h)
        exacts [hvz h, hno.1 h.symm, hno.2 h.symm]
    have := card_le_univ
      ((G.neighborFinset v ∪ G.neighborFinset u ∪ G.neighborFinset (p v u)) ∪ {m, z})
    rw [card_union_of_disjoint hd, card_pair hm] at this
    omega)
  have h3 := two_codeg hp hvz hzv
  omega

theorem degree_le (hp : IsPartner G p) (hV : Fintype.card V = 28)
    (hS : ∑ x, G.degree x = 276) (x : V) : G.degree x ≤ 10 := by
  by_contra hx
  have hsq := sum_sq_degree hp hV
  have h1 := sum_split (G := G) (fun y => G.degree y) x
  have h2 := sum_codeg hp x
  have h3 : ∑ y ∈ outer G x, 2 * codeg G x y ≤ ∑ y ∈ outer G x, G.degree y :=
    sum_le_sum fun y hy => two_codeg hp (mem_outer.1 hy).2 (mem_outer.1 hy).1
  rw [← mul_sum] at h3
  set E : V → ℤ := fun y => 10 - (G.degree y : ℤ) with hE
  have e1 : ∑ y, E y = 4 := by
    simp only [hE, sum_sub_distrib, sum_const, card_univ, hV]
    have : ∑ y, (G.degree y : ℤ) = 276 := by exact_mod_cast hS
    rw [this]; norm_num
  have e2 : ∑ y, E y * E y ≤ 40 := by
    have a : ∀ y, E y * E y = 100 - 20 * (G.degree y : ℤ) + ((G.degree y * G.degree y : ℕ) : ℤ) := by
      intro y; simp only [hE]; push_cast; ring
    simp only [a, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, hS]
    simp only [sum_const, card_univ, hV]
    have : ((∑ y, G.degree y * G.degree y : ℕ) : ℤ) ≤ (10 * 276 : ℕ) := by
      rw [← hS]; exact_mod_cast hsq
    push_cast at this ⊢
    norm_num
    linarith
  have e3 : ∑ y ∈ G.neighborFinset x, E y
      = 10 * G.degree x - ((∑ y ∈ G.neighborFinset x, G.degree y : ℕ) : ℤ) := by
    simp only [hE, sum_sub_distrib, sum_const, SimpleGraph.card_neighborFinset_eq_degree]
    push_cast; ring
  have pos : ∀ y, 2 * E y ≤ E y * E y ∧ -2 * E y ≤ E y * E y := by
    intro y
    obtain ⟨k, hk⟩ := even_degree hp y
    have : E y = 2 * (5 - k) := by simp only [hE, hk]; push_cast; ring
    rw [this]
    generalize (5 - (k : ℤ)) = j
    constructor
    · rcases le_or_gt j 0 with h | h <;> nlinarith
    · rcases le_or_gt 0 j with h | h <;> nlinarith
  have s1 := sum_split (G := G) E x
  have s2 := sum_split (G := G) (fun y => E y * E y) x
  have s3 : ∑ y ∈ G.neighborFinset x, 2 * E y ≤ ∑ y ∈ G.neighborFinset x, E y * E y :=
    sum_le_sum fun y _ => (pos y).1
  have s4 : ∑ y ∈ outer G x, -2 * E y ≤ ∑ y ∈ outer G x, E y * E y :=
    sum_le_sum fun y _ => (pos y).2
  rw [← mul_sum] at s3 s4
  have s5 := (pos x).2
  obtain ⟨k, hk⟩ := even_degree hp x
  omega

theorem no_276 (hp : IsPartner G p) (hV : Fintype.card V = 28)
    (hS : ∑ x, G.degree x = 276) : False := by
  have hle := degree_le hp hV hS
  have hdef : ∑ x, (10 - G.degree x) = 4 := by
    have : ∑ x, (10 - G.degree x) + ∑ x, G.degree x = 280 := by
      rw [← sum_add_distrib, sum_congr rfl (g := fun _ => 10) (fun x _ => by have := hle x; omega)]
      simp [hV]
    omega
  have hsub : ∀ s : Finset V, ∑ x ∈ s, (10 - G.degree x) ≤ 4 := fun s => by
    rw [← hdef]; exact sum_le_sum_of_subset (subset_univ s)
  have ev := even_degree hp
  obtain ⟨x, hx⟩ : ∃ x, G.degree x < 10 := by
    by_contra hc
    push Not at hc
    rw [sum_eq_zero (fun x _ => by have := hc x; omega)] at hdef
    omega
  by_cases hy : ∃ y, y ≠ x ∧ G.degree y < 10
  · obtain ⟨y, hyx, hy⟩ := hy
    have hoth : ∀ z, z ≠ x → z ≠ y → G.degree z = 10 := by
      intro z h1 h2
      have := hsub {x, y, z}
      rw [sum_insert (by simp [hyx.symm, h1.symm]), sum_pair h2.symm] at this
      obtain ⟨i, hi⟩ := ev x
      obtain ⟨j, hj⟩ := ev y
      obtain ⟨k, hk⟩ := ev z
      have := hle z
      omega
    have good : ∀ v, v ≠ x → v ≠ y → ¬ G.Adj v x → ¬ G.Adj v y → G.degree v = 10 ∧
        ∀ u, G.Adj v u → G.degree u = 10 := by
      intro v h1 h2 h3 h4
      refine ⟨hoth v h1 h2, fun u hu => hoth u ?_ ?_⟩ <;> rintro rfl <;> contradiction
    obtain ⟨v, hv⟩ : ∃ v, v ∉ ({x, y} ∪ G.neighborFinset x ∪ G.neighborFinset y : Finset V) := by
      by_contra hc
      push Not at hc
      have h1 := card_le_card (fun v _ => hc v : univ ⊆ _)
      have h2 := card_union_le ({x, y} ∪ G.neighborFinset x) (G.neighborFinset y)
      have h3 := card_union_le {x, y} (G.neighborFinset x)
      have h4 := card_le_two (a := x) (b := y)
      simp only [SimpleGraph.card_neighborFinset_eq_degree, card_univ, hV] at h1 h2 h3
      omega
    simp only [mem_union, mem_insert, mem_singleton, SimpleGraph.mem_neighborFinset, not_or] at hv
    obtain ⟨g1, g2⟩ := good v hv.1.1.1 hv.1.1.2 (fun h => hv.1.2 h.symm) (fun h => hv.2 h.symm)
    have hxy : G.Adj x y := by
      obtain ⟨a, b, c, h1, h2, h3, -, -, -, h⟩ := far_triangle hp hV hS g1 g2
      rcases h x hx with rfl | rfl | rfl <;> rcases h y hy with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hyx
        | assumption
        | (apply SimpleGraph.Adj.symm; assumption)
    obtain ⟨⟨hxz, hyz⟩, hz⟩ := hp x y hxy
    generalize p x y = z at hxz hyz hz
    obtain ⟨w, hw, hw'⟩ : ∃ w ∈ G.neighborFinset z, w ∉ ({x, y} : Finset V) := by
      by_contra hc
      push Not at hc
      have h1 := card_le_card (fun v hv => hc v hv : G.neighborFinset z ⊆ _)
      have h4 := card_le_two (a := x) (b := y)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hoth z hxz.ne' hyz.ne'] at h1
      omega
    simp only [mem_insert, mem_singleton, not_or, SimpleGraph.mem_neighborFinset] at hw hw'
    obtain ⟨g1, g2⟩ := good w hw'.1 hw'.2
      (fun h => hw'.2 (((hp x z hxz).2 w h.symm hw).trans ((hp x z hxz).2 y hxy hyz.symm).symm))
      (fun h => hw'.1 (((hp y z hyz).2 w h.symm hw).trans
        ((hp y z hyz).2 x hxy.symm hxz.symm).symm))
    obtain ⟨a, b, c, h1, h2, h3, ha, hb, hc, h⟩ := far_triangle hp hV hS g1 g2
    have key : ∀ k, G.Adj x k → G.Adj y k → G.Adj w k := fun k i j => by
      rw [hz k i j]; exact hw.symm
    rcases h x hx with rfl | rfl | rfl <;> rcases h y hy with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hyx
      | exact ha (key _ (by first | assumption | (apply SimpleGraph.Adj.symm; assumption))
          (by first | assumption | (apply SimpleGraph.Adj.symm; assumption)))
      | exact hb (key _ (by first | assumption | (apply SimpleGraph.Adj.symm; assumption))
          (by first | assumption | (apply SimpleGraph.Adj.symm; assumption)))
      | exact hc (key _ (by first | assumption | (apply SimpleGraph.Adj.symm; assumption))
          (by first | assumption | (apply SimpleGraph.Adj.symm; assumption)))
  · push Not at hy
    have hoth : ∀ z, z ≠ x → G.degree z = 10 := fun z hz => le_antisymm (hle z) (hy z hz)
    have hx6 : G.degree x = 6 := by
      rw [sum_eq_single x (fun z _ hz => by rw [hoth z hz, Nat.sub_self]) (by simp)] at hdef
      omega
    have h1 : ∀ v ∈ outer G x, codeg G x v ≤ 2 := by
      intro v hv
      rw [mem_outer] at hv
      have g2 : ∀ u, G.Adj v u → G.degree u = 10 := fun u hu => hoth u (by
        rintro rfl; exact hv.2 hu.symm)
      obtain ⟨a, b, c, h1, h2, h3, ha, hb, hc, h⟩ := far_triangle hp hV hS (hoth v hv.1) g2
      have hvx : ¬ G.Adj v x := fun h => hv.2 h.symm
      have : 2 * codeg G v x < G.degree x := by
        rcases h x hx with rfl | rfl | rfl
        · exact two_codeg_lt hp hvx hv.1.symm h1 h2 h3 hb hc
        · exact two_codeg_lt hp hvx hv.1.symm h1.symm h3 h2 ha hc
        · exact two_codeg_lt hp hvx hv.1.symm h2.symm h3.symm h1 ha hb
      rw [codeg_comm]
      omega
    have h2 := sum_le_sum h1
    have h3 := sum_codeg hp x
    have h4 := card_outer (G := G) x
    rw [sum_congr rfl (g := fun _ => 10) (fun u hu => hoth u (by
      rintro rfl; simp at hu))] at h3
    simp only [sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul] at h2 h3
    omega

theorem locallyLinear (h : ∀ u v, G.Adj u v → ∃! w, G.Adj u w ∧ G.Adj v w) :
    G.LocallyLinear := by
  constructor
  · rw [SimpleGraph.edgeDisjointTriangles_iff_mem_sym2_subsingleton]
    intro e
    induction e with | _ a b
    intro hab s hs t ht
    rw [Sym2.mk_isDiag_iff] at hab
    have key : ∀ s : Finset V, G.IsNClique 3 s → a ∈ s → b ∈ s →
        ∃ c, G.Adj a c ∧ G.Adj b c ∧ G.Adj a b ∧ s = {a, b, c} := by
      intro s hs ha hb
      have hadj := hs.isClique ha hb hab
      have h1 : #((s.erase a).erase b) = 1 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hab, hb⟩), card_erase_of_mem ha, hs.card_eq]
      obtain ⟨c, hc⟩ := card_eq_one.1 h1
      have hc' : c ∈ (s.erase a).erase b := by rw [hc]; simp
      simp only [mem_erase] at hc'
      refine ⟨c, hs.isClique ha hc'.2.2 (Ne.symm hc'.2.1), hs.isClique hb hc'.2.2 (Ne.symm hc'.1),
        hadj, ?_⟩
      rw [← hc, insert_erase (mem_erase.2 ⟨Ne.symm hab, hb⟩), insert_erase ha]
    simp only [Set.mem_ofPred_eq, SimpleGraph.mem_cliqueSet_iff, mk_mem_sym2_iff] at hs ht
    obtain ⟨c, h1, h2, h3, rfl⟩ := key s hs.1 hs.2.1 hs.2.2
    obtain ⟨d, h4, h5, -, rfl⟩ := key t ht.1 ht.2.1 ht.2.2
    rw [(h a b h3).unique ⟨h1, h2⟩ ⟨h4, h5⟩]
  · intro x y a
    obtain ⟨w, ⟨h1, h2⟩, -⟩ := h x y a
    exact ⟨{x, y, w}, SimpleGraph.is3Clique_triple_iff.2 ⟨a, h1, h2⟩, by simp, by simp⟩

theorem unique_of_locallyLinear (h : G.LocallyLinear) (u v : V) (a : G.Adj u v) :
    ∃! w, G.Adj u w ∧ G.Adj v w := by
  have hs := SimpleGraph.edgeDisjointTriangles_iff_mem_sym2_subsingleton.1 h.1
    (mt Sym2.mk_isDiag_iff.1 a.ne)
  obtain ⟨s, h1, h2, h3⟩ := h.2 a
  obtain ⟨w, hw, hw'⟩ : ∃ w ∈ s, w ∉ ({u, v} : Finset V) := by
    refine exists_mem_notMem_of_card_lt_card ?_
    rw [h1.card_eq]
    exact (card_le_two).trans_lt (by norm_num)
  simp only [mem_insert, mem_singleton, not_or] at hw'
  have h4 : G.Adj u w := h1.isClique h2 hw (Ne.symm hw'.1)
  have h5 : G.Adj v w := h1.isClique h3 hw (Ne.symm hw'.2)
  refine ⟨w, ⟨h4, h5⟩, fun z ⟨h6, h7⟩ => ?_⟩
  have e : ({u, v, z} : Finset V) = {u, v, w} := hs
    ⟨SimpleGraph.is3Clique_triple_iff.2 ⟨a, h6, h7⟩, by simp⟩
    ⟨SimpleGraph.is3Clique_triple_iff.2 ⟨a, h4, h5⟩, by simp⟩
  have hz : z ∈ ({u, v, w} : Finset V) := by rw [← e]; simp
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact absurd h6 (G.irrefl)
  · exact absurd h7 (G.irrefl)
  · rfl

theorem sum_degree_eq (h : ∀ u v, G.Adj u v → ∃! w, G.Adj u w ∧ G.Adj v w) :
    ∑ x, G.degree x = 6 * {s : Finset V | G.IsNClique 3 s}.ncard := by
  have h1 := (locallyLinear h).card_edgeFinset
  have h2 := G.sum_degrees_eq_twice_card_edges
  have h3 : {s : Finset V | G.IsNClique 3 s}.ncard = #(G.cliqueFinset 3) := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_cliqueFinset]; rfl
  omega

theorem upper (hV : Fintype.card V = 28)
    (h : ∀ u v, G.Adj u v → ∃! w, G.Adj u w ∧ G.Adj v w) :
    {s : Finset V | G.IsNClique 3 s}.ncard ≤ 45 := by
  obtain ⟨p, hp⟩ := exists_partner h
  have h1 := sum_degree_eq h
  have h2 := sum_sq_degree hp hV
  have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun x => G.degree x)
  simp only [card_univ, hV, sq] at h3
  have h4 : ¬ ∑ x, G.degree x = 276 := no_276 hp hV
  by_contra hc
  have h5 : ∑ x, G.degree x ≤ 280 := by
    by_contra h6
    push Not at h6
    nlinarith
  omega

end Upper

section Lower

def masks : List ℕ :=
  [130944, 1974080, 14823104, 52710848, 88640448, 110168000, 127038, 1970237, 14819387, 52707383,
   88637487, 110166047, 132120771, 119275845, 81396297, 45483089, 23988321, 117555590, 79798922,
   44131474, 23128226, 68784908, 34952468, 17619236, 9647640, 4897320, 2522160, 0]

def adj (u v : Fin 28) : Bool := (masks.getD u.val 0).testBit v.val

def gq : SimpleGraph (Fin 28) where
  Adj u v := adj u v = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel gq.Adj := fun u v => inferInstanceAs (Decidable (adj u v = true))

theorem gq_partner : ∀ u v : Fin 28, adj u v = true →
    ∃ w, (adj u w = true ∧ adj v w = true) ∧ ∀ y, (adj u y = true ∧ adj v y = true) → y = w := by
  decide +kernel

theorem gq_unique (u v : Fin 28) (h : gq.Adj u v) : ∃! w, gq.Adj u w ∧ gq.Adj v w :=
  gq_partner u v h

theorem gq_degree_sum : ∑ x, gq.degree x = 270 := by
  decide +kernel

theorem gq_count : {s : Finset (Fin 28) | gq.IsNClique 3 s}.ncard = 45 := by
  have h1 := sum_degree_eq gq_unique
  rw [gq_degree_sum] at h1
  omega

end Lower

theorem everyEdge_iff_locallyLinear (G : SimpleGraph (Fin 28)) :
    EveryEdgeInUniqueTriangle G ↔ G.LocallyLinear := by
  classical
  exact ⟨locallyLinear, unique_of_locallyLinear⟩

theorem max_triangles_28 :
    IsGreatest {t | ∃ G : SimpleGraph (Fin 28), EveryEdgeInUniqueTriangle G ∧ triangleCount G = t}
      45 := by
  constructor
  · exact ⟨gq, gq_unique, gq_count⟩
  · rintro t ⟨G, h, rfl⟩
    classical
    exact upper (by simp) h

end T28

#print axioms T28.max_triangles_28
