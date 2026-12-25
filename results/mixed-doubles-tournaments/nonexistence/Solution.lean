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

def swap : Game → Game | (a, b, c, d) => (c, d, a, b)

structure H (n k : Nat) (Q : Game → Prop) : Prop where
  sw : ∀ {g}, Q g → Q (swap g)
  bd : ∀ {a b c d}, Q (a, b, c, d) → a < n ∧ b < n ∧ c < n ∧ d < n
  ne : ∀ {a b c d}, Q (a, b, c, d) → a ≠ c ∧ b ≠ d
  ns : ∀ {a b c d}, Q (a, b, c, d) → ¬(a = b ∧ a < k) ∧ ¬(a = d ∧ a < k)
  p : ∀ {a b}, a < n → b < n → ¬(a = b ∧ a < k) → ∃ c d, Q (a, b, c, d)
  o : ∀ {a d}, a < n → d < n → ¬(a = d ∧ a < k) → ∃ b c, Q (a, b, c, d)
  m : ∀ {a c}, a < n → c < n → a ≠ c → ∃ b d, Q (a, b, c, d)
  w : ∀ {b d}, b < n → d < n → b ≠ d → ∃ a c, Q (a, b, c, d)
  pu : ∀ {a b c d c' d'}, Q (a, b, c, d) → Q (a, b, c', d') → c = c' ∧ d = d'
  ou : ∀ {a b c d b' c'}, Q (a, b, c, d) → Q (a, b', c', d) → b = b' ∧ c = c'
  mu : ∀ {a b c d b' d'}, a < k ∨ c < k → Q (a, b, c, d) → Q (a, b', c, d') → b = b' ∧ d = d'
  wu : ∀ {a b c d a' c'}, b < k ∨ d < k → Q (a, b, c, d) → Q (a', b, c', d) → a = a' ∧ c = c'

theorem uniq {f : Game → List (Nat × Nat)} {x : Nat × Nat} : ∀ {G : List Game},
    (G.flatMap f).count x ≤ 1 → ∀ {g g'}, g ∈ G → g' ∈ G → x ∈ f g → x ∈ f g' → g = g'
  | [], _, _, _, hg, _, _, _ => nomatch hg
  | e :: t, hc, g, g', hg, hg', hx, hx' => by
    rw [List.flatMap_cons, List.count_append] at hc
    have pos : ∀ {q}, q ∈ t → x ∈ f q → 0 < (t.flatMap f).count x := fun hq hxq =>
      List.count_pos_iff.2 (List.mem_flatMap.2 ⟨_, hq, hxq⟩)
    rcases List.mem_cons.1 hg with rfl | h1 <;> rcases List.mem_cons.1 hg' with rfl | h2
    · rfl
    · have := pos h2 hx'; have := List.count_pos_iff.2 hx; omega
    · have := pos h1 hx; have := List.count_pos_iff.2 hx'; omega
    · exact uniq (by omega) h1 h2 hx hx'

def Q0 (G : List Game) (g : Game) : Prop := g ∈ G ∨ swap g ∈ G

theorem q_uniq {f : Game → List (Nat × Nat)} {x : Nat × Nat} {G : List Game}
    (hc : (G.flatMap f).count x ≤ 1) {g g' : Game}
    (hg : Q0 G g) (hg' : Q0 G g') (h1 : x ∈ f g) (h2 : x ∈ f (swap g)) (h3 : x ∈ f g')
    (h4 : x ∈ f (swap g')) : g = g' ∨ g = swap g' := by
  have ss : ∀ q, swap (swap q) = q := fun _ => rfl
  rcases hg with hg | hg <;> rcases hg' with hg' | hg'
  · exact .inl (uniq hc hg hg' h1 h3)
  · exact .inr (uniq hc hg hg' h1 h4)
  · exact .inr (by rw [← uniq hc hg hg' h2 h3, ss])
  · exact .inl (by rw [← ss g, uniq hc hg hg' h2 h4, ss])

theorem same_count {n k : Nat} {L : List (Nat × Nat)} (h : SameSex n k L) {i j : Nat}
    (hi : i < n) (hj : j < n) (hne : i ≠ j) : 0 < L.count (i, j) := by
  by_cases hk : i < k
  · rw [h.1 i hi hk j hj (Ne.symm hne)]; exact Nat.one_pos
  · obtain ⟨r, _, _, _, h2, h1⟩ := h.2 i hi (Nat.le_of_not_lt hk)
    by_cases hr : j = r
    · subst hr; rw [h2]; exact Nat.two_pos
    · rw [h1 j hj (Ne.symm hne) hr]; exact Nat.one_pos

theorem H.of {n k : Nat} {G : List Game} (h : IsCMDRR n k G) : H n k (Q0 G) := by
  obtain ⟨_, hv, hp, ho, hm, hw⟩ := h
  have bd : ∀ {a b c d}, Q0 G (a, b, c, d) → a < n ∧ b < n ∧ c < n ∧ d < n ∧ a ≠ c ∧ b ≠ d := by
    intro a b c d hq
    rcases hq with hq | hq
    · exact hv _ hq
    · have := hv _ hq; simp only [swap] at this; omega
  have mp : ∀ {a b c d}, Q0 G (a, b, c, d) → (a, b) ∈ partners G := by
    intro a b c d hq
    rcases hq with hq | hq <;> exact List.mem_flatMap.2 ⟨_, hq, by simp [swap]⟩
  have mo : ∀ {a b c d}, Q0 G (a, b, c, d) → (a, d) ∈ mixedOpponents G := by
    intro a b c d hq
    rcases hq with hq | hq <;> exact List.mem_flatMap.2 ⟨_, hq, by simp [swap]⟩
  have le1 : ∀ {L : List (Nat × Nat)}, OnceUnlessSpouses n k L → ∀ {i j}, i < n → j < n →
      L.count (i, j) ≤ 1 := by
    intro L hL i j hi hj; rw [hL i hi j hj]; split <;> omega
  constructor
  · intro g hq
    rcases hq with hq | hq
    · exact .inr hq
    · exact .inl hq
  · intro a b c d hq; have := bd hq; omega
  · intro a b c d hq; have := bd hq; omega
  · intro a b c d hq
    have hb := bd hq
    have h1 := List.count_pos_iff.2 (mp hq)
    have h2 := List.count_pos_iff.2 (mo hq)
    rw [hp a hb.1 b hb.2.1] at h1
    rw [ho a hb.1 d hb.2.2.2.1] at h2
    constructor
    · intro hs; rw [ite_eq_left hs] at h1; omega
    · intro hs; rw [ite_eq_left hs] at h2; omega
  · intro a b ha hb hs
    have h1 := hp a ha b hb
    rw [ite_eq_right hs] at h1
    have h2 := List.count_pos_iff.1 (Nat.lt_of_lt_of_eq Nat.one_pos h1.symm)
    obtain ⟨⟨a', b', c', d'⟩, hg, hx⟩ := List.mem_flatMap.1 h2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, .inl hg⟩
    · exact ⟨_, _, .inr hg⟩
  · intro a d ha hd hs
    have h1 := ho a ha d hd
    rw [ite_eq_right hs] at h1
    have h2 := List.count_pos_iff.1 (Nat.lt_of_lt_of_eq Nat.one_pos h1.symm)
    obtain ⟨⟨a', b', c', d'⟩, hg, hx⟩ := List.mem_flatMap.1 h2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, .inl hg⟩
    · exact ⟨_, _, .inr hg⟩
  · intro a c ha hc hne
    obtain ⟨⟨a', b', c', d'⟩, hg, hx⟩ := List.mem_flatMap.1 (List.count_pos_iff.1 (same_count hm ha hc hne))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, .inl hg⟩
    · exact ⟨_, _, .inr hg⟩
  · intro b d hb hd hne
    obtain ⟨⟨a', b', c', d'⟩, hg, hx⟩ := List.mem_flatMap.1 (List.count_pos_iff.1 (same_count hw hb hd hne))
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, .inl hg⟩
    · exact ⟨_, _, .inr hg⟩
  · intro a b c d c' d' h1 h2
    have hb := bd h1
    have := q_uniq (le1 hp hb.1 hb.2.1) h1 h2 (by simp) (by simp [swap]) (by simp) (by simp [swap])
    simp only [swap, Prod.mk.injEq] at this
    have := bd h2
    omega
  · intro a b c d b' c' h1 h2
    have hb := bd h1
    have := q_uniq (le1 ho hb.1 hb.2.2.2.1) h1 h2 (by simp) (by simp [swap]) (by simp) (by simp [swap])
    simp only [swap, Prod.mk.injEq] at this
    have := bd h2
    omega
  · intro a b c d b' d' hk h1 h2
    have hb := bd h1
    have hb' := bd h2
    rcases hk with hk | hk
    · have := q_uniq (Nat.le_of_eq (hm.1 a hb.1 hk c hb.2.2.1 (by omega))) h1 h2
        (by simp) (by simp [swap]) (by simp) (by simp [swap])
      simp only [swap, Prod.mk.injEq] at this
      omega
    · have := q_uniq (Nat.le_of_eq (hm.1 c hb.2.2.1 hk a hb.1 (by omega))) h1 h2
        (by simp) (by simp [swap]) (by simp) (by simp [swap])
      simp only [swap, Prod.mk.injEq] at this
      omega
  · intro a b c d a' c' hk h1 h2
    have hb := bd h1
    have hb' := bd h2
    rcases hk with hk | hk
    · have := q_uniq (Nat.le_of_eq (hw.1 b hb.2.1 hk d hb.2.2.2.1 (by omega))) h1 h2
        (by simp) (by simp [swap]) (by simp) (by simp [swap])
      simp only [swap, Prod.mk.injEq] at this
      omega
    · have := q_uniq (Nat.le_of_eq (hw.1 d hb.2.2.2.1 hk b hb.2.1 (by omega))) h1 h2
        (by simp) (by simp [swap]) (by simp) (by simp [swap])
      simp only [swap, Prod.mk.injEq] at this
      omega

def lt (a b : Nat) : Bool := Nat.ble (a + 1) b
def sp (k a b : Nat) : Bool := Nat.beq a b && lt a k

theorem lt_iff {a b : Nat} : lt a b = true ↔ a < b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

def val (k : Nat) : Game → Bool
  | (a, b, c, d) => !Nat.beq a c && !Nat.beq b d && !sp k a b && !sp k c d && !sp k a d && !sp k c b

def clash (k : Nat) : Game → Game → Bool
  | (a, b, c, d), (a', b', c', d') =>
    (Nat.beq a a' && (Nat.beq b b' || Nat.beq d d' || (Nat.beq c c' && (lt a k || lt c k)))) ||
    (Nat.beq c c' && (Nat.beq b b' || Nat.beq d d')) ||
    (Nat.beq b b' && Nat.beq d d' && (lt b k || lt d k))

def cov (t x y : Nat) : Game → Bool
  | (a, b, c, d) => match t with
    | 0 => Nat.beq a x && Nat.beq b y
    | 1 => Nat.beq a x && Nat.beq d y
    | 2 => Nat.beq a x && Nat.beq c y
    | _ => Nat.beq b x && Nat.beq d y

def mk (t x y u v : Nat) : Game := match t with
  | 0 => (x, y, u, v)
  | 1 => (x, u, v, y)
  | 2 => (x, u, y, v)
  | _ => (u, x, v, y)

def itemok (n k t x y : Nat) : Bool := lt x n && lt y n && match t with
  | 0 => !sp k x y
  | 1 => !sp k x y
  | _ => !Nat.beq x y

def opts (n k t x y : Nat) (S : List Game) : List Game :=
  ((List.range n).flatMap fun u => (List.range n).map fun v => mk t x y u v).filter
    fun g => val k g && S.all fun s => !clash k g s

inductive T where
  | e
  | a (rest : T)
  | k (t x y : Nat) (sub rest : T)

def geq : Game → Game → Bool
  | (a, b, c, d), (a', b', c', d') => Nat.beq a a' && Nat.beq b b' && Nat.beq c c' && Nat.beq d d'

theorem geq_iff {g s : Game} : geq g s = true ↔ g = s := by
  obtain ⟨a, b, c, d⟩ := g
  obtain ⟨a', b', c', d'⟩ := s
  simp only [geq, Bool.and_eq_true, beq_iff, Prod.mk.injEq, and_assoc]

def leq : List Game → List Game → Bool
  | [], [] => true
  | g :: l, s :: r => geq g s && leq l r
  | _, _ => false

theorem leq_eq : ∀ {l r : List Game}, leq l r = true → l = r
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | g :: l, s :: r, h => by
    rw [leq, Bool.and_eq_true] at h
    rw [geq_iff.1 h.1, leq_eq h.2]

def check (n k : Nat) (R : List (List Game)) : T → List Game → List Game → Bool
  | .e, L, _ => L.isEmpty
  | .a rest, L, S => match L with
    | [] => true
    | g :: L' => R.any (leq (g :: swap g :: S)) && check n k R rest L' S
  | .k t x y sub rest, L, S => match L with
    | [] => true
    | g :: L' => itemok n k t x y && (g :: swap g :: S).all (fun s => !cov t x y s) &&
        check n k R sub (opts n k t x y (g :: swap g :: S)) (g :: swap g :: S) && check n k R rest L' S

theorem same {n k : Nat} {Q : Game → Prop} (h : H n k Q) {g s : Game} (hg : Q g) (hs : Q s)
    (hc : clash k g s = true) : g = s := by
  obtain ⟨a, b, c, d⟩ := g
  obtain ⟨a', b', c', d'⟩ := s
  simp only [clash, Bool.or_eq_true, Bool.and_eq_true, beq_iff, lt_iff] at hc
  rcases hc with (⟨rfl, (rfl | rfl) | ⟨rfl, hk⟩⟩ | ⟨rfl, rfl | rfl⟩) | ⟨⟨rfl, rfl⟩, hk⟩
  · obtain ⟨rfl, rfl⟩ := h.pu hg hs; rfl
  · obtain ⟨rfl, rfl⟩ := h.ou hg hs; rfl
  · obtain ⟨rfl, rfl⟩ := h.mu hk hg hs; rfl
  · obtain ⟨rfl, rfl⟩ := h.ou (h.sw hg) (h.sw hs); rfl
  · obtain ⟨rfl, rfl⟩ := h.pu (h.sw hg) (h.sw hs); rfl
  · obtain ⟨rfl, rfl⟩ := h.wu hk hg hs; rfl

theorem val_ok {n k : Nat} {Q : Game → Prop} (h : H n k Q) {g : Game} (hg : Q g) : val k g = true := by
  obtain ⟨a, b, c, d⟩ := g
  have h1 := h.ne hg
  have h2 := h.ns hg
  have h3 := h.ns (h.sw hg)
  simp only [val, sp, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, beq_iff, lt_iff]
  exact ⟨⟨⟨⟨⟨h1.1, h1.2⟩, h2.1⟩, h3.1⟩, h2.2⟩, h3.2⟩

theorem cover {n k t x y : Nat} {Q : Game → Prop} (h : H n k Q) {S : List Game} (hS : ∀ s ∈ S, Q s)
    (hi : itemok n k t x y = true) (hn : S.all (fun s => !cov t x y s) = true) :
    ∃ g ∈ opts n k t x y S, Q g := by
  have key : ∃ u v, u < n ∧ v < n ∧ Q (mk t x y u v) ∧ cov t x y (mk t x y u v) = true := by
    simp only [itemok, Bool.and_eq_true, lt_iff] at hi
    obtain ⟨⟨hx, hy⟩, hi⟩ := hi
    match t, hi with
    | 0, hi =>
      simp only [sp, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, beq_iff, lt_iff] at hi
      obtain ⟨c, d, hq⟩ := h.p hx hy hi
      have := h.bd hq
      exact ⟨c, d, this.2.2.1, this.2.2.2, hq, by simp [mk, cov]⟩
    | 1, hi =>
      simp only [sp, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, beq_iff, lt_iff] at hi
      obtain ⟨b, c, hq⟩ := h.o hx hy hi
      have := h.bd hq
      exact ⟨b, c, this.2.1, this.2.2.1, hq, by simp [mk, cov]⟩
    | 2, hi =>
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, beq_iff] at hi
      obtain ⟨b, d, hq⟩ := h.m hx hy hi
      have := h.bd hq
      exact ⟨b, d, this.2.1, this.2.2.2, hq, by simp [mk, cov]⟩
    | t + 3, hi =>
      simp only [Bool.not_eq_true', ← Bool.not_eq_true, beq_iff] at hi
      obtain ⟨a, c, hq⟩ := h.w hx hy hi
      have := h.bd hq
      exact ⟨a, c, this.1, this.2.2.1, hq, by simp [mk, cov]⟩
  obtain ⟨u, v, hu, hv, hq, hc⟩ := key
  refine ⟨_, List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨u, List.mem_range.2 hu,
    List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩⟩, ?_⟩, hq⟩
  rw [Bool.and_eq_true]
  refine ⟨val_ok h hq, List.all_eq_true.2 fun s hs => ?_⟩
  cases hcl : clash k (mk t x y u v) s
  · rfl
  · have e := same h hq (hS s hs) hcl
    have := List.all_eq_true.1 hn s hs
    rw [← e, hc] at this
    exact this

theorem cons_all {n k : Nat} {Q : Game → Prop} (h : H n k Q) {g : Game} {S : List Game} (hq : Q g)
    (hS : ∀ s ∈ S, Q s) : ∀ s ∈ g :: swap g :: S, Q s := by
  intro s hs
  rcases List.mem_cons.1 hs with rfl | hs
  · exact hq
  · rcases List.mem_cons.1 hs with rfl | hs
    · exact h.sw hq
    · exact hS s hs

theorem check_sound {n k : Nat} {Q : Game → Prop} (h : H n k Q) {R : List (List Game)}
    (hR : ∀ S ∈ R, (∀ s ∈ S, Q s) → False) : ∀ (t : T) (L S : List Game),
    check n k R t L S = true → (∀ s ∈ S, Q s) → (∃ g ∈ L, Q g) → False
  | .e, L, S, hc, _, ⟨g, hg, _⟩ => by
    cases L with
    | nil => cases hg
    | cons a l => cases hc
  | .a rest, L, S, hc, hS, ⟨g, hg, hq⟩ => by
    cases L with
    | nil => cases hg
    | cons a l =>
      simp only [check, Bool.and_eq_true] at hc
      rcases List.mem_cons.1 hg with rfl | hg
      · obtain ⟨S', hS', he⟩ := List.any_eq_true.1 hc.1
        exact hR S' hS' (leq_eq he ▸ cons_all h hq hS)
      · exact check_sound h hR rest _ _ hc.2 hS ⟨g, hg, hq⟩
  | .k t x y sub rest, L, S, hc, hS, ⟨g, hg, hq⟩ => by
    cases L with
    | nil => cases hg
    | cons a l =>
      simp only [check, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨hi, hn⟩, h1⟩, h2⟩ := hc
      rcases List.mem_cons.1 hg with rfl | hg
      · have hS' := cons_all h hq hS
        exact check_sound h hR sub _ _ h1 hS' (cover h hS' hi hn)
      · exact check_sound h hR rest _ _ h2 hS ⟨g, hg, hq⟩

theorem root_sound {n k : Nat} {Q : Game → Prop} (h : H n k Q) {R : List (List Game)}
    (hR : ∀ S ∈ R, (∀ s ∈ S, Q s) → False) (i : Nat × Nat × Nat) (t : T) (S : List Game)
    (hc : (itemok n k i.1 i.2.1 i.2.2 && S.all (fun s => !cov i.1 i.2.1 i.2.2 s) &&
      check n k R t (opts n k i.1 i.2.1 i.2.2 S) S) = true) (hS : ∀ s ∈ S, Q s) : False := by
  simp only [Bool.and_eq_true] at hc
  exact check_sound h hR t _ _ hc.2 hS (cover h hS hc.1.1 hc.1.2)

structure Perm where
  s : List Nat
  si : List Nat
  t : List Nat
  ti : List Nat

def act (p : Perm) : Game → Game
  | (a, b, c, d) => (p.s.getD a 0, p.t.getD b 0, p.s.getD c 0, p.t.getD d 0)

def Good (n k : Nat) (p : Perm) : Prop := ∀ i < n,
  (p.s.getD i 0 < n ∧ p.si.getD i 0 < n ∧ p.s.getD (p.si.getD i 0) 0 = i ∧ p.si.getD (p.s.getD i 0) 0 = i) ∧
  (p.t.getD i 0 < n ∧ p.ti.getD i 0 < n ∧ p.t.getD (p.ti.getD i 0) 0 = i ∧ p.ti.getD (p.t.getD i 0) 0 = i) ∧
  (i < k → p.s.getD i 0 < k ∧ p.t.getD i 0 = p.s.getD i 0) ∧
  (k ≤ i → k ≤ p.s.getD i 0 ∧ k ≤ p.t.getD i 0)

instance (n k : Nat) (p : Perm) : Decidable (Good n k p) := by unfold Good; infer_instance

def inside (n : Nat) : Game → Prop | (a, b, c, d) => a < n ∧ b < n ∧ c < n ∧ d < n

instance (n : Nat) : (g : Game) → Decidable (inside n g)
  | (a, b, c, d) => inferInstanceAs (Decidable (a < n ∧ b < n ∧ c < n ∧ d < n))

theorem spouse {n k : Nat} {p : Perm} (hp : Good n k p) {a b : Nat} (ha : a < n) (hb : b < n) :
    (p.s.getD a 0 = p.t.getD b 0 ∧ p.s.getD a 0 < k) ↔ (a = b ∧ a < k) := by
  have h1 := hp a ha
  have h2 := hp b hb
  constructor
  · intro ⟨e, hk⟩
    have ha' : a < k := by
      rcases Nat.lt_or_ge a k with h | h
      · exact h
      · have := (h1.2.2.2 h).1; omega
    have hb' : b < k := by
      rcases Nat.lt_or_ge b k with h | h
      · exact h
      · have := (h2.2.2.2 h).2; omega
    have e' := e.trans (h2.2.2.1 hb').2
    exact ⟨by rw [← h1.1.2.2.2, e', h2.1.2.2.2], ha'⟩
  · intro ⟨e, hk⟩
    subst e
    exact ⟨(h1.2.2.1 hk).2.symm, (h1.2.2.1 hk).1⟩

theorem H.map {n k : Nat} {Q : Game → Prop} (h : H n k Q) {p : Perm} (hp : Good n k p) :
    H n k (fun g => inside n g ∧ Q (act p g)) := by
  have is : ∀ {a a'}, a < n → a' < n → p.s.getD a 0 = p.s.getD a' 0 → a = a' := by
    intro a a' ha ha' e; rw [← (hp a ha).1.2.2.2, e, (hp a' ha').1.2.2.2]
  have it : ∀ {a a'}, a < n → a' < n → p.t.getD a 0 = p.t.getD a' 0 → a = a' := by
    intro a a' ha ha' e; rw [← (hp a ha).2.1.2.2.2, e, (hp a' ha').2.1.2.2.2]
  constructor
  · intro ⟨a, b, c, d⟩ ⟨hi, hq⟩
    exact ⟨⟨hi.2.2.1, hi.2.2.2, hi.1, hi.2.1⟩, h.sw hq⟩
  · intro a b c d hq; exact hq.1
  · intro a b c d hq
    have := h.ne hq.2
    exact ⟨fun e => this.1 (by rw [e]), fun e => this.2 (by rw [e])⟩
  · intro a b c d hq
    have := h.ns hq.2
    rw [spouse hp hq.1.1 hq.1.2.1, spouse hp hq.1.1 hq.1.2.2.2] at this
    exact this
  · intro a b ha hb hs
    obtain ⟨c, d, hq⟩ := h.p (hp a ha).1.1 (hp b hb).2.1.1 (by rw [spouse hp ha hb]; exact hs)
    have hi := h.bd hq
    refine ⟨p.si.getD c 0, p.ti.getD d 0, ⟨ha, hb, (hp c hi.2.2.1).1.2.1, (hp d hi.2.2.2).2.1.2.1⟩, ?_⟩
    simp only [act]
    rw [(hp c hi.2.2.1).1.2.2.1, (hp d hi.2.2.2).2.1.2.2.1]; exact hq
  · intro a d ha hd hs
    obtain ⟨b, c, hq⟩ := h.o (hp a ha).1.1 (hp d hd).2.1.1 (by rw [spouse hp ha hd]; exact hs)
    have hi := h.bd hq
    refine ⟨p.ti.getD b 0, p.si.getD c 0, ⟨ha, (hp b hi.2.1).2.1.2.1, (hp c hi.2.2.1).1.2.1, hd⟩, ?_⟩
    simp only [act]
    rw [(hp c hi.2.2.1).1.2.2.1, (hp b hi.2.1).2.1.2.2.1]; exact hq
  · intro a c ha hc hne
    obtain ⟨b, d, hq⟩ := h.m (hp a ha).1.1 (hp c hc).1.1 (fun e => hne (is ha hc e))
    have hi := h.bd hq
    refine ⟨p.ti.getD b 0, p.ti.getD d 0, ⟨ha, (hp b hi.2.1).2.1.2.1, hc, (hp d hi.2.2.2).2.1.2.1⟩, ?_⟩
    simp only [act]
    rw [(hp b hi.2.1).2.1.2.2.1, (hp d hi.2.2.2).2.1.2.2.1]; exact hq
  · intro b d hb hd hne
    obtain ⟨a, c, hq⟩ := h.w (hp b hb).2.1.1 (hp d hd).2.1.1 (fun e => hne (it hb hd e))
    have hi := h.bd hq
    refine ⟨p.si.getD a 0, p.si.getD c 0, ⟨(hp a hi.1).1.2.1, hb, (hp c hi.2.2.1).1.2.1, hd⟩, ?_⟩
    simp only [act]
    rw [(hp a hi.1).1.2.2.1, (hp c hi.2.2.1).1.2.2.1]; exact hq
  · intro a b c d c' d' h1 h2
    have := h.pu h1.2 h2.2
    exact ⟨is h1.1.2.2.1 h2.1.2.2.1 this.1, it h1.1.2.2.2 h2.1.2.2.2 this.2⟩
  · intro a b c d b' c' h1 h2
    have := h.ou h1.2 h2.2
    exact ⟨it h1.1.2.1 h2.1.2.1 this.1, is h1.1.2.2.1 h2.1.2.2.1 this.2⟩
  · intro a b c d b' d' hk h1 h2
    have := h.mu (hk.imp (fun x => ((hp a h1.1.1).2.2.1 x).1) (fun x => ((hp c h1.1.2.2.1).2.2.1 x).1)) h1.2 h2.2
    exact ⟨it h1.1.2.1 h2.1.2.1 this.1, it h1.1.2.2.2 h2.1.2.2.2 this.2⟩
  · intro a b c d a' c' hk h1 h2
    have tk : ∀ {i}, i < n → i < k → p.t.getD i 0 < k := fun hi x => by
      have := (hp _ hi).2.2.1 x; omega
    have := h.wu (hk.imp (tk h1.1.2.1) (tk h1.1.2.2.2)) h1.2 h2.2
    exact ⟨is h1.1.1 h2.1.1 this.1, is h1.1.2.2.1 h2.1.2.2.1 this.2⟩

def moves (n k : Nat) (g0 : Game) (S : List Game) (g : Game) (p : Perm) : Bool :=
  decide (Good n k p) && (geq (act p g0) g || geq (act p g0) (swap g)) && decide (inside n g0) &&
    S.all fun s => decide (inside n s) && S.any (geq (act p s))

theorem wlog {n k : Nat} {Q : Game → Prop} (h : H n k Q) (i : Nat × Nat × Nat) (g0 : Game) (P : List Perm)
    (S : List Game) (hc : (itemok n k i.1 i.2.1 i.2.2 && S.all (fun s => !cov i.1 i.2.1 i.2.2 s) &&
      (opts n k i.1 i.2.1 i.2.2 S).all fun g => P.any (moves n k g0 S g)) = true) (hS : ∀ s ∈ S, Q s) :
    ∃ Q' : Game → Prop, H n k Q' ∧ ∀ s ∈ g0 :: swap g0 :: S, Q' s := by
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨g, hg, hq⟩ := cover h hS hc.1.1 hc.1.2
  obtain ⟨p, _, hm⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc.2 g hg)
  simp only [moves, Bool.and_eq_true, Bool.or_eq_true, geq_iff, decide_eq_true_eq] at hm
  obtain ⟨⟨⟨hp, he⟩, hin⟩, hs⟩ := hm
  have hm := h.map hp
  have h0 : inside n g0 ∧ Q (act p g0) := ⟨hin, by
    rcases he with e | e
    · rw [e]; exact hq
    · rw [e]; exact h.sw hq⟩
  refine ⟨_, hm, fun s hs' => ?_⟩
  rcases List.mem_cons.1 hs' with rfl | hs'
  · exact h0
  · rcases List.mem_cons.1 hs' with rfl | hs'
    · exact hm.sw h0
    · have h1 := List.all_eq_true.1 hs s hs'
      rw [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨s', hs2, he2⟩ := List.any_eq_true.1 h1.2
      exact ⟨h1.1, geq_iff.1 he2 ▸ hS s' hs2⟩

def t53 : T := (.k 0 1 2 (.k 0 1 4 (.k 0 1 0 (.k 1 2 0 (.k 0 2 0 (.k 0 2 4 (.k 0 3 1 (.k 0 3 4 .e .e) .e) .e) .e) .e) (.k 0 1 0 (.k 0 4 2 (.k 0 3 2 (.k 0 0 4 (.k 0 0 3 (.k 0 2 3 (.k 0 3 1 .e .e) .e) .e) .e) .e) .e) .e)) (.k 0 4 2 (.k 0 3 2 (.k 1 0 4 (.k 0 0 4 (.k 0 2 1 (.k 0 3 3 .e .e) .e) .e) .e) .e) (.k 0 1 4 (.k 0 1 0 (.k 1 2 0 (.k 0 2 0 (.k 0 2 4 (.k 0 3 2 (.k 0 3 3 .e .e) .e) .e) .e) .e) (.k 0 1 0 (.k 0 3 2 (.k 0 3 0 (.k 0 2 0 (.k 0 2 3 (.k 1 0 4 .e .e) .e) .e) .e) .e) .e)) (.k 0 3 2 (.k 0 4 2 (.k 1 0 4 (.k 0 0 4 (.k 0 2 1 (.k 0 4 3 .e .e) .e) .e) .e) .e) .e)))) (.k 0 1 2 (.k 0 1 3 (.k 0 1 0 (.k 1 2 0 (.k 0 2 0 (.k 0 2 3 (.k 0 3 1 (.k 0 3 3 .e .e) .e) .e) .e) .e) (.k 0 1 0 (.k 0 4 2 (.k 0 3 2 (.k 0 0 3 (.k 0 0 4 (.k 0 2 4 (.k 0 3 1 .e .e) .e) .e) .e) .e) .e) .e)) (.k 0 4 2 (.k 0 3 2 (.k 1 0 3 (.k 0 0 3 (.k 0 2 1 (.k 0 3 4 .e .e) .e) .e) .e) .e) (.k 0 1 3 (.k 0 1 0 (.k 1 2 0 (.k 0 2 0 (.k 0 2 3 (.k 0 3 2 (.k 0 3 4 .e .e) .e) .e) .e) .e) (.k 0 1 0 (.k 0 3 2 (.k 0 3 0 (.k 0 2 0 (.k 0 2 4 (.k 1 0 3 .e .e) .e) .e) .e) .e) .e)) (.k 0 3 2 (.k 0 4 2 (.k 1 0 3 (.k 0 0 3 (.k 0 2 1 (.k 0 4 4 .e .e) .e) .e) .e) .e) .e)))) (.k 0 0 2 (.k 0 0 4 (.k 0 0 1 (.k 1 2 1 (.k 0 2 1 (.k 0 2 4 (.k 0 3 0 (.k 0 3 4 .e .e) .e) .e) .e) .e) (.k 0 0 1 (.k 0 4 2 (.k 0 3 2 (.k 0 1 4 (.k 0 1 3 (.k 0 2 3 (.k 0 3 0 .e .e) .e) .e) .e) .e) .e) .e)) (.k 0 4 2 (.k 0 3 2 (.k 1 0 1 (.k 0 0 1 (.k 0 1 4 (.k 0 4 4 .e .e) .e) .e) .e) .e) (.k 0 0 4 (.k 0 0 1 (.k 1 2 1 (.k 0 2 1 (.k 0 2 4 (.k 0 3 2 (.k 0 3 3 .e .e) .e) .e) .e) .e) (.k 0 0 1 (.k 0 3 2 (.k 0 3 1 (.k 0 2 1 (.k 0 2 3 (.k 1 1 4 .e .e) .e) .e) .e) .e) .e)) (.k 0 3 2 (.k 0 4 2 (.k 1 0 1 (.k 0 0 1 (.k 0 1 4 (.k 0 3 4 .e .e) .e) .e) .e) .e) .e)))) (.k 2 0 2 (.k 0 0 2 (.k 0 0 4 (.k 0 1 2 (.k 0 3 2 (.k 0 1 0 (.k 0 3 0 (.k 0 3 4 .e .e) .e) .e) .e) .e) (.k 0 0 4 (.k 0 1 2 (.k 0 3 1 (.k 0 3 3 .e .e) .e) .e) .e)) (.k 0 0 2 (.k 0 0 1 (.k 1 1 2 (.k 0 1 2 (.k 0 1 3 (.k 0 3 1 (.k 0 3 4 .e .e) .e) .e) .e) .e) (.k 0 0 1 (.k 1 1 2 (.k 0 1 2 (.k 0 1 3 (.k 0 3 0 (.k 0 3 3 .e .e) .e) .e) .e) .e) .e)) (.k 0 0 1 (.k 0 0 2 .e (.k 0 0 2 .e .e)) .e))) (.k 0 0 2 (.k 0 0 3 (.k 0 0 1 (.k 1 2 1 (.k 0 2 1 (.k 0 2 3 (.k 0 3 0 (.k 0 3 3 .e .e) .e) .e) .e) .e) (.k 0 0 1 (.k 0 4 2 (.k 0 3 2 (.k 0 1 3 (.k 0 1 4 (.k 0 2 4 (.k 0 3 0 .e .e) .e) .e) .e) .e) .e) .e)) (.k 0 4 2 (.k 0 3 2 (.k 1 0 1 (.k 0 0 1 (.k 0 1 3 (.k 0 4 3 .e .e) .e) .e) .e) .e) (.k 0 0 3 (.k 0 0 1 (.k 1 2 1 (.k 0 2 1 (.k 0 2 3 (.k 0 3 2 (.k 0 3 4 .e .e) .e) .e) .e) .e) (.k 0 0 1 (.k 0 3 2 (.k 0 3 1 (.k 0 2 1 (.k 0 2 4 (.k 1 1 3 .e .e) .e) .e) .e) .e) .e)) (.k 0 3 2 (.k 0 4 2 (.k 1 0 1 (.k 0 0 1 (.k 0 1 3 (.k 0 3 3 .e .e) .e) .e) .e) .e) .e)))) (.k 2 0 2 (.k 0 0 2 (.k 0 0 3 (.k 0 1 2 (.k 0 3 2 (.k 0 1 0 (.k 0 3 0 (.k 0 3 3 .e .e) .e) .e) .e) .e) (.k 0 0 3 (.k 0 1 2 (.k 0 3 1 (.k 0 3 4 .e .e) .e) .e) .e)) (.k 0 0 2 (.k 0 0 1 (.k 1 1 2 (.k 0 1 2 (.k 0 1 4 (.k 0 3 1 (.k 0 3 3 .e .e) .e) .e) .e) .e) (.k 0 0 1 (.k 1 1 2 (.k 0 1 2 (.k 0 1 4 (.k 0 3 0 (.k 0 3 4 .e .e) .e) .e) .e) .e) .e)) (.k 0 0 1 (.k 0 0 2 .e (.k 0 0 2 .e .e)) .e))) .e))))))

def t62 : T := (.k 0 0 4 (.a (.a (.a (.a (.a (.a .e)))))) (.k 3 1 2 (.a (.a (.a (.a .e)))) (.k 3 1 2 (.a (.a (.a (.a .e)))) (.k 2 0 3 (.a (.a (.a (.a .e)))) (.k 1 0 1 (.a (.a (.a (.k 0 0 3 (.a (.a (.a (.a .e)))) .e)))) (.k 1 0 1 (.a (.a (.a (.k 0 0 3 (.a (.a (.a (.a .e)))) .e)))) (.k 2 0 3 (.a (.a (.a (.a .e)))) (.k 1 0 1 (.a (.a (.a (.k 0 0 3 (.a (.a (.a (.a .e)))) .e)))) (.k 1 0 1 (.a (.a (.a (.k 0 0 3 (.a (.a (.a (.a .e)))) .e)))) .e)))))))))

theorem r0 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 4, 2, 1), (2, 1, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 0 3 (.k 0 4 1 (.k 0 5 1 (.k 2 2 5 (.k 1 4 2 (.k 1 4 0 .e .e) (.k 0 1 0 (.k 2 2 4 .e .e) (.k 2 3 5 (.k 0 1 4 (.k 2 3 4 .e .e) .e) .e))) .e) .e) .e) (.k 0 0 3 (.k 0 4 1 (.k 0 5 1 (.k 2 2 4 (.k 1 5 2 (.k 1 5 0 .e .e) (.k 0 1 0 (.k 2 2 5 .e .e) (.k 2 3 4 (.k 0 1 4 (.k 2 3 5 .e .e) .e) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r1 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 4, 2, 5), (2, 5, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (3, 1, 4) (.k 0 0 3 (.k 0 0 5 (.k 0 2 1 (.k 2 3 4 (.k 0 2 2 (.k 0 3 5 (.k 0 1 5 (.k 0 3 3 (.k 0 3 4 (.k 0 5 0 .e .e) .e) .e) .e) (.k 0 3 5 (.k 0 3 3 .e .e) .e)) (.k 2 1 4 (.k 1 5 0 (.k 0 1 4 (.k 1 3 3 .e .e) .e) .e) (.k 1 4 0 (.k 0 4 0 (.k 0 5 0 (.k 1 3 4 .e .e) (.k 0 2 2 (.k 1 5 3 (.k 0 1 2 (.k 0 1 5 (.k 0 1 4 .e .e) .e) .e) .e) .e)) (.k 0 3 3 (.k 0 1 0 (.k 0 1 5 .e .e) .e) .e)) .e))) .e) .e) (.k 0 0 5 (.k 0 2 1 (.k 2 1 4 (.k 0 2 3 (.k 2 1 2 .e .e) (.k 0 4 3 (.k 0 2 3 (.k 0 5 0 (.k 2 1 2 .e .e) .e) .e) (.k 2 1 2 (.k 0 2 3 (.k 0 4 0 .e .e) .e) .e))) .e) .e) .e)) (.k 0 0 3 (.k 0 0 5 (.k 0 2 1 (.k 2 1 5 (.k 0 2 3 (.k 2 1 2 .e .e) (.k 0 4 0 (.k 2 1 2 .e .e) (.k 2 1 2 (.k 0 2 3 (.k 0 5 0 .e .e) .e) .e))) .e) .e) (.k 0 0 5 (.k 0 2 1 (.k 2 3 5 (.k 0 2 2 (.k 0 3 5 (.k 0 3 3 .e .e) (.k 0 3 5 (.k 0 1 5 (.k 0 3 3 (.k 0 3 4 (.k 0 4 0 .e .e) .e) .e) .e) .e)) (.k 2 1 5 (.k 1 4 0 (.k 0 1 4 (.k 1 3 3 .e .e) .e) .e) (.k 1 5 0 (.k 0 5 0 (.k 0 4 0 (.k 1 3 4 .e .e) (.k 0 2 2 (.k 1 4 3 (.k 0 1 2 (.k 0 1 5 (.k 0 1 4 .e .e) .e) .e) .e) .e)) (.k 0 3 3 (.k 0 1 0 (.k 0 1 5 .e .e) .e) .e)) .e))) .e) .e) .e)) .e)) _ (by decide +kernel)

theorem r2 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 4, 4, 1), (4, 1, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 0 3 (.k 0 5 1 (.k 0 2 1 (.k 2 3 5 (.k 0 2 2 (.k 0 3 4 (.k 0 3 3 .e .e) (.k 0 3 4 (.k 0 1 4 (.k 0 3 3 (.k 0 3 5 (.k 0 4 0 .e .e) .e) .e) .e) .e)) (.k 2 1 5 (.k 1 4 0 (.k 0 1 4 (.k 0 2 2 .e .e) .e) .e) (.k 1 5 0 (.k 0 5 0 (.k 0 4 0 (.k 1 3 5 .e .e) (.k 0 2 2 (.k 1 4 3 (.k 0 1 2 (.k 0 1 4 (.k 0 1 5 .e .e) .e) .e) .e) .e)) (.k 0 3 3 (.k 0 1 0 (.k 0 1 4 .e .e) .e) .e)) .e))) .e) .e) .e) (.k 0 0 3 (.k 0 5 1 (.k 0 2 1 (.k 3 2 5 (.k 0 1 5 (.k 0 4 5 (.k 0 4 2 (.k 0 2 2 (.k 0 1 4 (.k 0 3 4 .e .e) .e) .e) .e) (.k 0 3 3 (.k 3 0 5 .e .e) .e)) (.k 3 0 5 (.k 1 1 4 (.k 0 1 4 (.k 0 4 0 .e .e) .e) .e) (.k 1 1 5 (.k 0 1 5 (.k 0 1 4 (.k 1 3 4 .e .e) (.k 0 3 3 (.k 1 2 4 (.k 0 1 2 (.k 0 2 2 .e .e) .e) .e) .e)) (.k 0 2 2 (.k 0 1 0 (.k 0 4 0 .e .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r3 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 4, 4, 5), (4, 5, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 4, 1) (.k 0 0 3 (.k 0 0 5 (.k 0 2 1 (.k 3 2 4 (.k 0 1 4 (.k 0 5 4 (.k 0 5 2 (.k 0 2 2 (.k 0 1 5 (.k 0 3 5 .e .e) .e) .e) .e) (.k 0 3 3 (.k 3 0 4 .e .e) .e)) (.k 3 0 4 (.k 1 1 5 (.k 0 1 5 (.k 0 4 2 .e .e) .e) .e) (.k 1 1 4 (.k 0 1 4 (.k 0 1 5 (.k 1 3 5 .e .e) (.k 0 3 3 (.k 1 2 5 (.k 0 1 2 (.k 0 2 2 .e .e) .e) .e) .e)) (.k 0 2 2 (.k 0 1 0 (.k 0 5 0 .e .e) .e) .e)) .e))) .e) .e) (.k 0 0 5 (.k 0 5 1 (.k 2 2 5 (.k 1 4 2 (.k 1 4 0 .e .e) (.k 0 1 0 (.k 2 2 4 .e .e) (.k 2 3 5 (.k 0 1 5 (.k 2 3 4 .e .e) .e) .e))) .e) .e) .e)) (.k 0 0 5 (.k 0 0 3 (.k 0 2 1 (.k 2 1 4 (.k 0 2 3 (.k 2 1 2 .e .e) (.k 0 4 3 (.k 0 2 3 (.k 0 5 0 (.k 2 1 2 .e .e) .e) .e) (.k 2 1 2 (.k 0 2 3 (.k 0 4 0 .e .e) .e) .e))) .e) .e) (.k 0 0 3 (.k 0 5 1 (.k 2 1 4 (.k 0 5 3 (.k 0 5 0 .e .e) (.k 1 5 2 (.k 1 5 0 .e .e) (.k 2 1 5 .e .e))) .e) .e) .e)) .e)) _ (by decide +kernel)

theorem r4 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 4, 5, 1), (5, 1, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 0 3 (.k 0 4 1 (.k 0 2 1 (.k 2 3 4 (.k 0 2 2 (.k 0 3 4 (.k 0 1 4 (.k 0 3 3 (.k 0 3 5 (.k 0 5 0 .e .e) .e) .e) .e) (.k 0 3 4 (.k 0 3 3 .e .e) .e)) (.k 2 1 4 (.k 1 5 0 (.k 0 1 4 (.k 0 2 2 .e .e) .e) .e) (.k 1 4 0 (.k 0 4 0 (.k 0 5 0 (.k 1 3 5 .e .e) (.k 0 2 2 (.k 1 5 3 (.k 0 1 2 (.k 0 1 4 (.k 0 1 5 .e .e) .e) .e) .e) .e)) (.k 0 3 3 (.k 0 1 0 (.k 0 1 4 .e .e) .e) .e)) .e))) .e) .e) .e) (.k 0 0 3 (.k 0 4 1 (.k 0 2 1 (.k 3 2 5 (.k 0 1 5 (.k 0 5 5 (.k 0 5 2 (.k 0 2 2 (.k 0 1 4 (.k 0 3 4 .e .e) .e) .e) .e) (.k 0 3 3 (.k 3 0 5 .e .e) .e)) (.k 3 0 5 (.k 1 1 4 (.k 0 1 4 (.k 0 4 2 .e .e) .e) .e) (.k 1 1 5 (.k 0 1 5 (.k 0 1 4 (.k 1 3 4 .e .e) (.k 0 3 3 (.k 1 2 4 (.k 0 1 2 (.k 0 2 2 .e .e) .e) .e) .e)) (.k 0 2 2 (.k 0 1 0 (.k 0 5 0 .e .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r5 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 4, 5, 5), (5, 5, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 5, 1) (.k 0 0 3 (.k 0 0 5 (.k 0 2 1 (.k 3 2 4 (.k 0 1 4 (.k 0 4 4 (.k 0 4 2 (.k 0 2 2 (.k 0 1 5 (.k 0 3 5 .e .e) .e) .e) .e) (.k 0 3 3 (.k 3 0 4 .e .e) .e)) (.k 3 0 4 (.k 1 1 5 (.k 0 1 5 (.k 0 4 0 .e .e) .e) .e) (.k 1 1 4 (.k 0 1 4 (.k 0 1 5 (.k 1 3 5 .e .e) (.k 0 3 3 (.k 1 2 5 (.k 0 1 2 (.k 0 2 2 .e .e) .e) .e) .e)) (.k 0 2 2 (.k 0 1 0 (.k 0 4 0 .e .e) .e) .e)) .e))) .e) .e) (.k 0 0 5 (.k 0 4 1 (.k 2 2 4 (.k 1 5 2 (.k 1 5 0 .e .e) (.k 0 1 0 (.k 2 2 5 .e .e) (.k 2 3 4 (.k 0 1 5 (.k 2 3 5 .e .e) .e) .e))) .e) .e) .e)) (.k 0 0 5 (.k 0 0 3 (.k 0 2 1 (.k 2 1 5 (.k 0 2 3 (.k 2 1 2 .e .e) (.k 0 4 0 (.k 2 1 2 .e .e) (.k 2 1 2 (.k 0 2 3 (.k 0 5 0 .e .e) .e) .e))) .e) .e) (.k 0 0 3 (.k 0 4 1 (.k 2 1 4 (.k 0 5 3 (.k 0 5 0 .e .e) (.k 1 5 2 (.k 1 5 0 .e .e) (.k 2 1 5 .e .e))) .e) .e) .e)) .e)) _ (by decide +kernel)

theorem r6 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(2, 1, 4, 2), (4, 2, 2, 1), (0, 1, 3, 4), (3, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 5, 1) (.k 0 0 5 (.k 0 0 4 (.k 0 4 1 (.k 0 3 2 (.k 2 1 4 (.k 3 2 4 .e .e) (.k 2 1 4 (.k 0 2 3 .e .e) (.k 0 4 3 (.k 0 2 3 (.k 2 1 2 .e .e) (.k 3 2 4 .e .e)) (.k 2 3 4 (.k 1 5 0 (.k 2 1 4 .e .e) .e) .e)))) .e) .e) .e) (.k 0 4 1 (.k 2 0 4 (.k 0 0 3 (.k 3 2 5 (.k 3 0 2 (.k 1 1 0 (.k 0 2 4 (.k 0 1 0 (.k 1 3 3 .e .e) .e) .e) .e) (.k 0 3 2 (.k 3 2 4 .e (.k 0 1 4 (.k 0 1 0 .e .e) .e)) (.k 2 1 5 (.k 0 2 4 (.k 1 1 5 (.k 3 3 4 .e .e) .e) (.k 2 2 5 (.k 0 3 3 (.k 3 2 4 .e .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r7 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(2, 1, 5, 2), (5, 2, 2, 1), (0, 1, 3, 4), (3, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 4, 1) (.k 0 0 5 (.k 0 0 4 (.k 0 5 1 (.k 0 3 2 (.k 0 5 3 (.k 0 2 3 (.k 2 1 2 .e .e) (.k 3 2 4 .e .e)) (.k 2 3 5 (.k 1 4 0 (.k 2 1 5 .e .e) .e) (.k 2 1 5 (.k 3 2 4 .e .e) (.k 2 1 5 (.k 0 2 3 .e .e) .e)))) .e) .e) .e) (.k 0 5 1 (.k 2 0 5 (.k 0 0 3 (.k 3 2 5 (.k 3 0 2 (.k 1 1 0 (.k 0 2 4 (.k 0 1 0 (.k 1 3 3 .e .e) .e) .e) .e) (.k 0 3 2 (.k 3 2 4 .e (.k 0 1 4 (.k 0 1 0 .e .e) .e)) (.k 2 1 4 (.k 0 2 4 (.k 1 1 5 (.k 3 3 4 .e .e) .e) (.k 2 2 4 (.k 0 3 3 (.k 3 2 4 .e .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r8 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(4, 1, 5, 2), (5, 2, 4, 1), (0, 1, 3, 4), (3, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 5 1 (.k 2 0 5 (.k 0 0 3 (.k 2 2 4 (.k 0 1 0 (.k 0 5 0 (.k 1 1 4 .e .e) (.k 3 3 4 .e .e)) (.k 0 5 0 (.k 2 2 5 .e .e) (.k 2 3 4 (.k 2 1 4 (.k 0 5 0 (.k 0 1 0 (.k 0 1 5 .e .e) .e) .e) .e) .e))) .e) .e) .e) (.k 0 2 1 (.k 0 5 1 .e .e) (.k 0 0 4 (.k 0 0 3 (.k 0 2 1 (.k 2 3 4 (.k 0 2 3 (.k 3 3 5 .e .e) (.k 2 1 4 (.k 0 1 0 (.k 0 1 5 .e .e) .e) (.k 0 3 5 (.k 3 2 4 .e (.k 0 1 5 (.k 0 3 2 .e .e) .e)) .e))) .e) .e) (.k 0 0 3 (.k 0 5 1 (.k 2 2 4 (.k 0 5 0 (.k 0 5 3 .e .e) (.k 2 2 5 (.k 2 3 4 (.k 0 5 3 .e .e) .e) (.k 1 1 4 (.k 2 2 5 .e .e) .e))) .e) .e) .e)) (.k 0 2 1 (.k 0 0 3 (.k 0 0 4 (.k 2 3 4 (.k 0 5 4 (.k 0 5 3 .e .e) (.k 2 1 4 (.k 1 5 0 (.k 0 1 5 (.k 3 3 5 .e .e) .e) (.k 0 1 0 (.k 3 3 5 .e (.k 1 1 0 .e .e)) .e)) (.k 3 3 4 (.k 0 3 3 (.k 3 2 5 .e .e) .e) .e))) .e) (.k 0 0 4 (.k 3 3 4 (.k 0 3 5 (.k 0 5 3 .e (.k 0 1 5 (.k 2 1 4 .e .e) .e)) (.k 2 2 5 (.k 0 1 4 .e (.k 0 1 4 (.k 0 1 5 .e .e) .e)) (.k 0 3 3 (.k 2 2 5 .e (.k 2 2 5 .e .e)) .e))) .e) .e)) .e) .e)))) _ (by decide +kernel)

theorem r9 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(5, 1, 4, 2), (4, 2, 5, 1), (0, 1, 3, 4), (3, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 4 1 (.k 2 0 4 (.k 0 0 3 (.k 2 2 5 (.k 0 1 0 (.k 3 3 4 .e (.k 0 4 0 (.k 1 1 4 .e .e) .e)) (.k 0 4 0 (.k 2 2 4 .e .e) (.k 2 3 5 (.k 2 1 5 (.k 0 4 0 (.k 0 1 0 (.k 0 1 5 .e .e) .e) .e) .e) .e))) .e) .e) .e) (.k 0 2 1 (.k 0 4 1 .e .e) (.k 0 2 1 (.k 0 0 3 (.k 0 0 4 (.k 2 3 5 (.k 0 4 4 (.k 0 4 3 .e .e) (.k 2 1 5 (.k 1 4 0 (.k 0 1 5 (.k 3 3 5 .e .e) .e) (.k 0 1 0 (.k 3 3 5 .e (.k 1 1 0 .e .e)) .e)) (.k 3 3 4 (.k 0 3 3 (.k 3 2 5 .e .e) .e) .e))) .e) (.k 0 0 4 (.k 3 3 4 (.k 0 3 5 (.k 0 4 3 .e (.k 0 1 5 (.k 2 1 5 .e .e) .e)) (.k 2 2 4 (.k 0 1 4 .e (.k 0 1 4 (.k 0 1 5 .e .e) .e)) (.k 0 3 3 (.k 2 2 4 .e (.k 2 2 4 .e .e)) .e))) .e) .e)) .e) (.k 0 0 4 (.k 0 0 3 (.k 0 2 1 (.k 2 3 5 (.k 0 2 3 (.k 3 3 5 .e .e) (.k 2 1 5 (.k 0 1 0 (.k 0 1 5 .e .e) .e) (.k 0 3 5 (.k 3 2 4 .e (.k 0 1 5 (.k 0 3 2 .e .e) .e)) .e))) .e) .e) (.k 0 0 3 (.k 0 4 1 (.k 2 2 5 (.k 0 4 0 (.k 0 4 3 .e .e) (.k 2 2 4 (.k 2 3 5 (.k 0 4 3 .e .e) .e) (.k 1 1 4 (.k 2 2 4 .e .e) .e))) .e) .e) .e)) .e)))) _ (by decide +kernel)

theorem r10 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(2, 1, 4, 2), (4, 2, 2, 1), (0, 1, 3, 5), (3, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 5, 1) (.k 0 0 4 (.k 0 0 5 (.k 0 4 1 (.k 0 3 2 (.k 2 1 4 (.k 3 2 5 .e .e) (.k 2 1 4 (.k 0 2 3 .e .e) (.k 0 4 3 (.k 0 2 3 (.k 2 1 2 .e .e) (.k 3 2 5 .e .e)) (.k 2 3 4 (.k 1 5 0 (.k 2 1 4 .e .e) .e) .e)))) .e) .e) .e) (.k 0 4 1 (.k 2 0 4 (.k 0 0 3 (.k 3 2 4 (.k 3 0 2 (.k 1 1 0 (.k 0 2 5 (.k 0 1 0 (.k 1 3 3 .e .e) .e) .e) .e) (.k 0 3 2 (.k 3 2 5 .e (.k 0 1 5 (.k 0 1 0 .e .e) .e)) (.k 2 1 5 (.k 0 2 5 (.k 1 1 4 (.k 3 3 5 .e .e) .e) (.k 2 2 5 (.k 0 3 3 (.k 3 2 5 .e .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r11 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(2, 1, 5, 2), (5, 2, 2, 1), (0, 1, 3, 5), (3, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 4, 1) (.k 0 0 4 (.k 0 0 5 (.k 0 5 1 (.k 0 3 2 (.k 0 5 3 (.k 0 2 3 (.k 2 1 2 .e .e) (.k 3 2 5 .e .e)) (.k 2 3 5 (.k 1 4 0 (.k 2 1 5 .e .e) .e) (.k 2 1 5 (.k 3 2 5 .e .e) (.k 2 1 5 (.k 0 2 3 .e .e) .e)))) .e) .e) .e) (.k 0 5 1 (.k 2 0 5 (.k 0 0 3 (.k 3 2 4 (.k 3 0 2 (.k 1 1 0 (.k 0 2 5 (.k 0 1 0 (.k 1 3 3 .e .e) .e) .e) .e) (.k 0 3 2 (.k 3 2 5 .e (.k 0 1 5 (.k 0 1 0 .e .e) .e)) (.k 2 1 4 (.k 0 2 5 (.k 1 1 4 (.k 3 3 5 .e .e) .e) (.k 2 2 4 (.k 0 3 3 (.k 3 2 5 .e .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r12 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(4, 1, 5, 2), (5, 2, 4, 1), (0, 1, 3, 5), (3, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 5 1 (.k 2 0 5 (.k 0 0 3 (.k 2 2 4 (.k 0 5 0 (.k 2 2 5 .e .e) (.k 2 3 4 (.k 2 1 4 (.k 0 5 0 (.k 0 1 0 (.k 0 1 4 .e .e) .e) .e) .e) (.k 0 1 0 (.k 0 5 0 (.k 1 1 5 .e .e) (.k 3 3 5 .e .e)) .e))) .e) .e) .e) (.k 0 2 1 (.k 0 5 1 .e .e) (.k 0 0 5 (.k 0 0 3 (.k 0 2 1 (.k 2 3 4 (.k 0 2 3 (.k 3 3 4 .e .e) (.k 2 1 4 (.k 0 1 0 (.k 0 1 4 .e .e) .e) (.k 0 3 4 (.k 3 2 5 .e (.k 0 1 4 (.k 0 3 2 .e .e) .e)) .e))) .e) .e) (.k 0 0 3 (.k 0 5 1 (.k 2 2 4 (.k 0 5 0 (.k 0 5 3 .e .e) (.k 2 2 5 (.k 2 3 4 (.k 0 5 3 .e .e) .e) (.k 1 1 5 (.k 2 2 5 .e .e) .e))) .e) .e) .e)) (.k 0 2 1 (.k 0 0 3 (.k 0 0 5 (.k 2 3 4 (.k 2 1 4 (.k 0 1 0 (.k 3 3 4 .e (.k 1 1 0 .e .e)) (.k 1 5 0 (.k 0 1 4 (.k 3 3 4 .e .e) .e) .e)) (.k 0 5 5 (.k 0 5 3 .e .e) (.k 3 3 5 (.k 0 3 3 (.k 3 2 4 .e .e) .e) .e))) .e) (.k 0 0 5 (.k 3 3 5 (.k 0 3 4 (.k 0 5 3 .e (.k 0 1 4 (.k 2 1 4 .e .e) .e)) (.k 2 2 5 (.k 0 1 5 .e (.k 0 1 5 (.k 0 1 4 .e .e) .e)) (.k 0 3 3 (.k 2 2 5 .e (.k 2 2 5 .e .e)) .e))) .e) .e)) .e) .e)))) _ (by decide +kernel)

theorem r13 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(5, 1, 4, 2), (4, 2, 5, 1), (0, 1, 3, 5), (3, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 4 1 (.k 2 0 4 (.k 0 0 3 (.k 2 2 5 (.k 0 4 0 (.k 2 2 4 .e .e) (.k 2 3 5 (.k 2 1 5 (.k 0 4 0 (.k 0 1 0 (.k 0 1 4 .e .e) .e) .e) .e) (.k 0 1 0 (.k 3 3 5 .e (.k 0 4 0 (.k 1 1 5 .e .e) .e)) .e))) .e) .e) .e) (.k 0 2 1 (.k 0 4 1 .e .e) (.k 0 2 1 (.k 0 0 3 (.k 0 0 5 (.k 2 3 5 (.k 2 1 5 (.k 0 1 0 (.k 3 3 4 .e (.k 1 1 0 .e .e)) (.k 1 4 0 (.k 0 1 4 (.k 3 3 4 .e .e) .e) .e)) (.k 0 4 5 (.k 0 4 3 .e .e) (.k 3 3 5 (.k 0 3 3 (.k 3 2 4 .e .e) .e) .e))) .e) (.k 0 0 5 (.k 3 3 5 (.k 0 3 4 (.k 0 4 3 .e (.k 0 1 4 (.k 2 1 5 .e .e) .e)) (.k 2 2 4 (.k 0 1 5 .e (.k 0 1 5 (.k 0 1 4 .e .e) .e)) (.k 0 3 3 (.k 2 2 4 .e (.k 2 2 4 .e .e)) .e))) .e) .e)) .e) (.k 0 0 5 (.k 0 0 3 (.k 0 2 1 (.k 2 3 5 (.k 0 2 3 (.k 3 3 4 .e .e) (.k 2 1 5 (.k 0 1 0 (.k 0 1 4 .e .e) .e) (.k 0 3 4 (.k 3 2 5 .e (.k 0 1 4 (.k 0 3 2 .e .e) .e)) .e))) .e) .e) (.k 0 0 3 (.k 0 4 1 (.k 2 2 5 (.k 0 4 0 (.k 0 4 3 .e .e) (.k 2 2 4 (.k 2 3 5 (.k 0 4 3 .e .e) .e) (.k 1 1 5 (.k 2 2 4 .e .e) .e))) .e) .e) .e)) .e)))) _ (by decide +kernel)

theorem r14 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 4), (3, 4, 0, 3), (0, 1, 4, 2), (4, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 0 4 (.k 0 5 1 (.k 0 4 1 (.k 0 1 4 (.k 3 0 3 (.k 3 3 5 (.k 1 2 2 (.k 2 2 5 (.k 2 1 5 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 1 4 5 .e .e) .e) (.k 0 2 4 (.k 0 3 2 (.k 1 1 5 .e .e) .e) (.k 0 2 4 (.k 0 2 3 (.k 3 0 3 .e .e) (.k 3 0 4 .e .e)) .e)))) .e) .e) .e) (.k 0 0 4 (.k 3 1 4 (.k 0 2 1 (.k 2 3 5 (.k 2 1 3 (.k 1 1 0 (.k 0 4 3 (.k 0 1 0 (.k 1 2 2 .e .e) .e) .e) .e) (.k 0 3 2 (.k 2 3 4 .e (.k 0 4 0 (.k 0 1 0 .e .e) .e)) (.k 2 3 4 (.k 0 1 4 (.k 0 1 0 .e .e) (.k 2 1 3 (.k 0 1 4 (.k 1 5 0 .e .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r15 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 5), (3, 5, 0, 3), (0, 1, 4, 2), (4, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 0 5 (.k 0 5 1 (.k 0 4 1 (.k 0 1 5 (.k 3 0 3 (.k 3 3 4 (.k 1 2 2 (.k 2 2 5 (.k 2 1 5 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 1 4 4 .e .e) .e) (.k 0 2 5 (.k 0 3 2 (.k 1 1 4 .e .e) .e) (.k 0 2 5 (.k 0 2 3 (.k 3 0 3 .e .e) (.k 3 0 5 .e .e)) .e)))) .e) .e) .e) (.k 0 0 5 (.k 3 1 5 (.k 0 2 1 (.k 2 3 5 (.k 2 1 3 (.k 1 1 0 (.k 0 4 3 (.k 0 1 0 (.k 1 2 2 .e .e) .e) .e) .e) (.k 0 3 2 (.k 2 3 4 .e (.k 0 4 0 (.k 0 1 0 .e .e) .e)) (.k 2 3 4 (.k 0 1 5 (.k 0 1 0 .e .e) (.k 2 1 3 (.k 0 1 5 (.k 1 5 0 .e .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r16 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 4, 3, 5), (3, 5, 0, 4), (0, 1, 4, 2), (4, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 3) (.k 0 0 5 (.k 0 5 1 (.k 0 4 1 (.k 2 1 5 (.k 0 5 0 (.k 0 4 0 (.k 2 1 3 .e .e) .e) (.k 1 3 2 (.k 2 1 3 .e .e) (.k 2 1 3 (.k 0 2 5 (.k 3 2 4 .e .e) .e) .e))) .e) .e) .e) (.k 0 0 5 (.k 0 2 1 (.k 0 4 1 (.k 2 2 4 (.k 3 2 4 (.k 0 2 5 (.k 1 1 0 .e .e) .e) (.k 2 3 4 (.k 2 2 5 (.k 0 3 2 (.k 3 0 2 .e .e) .e) .e) (.k 0 1 5 (.k 0 2 2 .e (.k 2 1 2 .e .e)) .e))) .e) (.k 0 4 1 (.k 2 2 4 (.k 0 2 5 (.k 0 2 3 (.k 0 3 2 (.k 1 5 0 .e .e) .e) (.k 0 5 2 (.k 1 1 0 .e .e) .e)) (.k 3 2 4 (.k 3 0 2 .e (.k 2 1 3 (.k 0 4 0 .e .e) .e)) (.k 0 1 5 (.k 0 2 2 .e (.k 1 3 2 (.k 3 2 4 .e .e) .e)) .e))) .e) .e)) .e) (.k 0 0 5 (.k 3 1 5 (.k 0 2 1 (.k 2 2 4 (.k 0 5 2 (.k 0 2 3 .e .e) (.k 3 2 4 (.k 1 3 2 (.k 0 1 5 (.k 2 3 4 .e .e) .e) .e) (.k 2 1 2 (.k 2 2 5 (.k 0 3 3 (.k 3 3 4 .e .e) .e) .e) .e))) .e) .e) .e) (.k 0 0 5 (.k 0 5 1 (.k 0 4 1 (.k 2 2 5 (.k 1 3 2 (.k 3 2 4 .e .e) (.k 2 1 5 (.k 0 2 4 (.k 1 1 0 .e .e) .e) (.k 0 5 0 (.k 1 3 2 (.k 2 1 3 .e .e) (.k 0 2 3 (.k 0 3 3 .e .e) .e)) .e))) .e) .e) .e) .e)))) _ (by decide +kernel)

theorem r17 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 5, 3, 4), (3, 4, 0, 5), (0, 1, 4, 2), (4, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 3) (.k 0 0 4 (.k 0 5 1 (.k 0 4 1 (.k 2 1 5 (.k 0 5 0 (.k 0 4 0 (.k 2 1 3 .e .e) .e) (.k 1 3 2 (.k 2 1 3 .e .e) (.k 2 1 3 (.k 0 2 4 (.k 3 2 5 .e .e) .e) .e))) .e) .e) .e) (.k 0 0 4 (.k 0 2 1 (.k 0 4 1 (.k 2 2 4 (.k 3 2 5 (.k 0 2 4 (.k 1 1 0 .e .e) .e) (.k 2 3 4 (.k 2 2 5 (.k 0 3 2 (.k 3 0 2 .e .e) .e) .e) (.k 0 1 4 (.k 0 2 2 .e (.k 2 1 2 .e .e)) .e))) .e) (.k 0 4 1 (.k 2 2 4 (.k 0 2 4 (.k 0 2 3 (.k 0 3 2 (.k 1 5 0 .e .e) .e) (.k 0 5 2 (.k 1 1 0 .e .e) .e)) (.k 3 2 5 (.k 3 0 2 .e (.k 2 1 3 (.k 0 4 0 .e .e) .e)) (.k 0 1 4 (.k 0 2 2 .e (.k 1 3 2 (.k 3 2 5 .e .e) .e)) .e))) .e) .e)) .e) (.k 0 0 4 (.k 3 1 4 (.k 0 2 1 (.k 2 2 4 (.k 0 5 2 (.k 0 2 3 .e .e) (.k 3 2 5 (.k 1 3 2 (.k 0 1 4 (.k 2 3 4 .e .e) .e) .e) (.k 2 1 2 (.k 2 2 5 (.k 0 3 3 (.k 3 3 5 .e .e) .e) .e) .e))) .e) .e) .e) (.k 0 0 4 (.k 0 5 1 (.k 0 4 1 (.k 2 2 5 (.k 1 3 2 (.k 3 2 5 .e .e) (.k 2 1 5 (.k 0 2 5 (.k 1 1 0 .e .e) .e) (.k 0 5 0 (.k 1 3 2 (.k 2 1 3 .e .e) (.k 0 2 3 (.k 0 3 3 .e .e) .e)) .e))) .e) .e) .e) .e)))) _ (by decide +kernel)

theorem r18 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 1), (2, 1, 0, 3), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 0 4 (.k 0 5 1 (.k 0 4 1 (.k 3 3 5 (.k 0 1 0 (.k 0 1 4 (.k 0 1 2 (.k 0 5 0 .e .e) .e) (.k 1 3 4 .e .e)) (.k 0 1 5 (.k 0 1 4 (.k 1 2 2 (.k 0 3 4 (.k 0 1 0 (.k 0 3 0 .e .e) .e) .e) (.k 0 2 5 (.k 0 2 4 .e .e) .e)) (.k 0 3 3 (.k 0 1 4 (.k 0 1 0 .e .e) .e) .e)) (.k 3 0 5 (.k 0 1 4 (.k 0 1 2 (.k 0 5 0 .e .e) .e) .e) .e))) .e) .e) .e) (.k 0 0 4 (.k 0 5 1 (.k 0 4 1 (.k 2 2 5 (.k 0 1 0 (.k 1 4 2 .e (.k 0 4 0 (.k 0 1 4 (.k 0 2 2 .e .e) .e) .e)) (.k 0 5 0 (.k 0 4 0 (.k 0 2 5 (.k 0 1 0 (.k 0 3 0 .e .e) .e) (.k 1 3 3 (.k 0 4 2 (.k 0 1 0 (.k 0 1 2 .e .e) .e) .e) .e)) (.k 0 2 2 (.k 0 1 4 (.k 0 1 0 .e .e) .e) .e)) (.k 2 1 5 (.k 0 4 0 (.k 0 1 4 (.k 0 2 2 .e .e) .e) .e) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r19 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 5, 1), (5, 1, 0, 3), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 0 4 (.k 3 1 5 (.k 0 2 1 (.k 2 2 4 (.k 2 1 2 (.k 0 1 0 (.k 1 5 2 (.k 0 3 0 (.k 0 3 3 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 0 4 3 .e .e) (.k 2 1 2 .e .e)) (.k 2 2 5 (.k 1 1 5 (.k 1 1 0 .e .e) (.k 2 1 2 (.k 0 1 4 (.k 1 3 3 .e .e) .e) .e)) .e))) .e) .e) .e) (.k 0 0 4 (.k 1 3 1 (.k 0 4 1 (.k 2 3 5 (.k 3 3 5 (.k 0 1 0 (.k 0 4 0 .e .e) .e) (.k 0 4 0 (.k 0 1 0 (.k 0 1 4 (.k 0 1 2 (.k 0 3 3 .e .e) .e) .e) (.k 0 1 0 (.k 0 1 4 (.k 0 1 5 .e .e) .e) .e)) (.k 2 2 5 (.k 2 3 4 (.k 0 2 3 (.k 3 0 3 .e .e) .e) .e) .e))) .e) (.k 0 2 1 (.k 2 3 5 (.k 0 1 0 (.k 0 1 5 (.k 0 4 0 .e .e) (.k 0 2 3 (.k 0 5 5 .e .e) .e)) (.k 1 1 4 (.k 0 3 3 .e (.k 0 2 3 (.k 3 3 5 .e .e) .e)) (.k 3 2 4 (.k 0 5 5 .e (.k 0 5 5 (.k 0 5 0 .e .e) .e)) .e))) .e) .e)) .e) .e)) _ (by decide +kernel)

theorem r20 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 5, 2, 1), (2, 1, 0, 5), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 5, 1) (.k 0 4 1 (.k 1 0 2 (.k 0 0 4 (.k 2 2 5 (.k 2 1 5 (.k 0 4 0 (.k 0 1 4 (.k 0 1 5 (.k 3 2 4 .e .e) .e) .e) (.k 0 1 0 (.k 1 4 2 .e (.k 0 4 0 .e .e)) .e)) (.k 1 4 5 (.k 1 4 2 .e .e) (.k 3 2 5 (.k 0 1 4 (.k 0 1 0 (.k 3 3 5 .e .e) .e) .e) .e))) .e) (.k 0 0 3 (.k 3 2 5 (.k 0 1 0 (.k 0 1 4 (.k 0 2 4 .e .e) (.k 0 2 3 (.k 0 5 5 .e .e) .e)) (.k 1 2 2 (.k 2 3 4 .e (.k 2 3 4 .e .e)) (.k 2 2 5 (.k 2 1 2 .e (.k 2 1 2 (.k 3 0 3 .e .e) .e)) .e))) .e) .e)) .e) (.k 0 4 1 (.k 2 0 5 (.k 0 0 3 (.k 3 3 4 (.k 3 0 3 (.k 0 1 0 (.k 1 3 5 (.k 0 1 2 (.k 0 2 2 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 0 2 4 .e .e) (.k 3 0 3 .e .e)) (.k 2 1 4 (.k 2 3 4 (.k 1 2 2 (.k 3 3 5 .e .e) .e) (.k 0 4 5 (.k 1 3 5 (.k 0 1 4 (.k 3 2 5 .e .e) .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r21 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 2), (2, 2, 0, 3), (0, 5, 5, 1), (5, 1, 0, 5), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 2 1 (.k 0 4 1 (.k 2 2 4 (.k 0 2 5 (.k 3 3 4 .e (.k 3 3 4 .e .e)) (.k 2 2 5 (.k 1 3 3 .e (.k 1 3 3 (.k 0 4 2 (.k 0 1 0 (.k 0 1 4 (.k 2 1 4 .e .e) .e) .e) .e) .e)) (.k 0 1 0 (.k 1 4 2 .e (.k 1 1 0 (.k 0 4 2 .e .e) .e)) .e))) .e) (.k 0 4 1 (.k 2 2 4 (.k 0 2 5 (.k 0 2 3 (.k 0 5 4 (.k 0 5 0 .e .e) .e) (.k 0 5 4 (.k 0 1 4 .e .e) .e)) (.k 3 0 4 (.k 3 2 4 .e (.k 0 5 4 (.k 1 1 5 (.k 0 4 0 .e .e) .e) .e)) (.k 3 0 4 (.k 0 1 5 (.k 0 2 4 .e .e) (.k 0 1 0 (.k 0 3 0 .e .e) .e)) .e))) .e) .e)) .e) _ (by decide +kernel)

theorem r22 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 5), (2, 5, 0, 3), (0, 5, 5, 1), (5, 1, 0, 5), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 2 1 (.k 0 4 1 (.k 2 2 4 (.k 0 5 0 (.k 0 5 3 (.k 0 1 0 (.k 0 1 2 (.k 0 2 4 .e .e) .e) .e) (.k 1 1 0 (.k 0 1 0 (.k 0 1 2 .e .e) .e) .e)) (.k 0 2 4 (.k 0 2 3 (.k 2 3 5 (.k 0 4 0 .e .e) (.k 0 4 0 (.k 0 3 5 (.k 0 1 4 (.k 0 5 5 .e .e) .e) (.k 0 1 5 .e .e)) .e)) (.k 2 1 2 (.k 2 1 4 .e .e) (.k 2 1 2 (.k 0 1 0 (.k 0 4 0 .e .e) .e) .e))) (.k 2 1 2 (.k 0 5 4 (.k 0 1 0 (.k 0 1 5 .e .e) .e) (.k 0 1 4 (.k 0 1 0 .e .e) .e)) (.k 2 1 2 (.k 0 5 3 (.k 0 1 4 .e .e) (.k 3 0 4 (.k 0 5 3 (.k 1 1 5 (.k 0 3 0 .e .e) .e) .e) .e)) .e)))) .e) .e) .e) _ (by decide +kernel)

theorem r23 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 2), (3, 2, 0, 3), (0, 5, 5, 1), (5, 1, 0, 5), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 1 3 1 (.k 0 4 1 (.k 2 3 5 (.k 0 4 0 (.k 0 1 0 (.k 0 4 3 .e .e) (.k 0 1 0 (.k 0 1 4 (.k 0 5 0 .e .e) .e) .e)) (.k 0 2 2 (.k 0 3 4 .e (.k 0 1 0 (.k 0 4 0 .e .e) .e)) (.k 2 2 5 (.k 1 5 3 (.k 0 3 0 (.k 0 3 5 (.k 0 4 0 (.k 2 1 5 .e .e) .e) .e) .e) (.k 0 2 2 (.k 2 3 4 .e .e) .e)) .e))) .e) (.k 0 2 1 (.k 2 3 5 (.k 3 0 5 (.k 0 1 4 (.k 1 1 0 .e .e) (.k 0 1 0 (.k 1 5 3 .e .e) .e)) (.k 0 3 4 (.k 0 3 5 (.k 3 2 5 .e .e) (.k 0 5 4 (.k 1 1 0 .e .e) .e)) (.k 3 0 5 (.k 0 1 4 (.k 1 5 0 .e .e) (.k 3 3 5 .e .e)) .e))) .e) .e)) .e) _ (by decide +kernel)

theorem r24 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 5), (3, 5, 0, 3), (0, 5, 5, 1), (5, 1, 0, 5), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 2 1 (.k 0 4 1 (.k 3 2 5 (.k 2 1 5 (.k 0 1 4 (.k 0 1 5 .e .e) (.k 0 1 0 (.k 1 2 5 .e .e) .e)) (.k 0 4 2 (.k 0 5 2 (.k 2 3 5 .e .e) (.k 0 4 5 (.k 1 1 0 .e .e) .e)) (.k 2 1 5 (.k 0 4 0 (.k 1 1 5 .e .e) (.k 2 2 5 .e .e)) .e))) .e) (.k 0 4 1 (.k 3 3 4 (.k 0 4 5 (.k 0 5 3 .e (.k 0 1 5 (.k 0 1 0 .e .e) .e)) (.k 2 1 4 (.k 2 3 4 .e (.k 0 4 5 (.k 1 5 0 (.k 0 1 4 .e .e) .e) .e)) (.k 2 1 4 (.k 0 5 0 (.k 0 4 3 .e .e) (.k 0 1 0 (.k 0 1 2 .e .e) .e)) .e))) .e) (.k 0 4 1 (.k 0 3 2 (.k 2 3 5 (.k 2 1 3 (.k 1 1 0 (.k 0 2 5 .e .e) .e) .e) (.k 3 2 5 (.k 3 0 2 (.k 1 1 0 (.k 0 5 3 .e .e) .e) .e) (.k 0 3 4 (.k 0 4 2 .e (.k 2 1 3 (.k 0 5 4 .e .e) .e)) .e))) .e) (.k 0 4 1 (.k 3 2 5 (.k 0 1 0 (.k 1 1 4 (.k 0 1 4 (.k 1 2 0 .e .e) .e) (.k 1 3 4 (.k 0 1 5 (.k 0 3 0 (.k 0 4 3 .e .e) .e) .e) .e)) (.k 3 0 2 (.k 0 2 5 (.k 0 1 0 .e .e) (.k 1 5 4 (.k 0 1 0 (.k 0 1 4 .e .e) .e) .e)) (.k 0 5 2 (.k 3 0 5 (.k 0 1 2 (.k 0 4 3 .e .e) .e) (.k 2 4 5 (.k 1 3 4 .e .e) (.k 3 0 2 (.k 1 1 4 (.k 0 4 0 .e (.k 0 2 3 (.k 0 1 0 (.k 0 1 4 (.k 0 3 0 .e .e) .e) .e) .e)) .e) .e))) (.k 2 1 5 (.k 0 4 0 (.k 0 5 0 .e .e) (.k 0 4 0 (.k 0 1 0 (.k 0 2 5 .e .e) .e) .e)) .e)))) .e) .e)))) .e) _ (by decide +kernel)

theorem r25 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 1), (2, 1, 0, 3), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 0 5 (.k 0 5 1 (.k 0 4 1 (.k 3 3 4 (.k 0 1 0 (.k 0 1 5 (.k 0 1 2 (.k 0 5 0 .e .e) .e) (.k 1 3 5 .e .e)) (.k 0 1 4 (.k 0 1 5 (.k 1 2 2 (.k 0 3 5 (.k 0 1 0 (.k 0 3 0 .e .e) .e) .e) (.k 0 2 4 (.k 0 2 5 .e .e) .e)) (.k 0 3 3 (.k 0 1 5 (.k 0 1 0 .e .e) .e) .e)) (.k 3 0 4 (.k 0 1 5 (.k 0 1 2 (.k 0 5 0 .e .e) .e) .e) .e))) .e) .e) .e) (.k 0 0 5 (.k 0 5 1 (.k 0 4 1 (.k 2 2 5 (.k 0 1 0 (.k 1 4 2 .e (.k 0 4 0 (.k 0 1 4 (.k 0 3 0 .e .e) .e) .e)) (.k 0 5 0 (.k 0 4 0 (.k 0 2 4 (.k 0 1 0 (.k 0 3 0 .e .e) .e) (.k 1 3 3 (.k 0 4 2 (.k 0 1 0 (.k 0 1 2 .e .e) .e) .e) .e)) (.k 0 2 2 (.k 0 1 5 (.k 0 1 0 .e .e) .e) .e)) (.k 2 1 5 (.k 0 4 0 (.k 0 1 4 (.k 0 2 2 .e .e) .e) .e) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r26 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 5, 1), (5, 1, 0, 3), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 0 5 (.k 3 1 4 (.k 0 2 1 (.k 2 2 4 (.k 2 1 2 (.k 0 1 0 (.k 1 5 2 (.k 0 3 0 (.k 0 3 3 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 0 4 3 .e .e) (.k 2 1 2 .e .e)) (.k 2 2 5 (.k 1 1 4 (.k 1 1 0 .e .e) (.k 2 1 2 (.k 0 1 5 (.k 1 3 3 .e .e) .e) .e)) .e))) .e) .e) .e) (.k 0 0 5 (.k 1 3 1 (.k 0 4 1 (.k 2 3 5 (.k 3 3 4 (.k 0 1 0 (.k 0 4 0 .e .e) .e) (.k 0 4 0 (.k 0 1 0 (.k 0 1 5 (.k 0 1 2 (.k 0 3 3 .e .e) .e) .e) (.k 0 1 0 (.k 0 1 4 (.k 0 1 5 .e .e) .e) .e)) (.k 2 2 5 (.k 2 3 4 (.k 0 2 3 (.k 3 0 3 .e .e) .e) .e) .e))) .e) (.k 0 2 1 (.k 2 3 5 (.k 0 1 0 (.k 0 1 4 (.k 0 4 0 .e .e) (.k 0 2 3 (.k 0 5 4 .e .e) .e)) (.k 1 1 5 (.k 0 3 3 .e (.k 0 2 3 (.k 3 3 4 .e .e) .e)) (.k 3 2 5 (.k 0 5 4 .e (.k 0 5 4 (.k 0 5 0 .e .e) .e)) .e))) .e) .e)) .e) .e)) _ (by decide +kernel)

theorem r27 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 4, 2, 1), (2, 1, 0, 4), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 5, 1) (.k 0 4 1 (.k 1 0 2 (.k 0 0 5 (.k 2 2 5 (.k 1 4 4 (.k 1 4 2 .e .e) (.k 3 2 4 (.k 0 1 5 (.k 0 1 0 (.k 3 3 4 .e .e) .e) .e) (.k 2 1 5 (.k 0 4 0 (.k 0 1 5 (.k 0 1 4 (.k 3 2 5 .e .e) .e) .e) (.k 0 1 0 (.k 1 4 2 .e (.k 0 4 0 .e .e)) .e)) .e))) .e) (.k 0 0 3 (.k 3 2 4 (.k 0 1 0 (.k 0 1 5 (.k 0 2 5 .e .e) (.k 0 2 3 (.k 0 5 4 .e .e) .e)) (.k 1 2 2 (.k 2 3 4 .e (.k 2 3 4 .e .e)) (.k 2 2 5 (.k 2 1 2 .e (.k 2 1 2 (.k 3 0 3 .e .e) .e)) .e))) .e) .e)) .e) (.k 0 4 1 (.k 2 0 5 (.k 0 0 3 (.k 3 3 5 (.k 3 0 3 (.k 0 1 0 (.k 1 3 4 (.k 0 1 2 (.k 0 2 2 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 0 2 5 .e .e) (.k 3 0 3 .e .e)) (.k 2 1 4 (.k 2 3 4 (.k 1 2 2 (.k 3 3 4 .e .e) .e) (.k 0 4 4 (.k 1 3 4 (.k 0 1 5 (.k 3 2 4 .e .e) .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r28 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 2), (2, 2, 0, 3), (0, 4, 5, 1), (5, 1, 0, 4), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 2 1 (.k 0 4 1 (.k 2 2 4 (.k 0 1 0 (.k 1 4 2 .e (.k 1 1 0 (.k 0 4 2 .e .e) .e)) (.k 0 2 4 (.k 3 3 5 .e (.k 3 3 5 .e .e)) (.k 2 2 5 (.k 1 3 3 .e (.k 1 3 3 (.k 0 4 2 (.k 0 1 0 (.k 0 1 5 (.k 2 1 4 .e .e) .e) .e) .e) .e)) .e))) .e) (.k 0 4 1 (.k 2 2 4 (.k 3 0 5 (.k 0 1 4 (.k 0 2 5 .e .e) (.k 0 1 0 (.k 0 3 0 .e .e) .e)) (.k 0 2 4 (.k 0 2 3 (.k 0 5 5 (.k 0 5 0 .e .e) .e) (.k 0 5 5 (.k 0 1 5 .e .e) .e)) (.k 3 0 5 (.k 3 2 5 .e (.k 0 5 5 (.k 1 1 4 (.k 0 4 0 .e .e) .e) .e)) .e))) .e) .e)) .e) _ (by decide +kernel)

theorem r29 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 4), (2, 4, 0, 3), (0, 4, 5, 1), (5, 1, 0, 4), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 2 1 (.k 0 4 1 (.k 2 2 4 (.k 0 5 0 (.k 0 5 3 (.k 0 1 0 (.k 0 1 2 (.k 0 2 5 .e .e) .e) .e) (.k 1 1 0 (.k 0 1 0 (.k 0 1 2 .e .e) .e) .e)) (.k 0 2 5 (.k 0 2 3 (.k 2 3 5 (.k 0 4 0 .e .e) (.k 0 4 0 (.k 0 3 4 (.k 0 1 5 (.k 0 5 4 .e .e) .e) (.k 0 1 4 .e .e)) .e)) (.k 2 1 2 (.k 2 1 4 .e .e) (.k 2 1 2 (.k 0 1 0 (.k 0 4 0 .e .e) .e) .e))) (.k 2 1 2 (.k 0 1 5 (.k 0 1 0 .e .e) (.k 0 5 5 (.k 0 1 0 (.k 0 1 4 .e .e) .e) .e)) (.k 2 1 2 (.k 0 5 3 (.k 0 1 5 .e .e) (.k 3 0 5 (.k 0 5 3 (.k 1 1 4 (.k 0 3 0 .e .e) .e) .e) .e)) .e)))) .e) .e) .e) _ (by decide +kernel)

theorem r30 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 2), (3, 2, 0, 3), (0, 4, 5, 1), (5, 1, 0, 4), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 1 3 1 (.k 0 4 1 (.k 2 3 5 (.k 0 2 2 (.k 0 3 5 .e (.k 0 1 0 (.k 0 4 0 .e .e) .e)) (.k 0 4 0 (.k 0 1 0 (.k 0 4 3 .e .e) (.k 0 1 0 (.k 0 1 5 (.k 0 5 0 .e .e) .e) .e)) (.k 2 2 5 (.k 1 5 3 (.k 0 3 0 (.k 0 3 4 (.k 0 4 0 (.k 2 1 5 .e .e) .e) .e) .e) (.k 0 2 2 (.k 2 3 4 .e .e) .e)) .e))) .e) (.k 0 2 1 (.k 2 3 5 (.k 0 3 5 (.k 0 3 4 (.k 3 2 4 .e .e) (.k 0 5 5 (.k 1 1 0 .e .e) .e)) (.k 3 0 4 (.k 0 1 5 (.k 1 1 0 .e .e) (.k 0 1 0 (.k 1 5 3 .e .e) .e)) (.k 3 0 4 (.k 0 1 5 (.k 1 5 0 .e .e) (.k 3 3 4 .e .e)) .e))) .e) .e)) .e) _ (by decide +kernel)

theorem r31 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 4), (3, 4, 0, 3), (0, 4, 5, 1), (5, 1, 0, 4), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 2 1 (.k 0 4 1 (.k 3 2 4 (.k 2 1 5 (.k 0 1 5 (.k 0 1 4 .e .e) (.k 0 1 0 (.k 1 2 4 .e .e) .e)) (.k 0 4 2 (.k 0 5 2 (.k 2 3 5 .e .e) (.k 0 4 4 (.k 1 1 0 .e .e) .e)) (.k 2 1 5 (.k 0 4 0 (.k 1 1 4 .e .e) (.k 2 2 5 .e .e)) .e))) .e) (.k 0 4 1 (.k 3 3 5 (.k 0 4 4 (.k 0 5 3 .e (.k 0 1 4 (.k 0 1 0 .e .e) .e)) (.k 2 1 4 (.k 2 3 4 .e (.k 0 4 4 (.k 1 5 0 (.k 0 1 5 .e .e) .e) .e)) (.k 2 1 4 (.k 0 5 0 (.k 0 4 3 .e .e) (.k 0 1 0 (.k 0 1 2 .e .e) .e)) .e))) .e) (.k 0 4 1 (.k 0 3 2 (.k 2 3 5 (.k 2 1 3 (.k 1 1 0 (.k 0 2 4 .e .e) .e) .e) (.k 0 3 5 (.k 0 4 2 .e (.k 2 1 3 (.k 0 5 5 .e .e) .e)) (.k 3 2 4 (.k 3 0 2 (.k 1 1 0 (.k 0 5 3 .e .e) .e) .e) .e))) .e) (.k 0 4 1 (.k 3 2 4 (.k 0 1 0 (.k 1 1 5 (.k 0 1 5 (.k 1 2 0 .e .e) .e) (.k 1 3 5 (.k 0 1 4 (.k 0 3 0 (.k 0 4 3 .e .e) .e) .e) .e)) (.k 3 0 2 (.k 0 2 4 (.k 0 1 0 .e .e) (.k 1 5 5 (.k 0 1 0 (.k 0 1 5 .e .e) .e) .e)) (.k 0 5 2 (.k 3 0 4 (.k 0 1 2 (.k 0 4 3 .e .e) .e) (.k 2 4 5 (.k 1 3 5 .e .e) (.k 3 0 2 (.k 1 1 4 (.k 0 1 5 (.k 0 3 0 .e .e) (.k 0 4 3 .e .e)) .e) .e))) (.k 2 1 5 (.k 0 4 0 (.k 0 5 0 .e .e) (.k 0 4 0 (.k 0 1 0 (.k 0 2 4 .e .e) .e) .e)) .e)))) .e) .e)))) .e) _ (by decide +kernel)

theorem r32 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 4), (3, 4, 0, 3), (0, 1, 5, 2), (5, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 0 4 (.k 0 4 1 (.k 0 5 1 (.k 0 1 4 (.k 3 0 3 (.k 3 3 5 (.k 1 2 2 (.k 2 2 4 (.k 2 1 4 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 1 5 5 .e .e) .e) (.k 0 2 4 (.k 0 3 2 (.k 1 1 5 .e .e) .e) (.k 0 2 4 (.k 0 2 3 (.k 3 0 3 .e .e) (.k 3 0 4 .e .e)) .e)))) .e) .e) .e) (.k 0 0 4 (.k 3 1 4 (.k 0 2 1 (.k 2 3 4 (.k 2 1 3 (.k 1 1 0 (.k 0 5 3 (.k 0 1 0 (.k 1 2 2 .e .e) .e) .e) .e) (.k 0 3 2 (.k 2 3 5 .e (.k 0 5 0 (.k 0 1 0 .e .e) .e)) (.k 2 3 5 (.k 0 1 4 (.k 0 1 0 .e .e) (.k 2 1 3 (.k 0 1 4 (.k 1 4 0 .e .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r33 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 5), (3, 5, 0, 3), (0, 1, 5, 2), (5, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 0 5 (.k 0 4 1 (.k 0 5 1 (.k 0 1 5 (.k 3 0 3 (.k 3 3 4 (.k 1 2 2 (.k 2 2 4 (.k 2 1 4 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 1 5 4 .e .e) .e) (.k 0 2 5 (.k 0 3 2 (.k 1 1 4 .e .e) .e) (.k 0 2 5 (.k 0 2 3 (.k 3 0 3 .e .e) (.k 3 0 5 .e .e)) .e)))) .e) .e) .e) (.k 0 0 5 (.k 3 1 5 (.k 0 2 1 (.k 2 3 4 (.k 2 1 3 (.k 1 1 0 (.k 0 5 3 (.k 0 1 0 (.k 1 2 2 .e .e) .e) .e) .e) (.k 0 3 2 (.k 2 3 5 .e (.k 0 5 0 (.k 0 1 0 .e .e) .e)) (.k 2 3 5 (.k 0 1 5 (.k 0 1 0 .e .e) (.k 2 1 3 (.k 0 1 5 (.k 1 4 0 .e .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r34 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 4, 3, 5), (3, 5, 0, 4), (0, 1, 5, 2), (5, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 3) (.k 0 0 5 (.k 0 4 1 (.k 0 5 1 (.k 2 1 4 (.k 0 4 0 (.k 0 5 0 (.k 2 1 3 .e .e) .e) (.k 1 3 2 (.k 2 1 3 .e .e) (.k 2 1 3 (.k 0 2 5 (.k 3 2 4 .e .e) .e) .e))) .e) .e) .e) (.k 0 0 5 (.k 0 2 1 (.k 0 5 1 (.k 2 2 5 (.k 3 2 4 (.k 0 2 5 (.k 1 1 0 .e .e) .e) (.k 2 3 5 (.k 2 2 4 (.k 0 3 2 (.k 3 0 2 .e .e) .e) .e) (.k 0 1 5 (.k 0 2 2 .e (.k 2 1 2 .e .e)) .e))) .e) (.k 0 5 1 (.k 2 2 5 (.k 0 2 5 (.k 0 2 3 (.k 0 3 2 (.k 1 4 0 .e .e) .e) (.k 0 4 2 (.k 1 1 0 .e .e) .e)) (.k 3 2 4 (.k 3 0 2 .e (.k 2 1 3 (.k 0 5 0 .e .e) .e)) (.k 0 1 5 (.k 0 2 2 .e (.k 1 3 2 (.k 3 2 4 .e .e) .e)) .e))) .e) .e)) .e) (.k 0 0 5 (.k 3 1 5 (.k 0 2 1 (.k 2 2 5 (.k 0 4 2 (.k 0 2 3 .e .e) (.k 3 2 4 (.k 1 3 2 (.k 0 1 5 (.k 2 3 5 .e .e) .e) .e) (.k 2 1 2 (.k 2 2 4 (.k 0 3 3 (.k 3 3 4 .e .e) .e) .e) .e))) .e) .e) .e) (.k 0 0 5 (.k 0 4 1 (.k 0 5 1 (.k 2 2 4 (.k 1 3 2 (.k 3 2 4 .e .e) (.k 2 1 4 (.k 0 2 4 (.k 1 1 0 .e .e) .e) (.k 0 4 0 (.k 1 3 2 (.k 2 1 3 .e .e) (.k 0 2 3 (.k 0 3 3 .e .e) .e)) .e))) .e) .e) .e) .e)))) _ (by decide +kernel)

theorem r35 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 5, 3, 4), (3, 4, 0, 5), (0, 1, 5, 2), (5, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 3) (.k 0 0 4 (.k 0 4 1 (.k 0 5 1 (.k 2 1 4 (.k 0 4 0 (.k 0 5 0 (.k 2 1 3 .e .e) .e) (.k 1 3 2 (.k 2 1 3 .e .e) (.k 2 1 3 (.k 0 2 4 (.k 3 2 5 .e .e) .e) .e))) .e) .e) .e) (.k 0 0 4 (.k 0 2 1 (.k 0 5 1 (.k 2 2 5 (.k 3 2 5 (.k 0 2 4 (.k 1 1 0 .e .e) .e) (.k 2 3 5 (.k 2 2 4 (.k 0 3 2 (.k 3 0 2 .e .e) .e) .e) (.k 0 1 4 (.k 0 2 2 .e (.k 2 1 2 .e .e)) .e))) .e) (.k 0 5 1 (.k 2 2 5 (.k 0 2 4 (.k 0 2 3 (.k 0 3 2 (.k 1 4 0 .e .e) .e) (.k 0 4 2 (.k 1 1 0 .e .e) .e)) (.k 3 2 5 (.k 3 0 2 .e (.k 2 1 3 (.k 0 5 0 .e .e) .e)) (.k 0 1 4 (.k 0 2 2 .e (.k 1 3 2 (.k 3 2 5 .e .e) .e)) .e))) .e) .e)) .e) (.k 0 0 4 (.k 3 1 4 (.k 0 2 1 (.k 2 2 5 (.k 0 4 2 (.k 0 2 3 .e .e) (.k 3 2 5 (.k 1 3 2 (.k 0 1 4 (.k 2 3 5 .e .e) .e) .e) (.k 2 1 2 (.k 2 2 4 (.k 0 3 3 (.k 3 3 5 .e .e) .e) .e) .e))) .e) .e) .e) (.k 0 0 4 (.k 0 4 1 (.k 0 5 1 (.k 2 2 4 (.k 1 3 2 (.k 3 2 5 .e .e) (.k 2 1 4 (.k 0 2 5 (.k 1 1 0 .e .e) .e) (.k 0 4 0 (.k 1 3 2 (.k 2 1 3 .e .e) (.k 0 2 3 (.k 0 3 3 .e .e) .e)) .e))) .e) .e) .e) .e)))) _ (by decide +kernel)

theorem r36 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 1), (2, 1, 0, 3), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 0 4 (.k 0 4 1 (.k 0 5 1 (.k 3 3 5 (.k 0 1 0 (.k 1 3 4 .e (.k 0 1 4 (.k 0 1 2 (.k 0 4 0 .e .e) .e) .e)) (.k 0 1 5 (.k 0 1 4 (.k 1 2 2 (.k 0 3 4 (.k 0 1 0 (.k 0 3 0 .e .e) .e) .e) (.k 0 2 5 (.k 0 2 4 .e .e) .e)) (.k 0 3 3 (.k 0 1 4 (.k 0 1 0 .e .e) .e) .e)) (.k 3 0 5 (.k 0 1 4 (.k 0 1 2 (.k 0 4 0 .e .e) .e) .e) .e))) .e) .e) .e) (.k 0 0 4 (.k 0 4 1 (.k 0 5 1 (.k 2 2 4 (.k 0 1 0 (.k 0 4 3 (.k 0 2 2 (.k 0 5 0 .e .e) .e) (.k 1 5 2 .e .e)) (.k 0 4 0 (.k 0 4 3 (.k 0 5 0 (.k 0 5 3 .e .e) (.k 1 3 3 (.k 0 5 2 (.k 0 1 0 (.k 0 1 2 .e .e) .e) .e) .e)) (.k 0 2 2 (.k 0 1 4 (.k 0 1 0 .e .e) .e) .e)) (.k 2 1 4 (.k 0 5 0 (.k 0 1 4 (.k 0 2 2 .e .e) .e) .e) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r37 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 4, 1), (4, 1, 0, 3), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 0 4 (.k 3 1 5 (.k 0 2 1 (.k 2 2 5 (.k 2 1 2 (.k 0 1 0 (.k 1 4 2 (.k 0 3 0 (.k 0 3 3 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 0 5 3 .e .e) (.k 2 1 2 .e .e)) (.k 2 2 4 (.k 1 1 5 (.k 1 1 0 .e .e) (.k 2 1 2 (.k 0 1 4 (.k 1 3 3 .e .e) .e) .e)) .e))) .e) .e) .e) (.k 0 0 4 (.k 1 3 1 (.k 0 5 1 (.k 2 3 4 (.k 3 3 5 (.k 0 1 0 (.k 0 5 0 .e .e) .e) (.k 0 5 0 (.k 0 1 0 (.k 0 1 4 (.k 0 1 2 (.k 0 3 3 .e .e) .e) .e) (.k 0 1 0 (.k 0 1 4 (.k 0 1 5 .e .e) .e) .e)) (.k 2 2 4 (.k 2 3 5 (.k 0 2 3 (.k 3 0 3 .e .e) .e) .e) .e))) .e) (.k 0 2 1 (.k 2 3 4 (.k 0 1 0 (.k 0 1 5 (.k 0 5 0 .e .e) (.k 0 2 3 (.k 0 4 5 .e .e) .e)) (.k 1 1 4 (.k 0 3 3 .e (.k 0 2 3 (.k 3 3 5 .e .e) .e)) (.k 3 2 4 (.k 0 4 5 .e (.k 0 4 5 (.k 0 4 0 .e .e) .e)) .e))) .e) .e)) .e) .e)) _ (by decide +kernel)

theorem r38 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 5, 2, 1), (2, 1, 0, 5), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 4, 1) (.k 0 5 1 (.k 1 0 2 (.k 0 0 4 (.k 2 2 4 (.k 2 1 4 (.k 0 5 0 (.k 0 1 4 (.k 0 1 5 (.k 3 2 4 .e .e) .e) .e) (.k 0 1 0 (.k 1 5 2 .e (.k 0 4 5 .e .e)) .e)) (.k 1 5 5 (.k 1 5 2 .e .e) (.k 3 2 5 (.k 0 1 4 (.k 0 1 0 (.k 3 3 5 .e .e) .e) .e) .e))) .e) (.k 0 0 3 (.k 3 2 5 (.k 0 1 0 (.k 0 2 3 (.k 0 4 5 .e .e) (.k 0 1 4 (.k 0 2 4 .e .e) .e)) (.k 1 2 2 (.k 2 3 5 .e (.k 2 3 5 .e .e)) (.k 2 2 4 (.k 2 1 2 .e (.k 2 1 2 (.k 3 0 3 .e .e) .e)) .e))) .e) .e)) .e) (.k 0 5 1 (.k 2 0 4 (.k 0 0 3 (.k 3 3 4 (.k 3 0 3 (.k 0 1 0 (.k 1 3 5 (.k 0 1 2 (.k 0 2 2 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 0 2 4 .e .e) (.k 3 0 3 .e .e)) (.k 2 1 5 (.k 2 3 5 (.k 1 2 2 (.k 3 3 5 .e .e) .e) (.k 0 5 5 (.k 1 3 5 (.k 0 1 4 (.k 3 2 5 .e .e) .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r39 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 2), (2, 2, 0, 3), (0, 5, 4, 1), (4, 1, 0, 5), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 2 1 (.k 0 5 1 (.k 2 2 5 (.k 0 2 5 (.k 3 3 4 .e (.k 3 3 4 .e .e)) (.k 2 2 4 (.k 1 3 3 .e (.k 1 3 3 (.k 0 5 2 (.k 0 1 0 (.k 0 1 4 (.k 2 1 5 .e .e) .e) .e) .e) .e)) (.k 0 1 0 (.k 1 1 0 (.k 0 5 2 .e .e) (.k 1 5 2 .e .e)) .e))) .e) (.k 0 5 1 (.k 2 2 5 (.k 0 2 5 (.k 0 2 3 (.k 0 4 4 (.k 0 4 0 .e .e) .e) (.k 0 4 4 (.k 0 1 4 .e .e) .e)) (.k 3 0 4 (.k 3 2 4 .e (.k 0 4 4 (.k 1 1 5 (.k 0 5 0 .e .e) .e) .e)) (.k 3 0 4 (.k 0 1 5 (.k 0 2 4 .e .e) (.k 0 1 0 (.k 0 3 0 .e .e) .e)) .e))) .e) .e)) .e) _ (by decide +kernel)

theorem r40 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 5), (2, 5, 0, 3), (0, 5, 4, 1), (4, 1, 0, 5), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 2 1 (.k 0 5 1 (.k 2 2 5 (.k 0 4 0 (.k 0 4 3 (.k 0 1 0 (.k 0 1 2 (.k 0 2 4 .e .e) .e) .e) (.k 1 1 0 (.k 0 1 0 (.k 0 1 2 .e .e) .e) .e)) (.k 0 2 4 (.k 0 2 3 (.k 2 3 4 (.k 0 5 0 .e .e) (.k 0 4 0 (.k 1 1 5 .e (.k 0 1 2 (.k 1 1 0 (.k 0 1 4 (.k 0 3 0 .e .e) .e) .e) .e)) .e)) (.k 2 1 2 (.k 0 1 0 (.k 0 4 3 .e .e) .e) (.k 2 1 2 (.k 2 1 5 .e .e) .e))) (.k 2 1 2 (.k 0 4 4 (.k 0 1 0 (.k 0 1 5 .e .e) .e) (.k 0 1 4 (.k 0 1 0 .e .e) .e)) (.k 2 1 2 (.k 0 4 3 (.k 0 1 4 .e .e) (.k 3 0 4 (.k 0 4 3 (.k 1 1 5 (.k 0 3 0 .e .e) .e) .e) .e)) .e)))) .e) .e) .e) _ (by decide +kernel)

theorem r41 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 2), (3, 2, 0, 3), (0, 5, 4, 1), (4, 1, 0, 5), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 1 3 1 (.k 0 5 1 (.k 2 3 4 (.k 0 5 0 (.k 0 1 0 (.k 0 5 3 .e .e) (.k 0 1 0 (.k 0 1 4 (.k 0 4 0 .e .e) .e) .e)) (.k 0 2 2 (.k 0 3 4 .e (.k 0 1 0 (.k 0 4 3 .e .e) .e)) (.k 2 2 4 (.k 1 4 3 (.k 0 3 0 (.k 0 3 5 (.k 0 5 0 (.k 2 1 4 .e .e) .e) .e) .e) (.k 0 2 2 (.k 2 3 5 .e .e) .e)) .e))) .e) (.k 0 2 1 (.k 2 3 4 (.k 3 0 5 (.k 0 1 4 (.k 1 1 0 .e .e) (.k 0 1 0 (.k 1 4 3 .e .e) .e)) (.k 0 3 4 (.k 0 3 5 (.k 3 2 5 .e .e) (.k 0 4 4 (.k 1 1 0 .e .e) .e)) (.k 3 0 5 (.k 0 1 4 (.k 1 4 0 .e .e) (.k 3 3 5 .e .e)) .e))) .e) .e)) .e) _ (by decide +kernel)

theorem r42 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 5), (3, 5, 0, 3), (0, 5, 4, 1), (4, 1, 0, 5), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 2 1 (.k 0 5 1 (.k 3 2 5 (.k 0 5 2 (.k 0 4 2 (.k 2 3 4 .e .e) (.k 0 5 5 (.k 1 1 0 .e .e) .e)) (.k 2 1 4 (.k 0 1 4 (.k 0 1 5 .e .e) (.k 0 1 0 (.k 1 2 5 .e .e) .e)) (.k 2 1 4 (.k 0 5 0 (.k 1 1 5 .e .e) (.k 2 2 4 .e .e)) .e))) .e) (.k 0 5 1 (.k 3 3 4 (.k 2 1 5 (.k 0 4 0 (.k 0 5 3 .e .e) (.k 0 1 0 (.k 0 1 2 .e .e) .e)) (.k 0 4 3 (.k 0 2 3 (.k 0 5 5 (.k 0 1 5 .e .e) .e) (.k 0 5 5 (.k 0 5 0 .e .e) .e)) (.k 2 1 5 (.k 2 3 5 .e (.k 0 5 5 (.k 1 4 0 (.k 0 1 4 .e .e) .e) .e)) .e))) .e) (.k 0 5 1 (.k 0 3 2 (.k 3 2 5 (.k 3 0 2 (.k 1 1 0 (.k 0 4 3 .e .e) .e) .e) (.k 0 3 4 (.k 0 5 2 .e (.k 2 1 3 (.k 0 4 4 .e .e) .e)) (.k 2 3 4 (.k 2 1 3 (.k 1 1 0 (.k 0 2 5 .e .e) .e) .e) .e))) .e) (.k 0 5 1 (.k 3 2 5 (.k 0 1 0 (.k 1 3 4 (.k 0 1 5 (.k 0 3 0 (.k 0 4 2 .e .e) .e) .e) (.k 1 1 4 (.k 0 1 4 (.k 1 2 0 .e .e) .e) .e)) (.k 3 0 2 (.k 1 4 4 (.k 0 1 0 (.k 0 1 4 .e .e) .e) (.k 0 2 5 (.k 0 1 0 .e .e) .e)) (.k 0 4 2 (.k 3 0 5 (.k 0 1 2 (.k 0 5 3 .e .e) .e) (.k 2 4 5 (.k 1 3 4 .e .e) (.k 3 0 2 (.k 1 1 4 (.k 0 5 0 .e (.k 0 2 3 (.k 0 1 0 (.k 0 1 4 (.k 0 3 0 .e .e) .e) .e) .e)) .e) .e))) (.k 2 1 4 (.k 0 5 0 (.k 0 4 0 .e .e) (.k 0 5 0 (.k 0 1 0 (.k 0 2 5 .e .e) .e) .e)) .e)))) .e) .e)))) .e) _ (by decide +kernel)

theorem r43 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 1), (2, 1, 0, 3), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 0 5 (.k 0 4 1 (.k 0 5 1 (.k 3 3 4 (.k 0 1 0 (.k 1 3 5 .e (.k 0 1 5 (.k 0 1 2 (.k 0 4 0 .e .e) .e) .e)) (.k 0 1 4 (.k 0 1 5 (.k 1 2 2 (.k 0 3 5 (.k 0 1 0 (.k 0 3 0 .e .e) .e) .e) (.k 0 2 4 (.k 0 2 5 .e .e) .e)) (.k 0 3 3 (.k 0 1 5 (.k 0 1 0 .e .e) .e) .e)) (.k 3 0 4 (.k 0 1 5 (.k 0 1 2 (.k 0 4 0 .e .e) .e) .e) .e))) .e) .e) .e) (.k 0 0 5 (.k 0 4 1 (.k 0 5 1 (.k 2 2 4 (.k 0 1 0 (.k 0 4 3 (.k 0 2 2 (.k 0 5 0 .e .e) .e) (.k 1 5 2 .e .e)) (.k 0 4 0 (.k 0 4 3 (.k 0 5 0 (.k 0 5 3 .e .e) (.k 1 3 3 (.k 0 5 2 (.k 0 1 0 (.k 0 1 2 .e .e) .e) .e) .e)) (.k 0 2 2 (.k 0 1 5 (.k 0 1 0 .e .e) .e) .e)) (.k 2 1 4 (.k 0 5 0 (.k 0 1 4 (.k 0 2 2 .e .e) .e) .e) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r44 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 4, 1), (4, 1, 0, 3), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 4) (.k 0 0 5 (.k 3 1 4 (.k 0 2 1 (.k 2 2 5 (.k 2 1 2 (.k 0 1 0 (.k 1 4 2 (.k 0 3 0 (.k 0 3 3 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 0 5 3 .e .e) (.k 2 1 2 .e .e)) (.k 2 2 4 (.k 1 1 4 (.k 1 1 0 .e .e) (.k 2 1 2 (.k 0 1 5 (.k 1 3 3 .e .e) .e) .e)) .e))) .e) .e) .e) (.k 0 0 5 (.k 1 3 1 (.k 0 5 1 (.k 2 3 4 (.k 3 3 4 (.k 0 1 0 (.k 0 5 0 .e .e) .e) (.k 0 5 0 (.k 0 1 0 (.k 0 1 5 (.k 0 1 2 (.k 0 3 3 .e .e) .e) .e) (.k 0 1 0 (.k 0 1 4 (.k 0 1 5 .e .e) .e) .e)) (.k 2 2 4 (.k 2 3 5 (.k 0 2 3 (.k 3 0 3 .e .e) .e) .e) .e))) .e) (.k 0 2 1 (.k 2 3 4 (.k 0 1 0 (.k 0 1 4 (.k 0 5 0 .e .e) (.k 0 2 3 (.k 0 4 4 .e .e) .e)) (.k 1 1 5 (.k 0 3 3 .e (.k 0 2 3 (.k 3 3 4 .e .e) .e)) (.k 3 2 5 (.k 0 4 4 .e (.k 0 4 4 (.k 0 4 0 .e .e) .e)) .e))) .e) .e)) .e) .e)) _ (by decide +kernel)

theorem r45 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 4, 2, 1), (2, 1, 0, 4), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 4, 1) (.k 0 5 1 (.k 1 0 2 (.k 0 0 5 (.k 2 2 4 (.k 1 5 4 (.k 1 5 2 .e .e) (.k 3 2 4 (.k 0 1 5 (.k 0 1 0 (.k 3 3 4 .e .e) .e) .e) (.k 2 1 4 (.k 0 5 0 (.k 0 1 5 (.k 0 1 4 (.k 3 2 5 .e .e) .e) .e) (.k 0 1 0 (.k 1 5 2 .e (.k 0 4 4 .e .e)) .e)) .e))) .e) (.k 0 0 3 (.k 3 2 4 (.k 0 1 0 (.k 0 2 3 (.k 0 4 4 .e .e) (.k 0 1 5 (.k 0 2 5 .e .e) .e)) (.k 1 2 2 (.k 2 3 5 .e (.k 2 3 5 .e .e)) (.k 2 2 4 (.k 2 1 2 .e (.k 2 1 2 (.k 3 0 3 .e .e) .e)) .e))) .e) .e)) .e) (.k 0 5 1 (.k 2 0 4 (.k 0 0 3 (.k 3 3 5 (.k 3 0 3 (.k 0 1 0 (.k 1 3 4 (.k 0 1 2 (.k 0 2 2 .e .e) .e) .e) .e) (.k 0 2 3 (.k 0 1 0 (.k 0 2 5 .e .e) (.k 3 0 3 .e .e)) (.k 2 1 5 (.k 2 3 5 (.k 1 2 2 (.k 3 3 4 .e .e) .e) (.k 0 5 4 (.k 1 3 4 (.k 0 1 5 (.k 3 2 4 .e .e) .e) .e) .e)) .e))) .e) .e) .e) .e)) _ (by decide +kernel)

theorem r46 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 2), (2, 2, 0, 3), (0, 4, 4, 1), (4, 1, 0, 4), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 2 1 (.k 0 5 1 (.k 2 2 5 (.k 0 1 0 (.k 1 1 0 (.k 0 5 2 .e .e) (.k 1 5 2 .e .e)) (.k 0 2 4 (.k 3 3 5 .e (.k 3 3 5 .e .e)) (.k 2 2 4 (.k 1 3 3 .e (.k 1 3 3 (.k 0 5 2 (.k 0 1 0 (.k 0 1 5 (.k 2 1 5 .e .e) .e) .e) .e) .e)) .e))) .e) (.k 0 5 1 (.k 2 2 5 (.k 3 0 5 (.k 0 1 4 (.k 0 2 5 .e .e) (.k 0 1 0 (.k 0 3 0 .e .e) .e)) (.k 0 2 4 (.k 0 2 3 (.k 0 4 5 (.k 0 4 0 .e .e) .e) (.k 0 4 5 (.k 0 1 5 .e .e) .e)) (.k 3 0 5 (.k 3 2 5 .e (.k 0 4 5 (.k 1 1 4 (.k 0 5 0 .e .e) .e) .e)) .e))) .e) .e)) .e) _ (by decide +kernel)

theorem r47 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 2, 4), (2, 4, 0, 3), (0, 4, 4, 1), (4, 1, 0, 4), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 2 1 (.k 0 5 1 (.k 2 2 5 (.k 0 4 0 (.k 0 4 3 (.k 0 1 0 (.k 0 1 2 (.k 0 2 5 .e .e) .e) .e) (.k 1 1 0 (.k 0 1 0 (.k 0 1 2 .e .e) .e) .e)) (.k 0 2 5 (.k 0 2 3 (.k 2 3 4 (.k 0 5 0 .e .e) (.k 0 4 0 (.k 1 1 4 .e (.k 0 1 2 (.k 1 1 0 (.k 0 1 5 (.k 0 3 0 .e .e) .e) .e) .e)) .e)) (.k 2 1 2 (.k 0 1 0 (.k 0 4 3 .e .e) .e) (.k 2 1 2 (.k 2 1 5 .e .e) .e))) (.k 2 1 2 (.k 0 1 5 (.k 0 1 0 .e .e) (.k 0 4 5 (.k 0 1 0 (.k 0 1 4 .e .e) .e) .e)) (.k 2 1 2 (.k 0 4 3 (.k 0 1 5 .e .e) (.k 3 0 5 (.k 0 4 3 (.k 1 1 4 (.k 0 3 0 .e .e) .e) .e) .e)) .e)))) .e) .e) .e) _ (by decide +kernel)

theorem r48 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 2), (3, 2, 0, 3), (0, 4, 4, 1), (4, 1, 0, 4), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 1 3 1 (.k 0 5 1 (.k 2 3 4 (.k 0 2 2 (.k 0 3 5 .e (.k 0 1 0 (.k 0 4 3 .e .e) .e)) (.k 0 5 0 (.k 0 1 0 (.k 0 5 3 .e .e) (.k 0 1 0 (.k 0 1 5 (.k 0 4 0 .e .e) .e) .e)) (.k 2 2 4 (.k 1 4 3 (.k 0 3 0 (.k 0 3 4 (.k 0 5 0 (.k 2 1 4 .e .e) .e) .e) .e) (.k 0 2 2 (.k 2 3 5 .e .e) .e)) .e))) .e) (.k 0 2 1 (.k 2 3 4 (.k 0 3 5 (.k 0 3 4 (.k 3 2 4 .e .e) (.k 0 4 5 (.k 1 1 0 .e .e) .e)) (.k 3 0 4 (.k 0 1 5 (.k 1 1 0 .e .e) (.k 0 1 0 (.k 1 4 3 .e .e) .e)) (.k 3 0 4 (.k 0 1 5 (.k 1 4 0 .e .e) (.k 3 3 4 .e .e)) .e))) .e) .e)) .e) _ (by decide +kernel)

theorem r49 {Q : Game → Prop} (h : H 6 2 Q) : (∀ s ∈ [(0, 3, 3, 4), (3, 4, 0, 3), (0, 4, 4, 1), (4, 1, 0, 4), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], Q s) → False :=
  root_sound h (R := []) nofun (0, 0, 5) (.k 0 2 1 (.k 0 5 1 (.k 3 2 4 (.k 0 5 2 (.k 0 4 2 (.k 2 3 4 .e .e) (.k 0 5 4 (.k 1 1 0 .e .e) .e)) (.k 2 1 4 (.k 0 1 5 (.k 0 1 4 .e .e) (.k 0 1 0 (.k 1 2 4 .e .e) .e)) (.k 2 1 4 (.k 0 5 0 (.k 1 1 4 .e .e) (.k 2 2 4 .e .e)) .e))) .e) (.k 0 5 1 (.k 3 3 5 (.k 2 1 5 (.k 0 4 0 (.k 0 5 3 .e .e) (.k 0 1 0 (.k 0 1 2 .e .e) .e)) (.k 0 4 3 (.k 0 2 3 (.k 0 5 4 (.k 0 1 4 .e .e) .e) (.k 0 5 4 (.k 0 5 0 .e .e) .e)) (.k 2 1 5 (.k 2 3 5 .e (.k 0 5 4 (.k 1 4 0 (.k 0 1 5 .e .e) .e) .e)) .e))) .e) (.k 0 5 1 (.k 0 3 2 (.k 0 3 5 (.k 0 5 2 .e (.k 2 1 3 (.k 0 4 5 .e .e) .e)) (.k 3 2 4 (.k 3 0 2 (.k 1 1 0 (.k 0 4 3 .e .e) .e) .e) (.k 2 3 4 (.k 2 1 3 (.k 1 1 0 (.k 0 2 4 .e .e) .e) .e) .e))) .e) (.k 0 5 1 (.k 3 2 4 (.k 0 1 0 (.k 1 3 5 (.k 0 1 4 (.k 0 3 0 (.k 0 4 2 .e .e) .e) .e) (.k 1 1 5 (.k 0 1 5 (.k 1 2 0 .e .e) .e) .e)) (.k 3 0 2 (.k 1 4 5 (.k 0 1 0 (.k 0 1 5 .e .e) .e) (.k 0 2 4 (.k 0 1 0 .e .e) .e)) (.k 0 4 2 (.k 3 0 4 (.k 0 1 2 (.k 0 5 3 .e .e) .e) (.k 2 4 5 (.k 1 3 5 .e .e) (.k 3 0 2 (.k 1 1 4 (.k 0 1 5 (.k 0 3 0 .e .e) (.k 0 5 3 .e .e)) .e) .e))) (.k 2 1 4 (.k 0 5 0 (.k 0 4 0 .e .e) (.k 0 5 0 (.k 0 1 0 (.k 0 2 4 .e .e) .e) .e)) .e)))) .e) .e)))) .e) _ (by decide +kernel)

def refuted : List (List Game) := [[(0, 4, 2, 1), (2, 1, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 4, 2, 5), (2, 5, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 4, 4, 1), (4, 1, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 4, 4, 5), (4, 5, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 4, 5, 1), (5, 1, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 4, 5, 5), (5, 5, 0, 4), (0, 1, 3, 2), (3, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(2, 1, 4, 2), (4, 2, 2, 1), (0, 1, 3, 4), (3, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(2, 1, 5, 2), (5, 2, 2, 1), (0, 1, 3, 4), (3, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(4, 1, 5, 2), (5, 2, 4, 1), (0, 1, 3, 4), (3, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(5, 1, 4, 2), (4, 2, 5, 1), (0, 1, 3, 4), (3, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(2, 1, 4, 2), (4, 2, 2, 1), (0, 1, 3, 5), (3, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(2, 1, 5, 2), (5, 2, 2, 1), (0, 1, 3, 5), (3, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(4, 1, 5, 2), (5, 2, 4, 1), (0, 1, 3, 5), (3, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(5, 1, 4, 2), (4, 2, 5, 1), (0, 1, 3, 5), (3, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 4), (3, 4, 0, 3), (0, 1, 4, 2), (4, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 5), (3, 5, 0, 3), (0, 1, 4, 2), (4, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 4, 3, 5), (3, 5, 0, 4), (0, 1, 4, 2), (4, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 5, 3, 4), (3, 4, 0, 5), (0, 1, 4, 2), (4, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 1), (2, 1, 0, 3), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 5, 1), (5, 1, 0, 3), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 5, 2, 1), (2, 1, 0, 5), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 2), (2, 2, 0, 3), (0, 5, 5, 1), (5, 1, 0, 5), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 5), (2, 5, 0, 3), (0, 5, 5, 1), (5, 1, 0, 5), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 2), (3, 2, 0, 3), (0, 5, 5, 1), (5, 1, 0, 5), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 5), (3, 5, 0, 3), (0, 5, 5, 1), (5, 1, 0, 5), (0, 1, 4, 4), (4, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 1), (2, 1, 0, 3), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 5, 1), (5, 1, 0, 3), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 4, 2, 1), (2, 1, 0, 4), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 2), (2, 2, 0, 3), (0, 4, 5, 1), (5, 1, 0, 4), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 4), (2, 4, 0, 3), (0, 4, 5, 1), (5, 1, 0, 4), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 2), (3, 2, 0, 3), (0, 4, 5, 1), (5, 1, 0, 4), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 4), (3, 4, 0, 3), (0, 4, 5, 1), (5, 1, 0, 4), (0, 1, 4, 5), (4, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 4), (3, 4, 0, 3), (0, 1, 5, 2), (5, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 5), (3, 5, 0, 3), (0, 1, 5, 2), (5, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 4, 3, 5), (3, 5, 0, 4), (0, 1, 5, 2), (5, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 5, 3, 4), (3, 4, 0, 5), (0, 1, 5, 2), (5, 2, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 1), (2, 1, 0, 3), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 4, 1), (4, 1, 0, 3), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 5, 2, 1), (2, 1, 0, 5), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 2), (2, 2, 0, 3), (0, 5, 4, 1), (4, 1, 0, 5), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 5), (2, 5, 0, 3), (0, 5, 4, 1), (4, 1, 0, 5), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 2), (3, 2, 0, 3), (0, 5, 4, 1), (4, 1, 0, 5), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 5), (3, 5, 0, 3), (0, 5, 4, 1), (4, 1, 0, 5), (0, 1, 5, 4), (5, 4, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 1), (2, 1, 0, 3), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 4, 1), (4, 1, 0, 3), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 4, 2, 1), (2, 1, 0, 4), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 2), (2, 2, 0, 3), (0, 4, 4, 1), (4, 1, 0, 4), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 2, 4), (2, 4, 0, 3), (0, 4, 4, 1), (4, 1, 0, 4), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 2), (3, 2, 0, 3), (0, 4, 4, 1), (4, 1, 0, 4), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)], [(0, 3, 3, 4), (3, 4, 0, 3), (0, 4, 4, 1), (4, 1, 0, 4), (0, 1, 5, 5), (5, 5, 0, 1), (2, 0, 3, 1), (3, 1, 2, 0), (0, 2, 1, 3), (1, 3, 0, 2)]]

theorem both {P : List Game → Prop} {a l} (h1 : P a) (h2 : ∀ S ∈ l, P S) : ∀ S ∈ a :: l, P S :=
  List.forall_mem_cons.2 ⟨h1, h2⟩

theorem refuted_ok {Q : Game → Prop} (h : H 6 2 Q) : ∀ S ∈ refuted, (∀ s ∈ S, Q s) → False := by
  unfold refuted
  exact both (r0 h) <| both (r1 h) <| both (r2 h) <| both (r3 h) <| both (r4 h) <| both (r5 h) <| both (r6 h) <| both (r7 h) <| both (r8 h) <| both (r9 h) <| both (r10 h) <| both (r11 h) <| both (r12 h) <| both (r13 h) <| both (r14 h) <| both (r15 h) <| both (r16 h) <| both (r17 h) <| both (r18 h) <| both (r19 h) <| both (r20 h) <| both (r21 h) <| both (r22 h) <| both (r23 h) <| both (r24 h) <| both (r25 h) <| both (r26 h) <| both (r27 h) <| both (r28 h) <| both (r29 h) <| both (r30 h) <| both (r31 h) <| both (r32 h) <| both (r33 h) <| both (r34 h) <| both (r35 h) <| both (r36 h) <| both (r37 h) <| both (r38 h) <| both (r39 h) <| both (r40 h) <| both (r41 h) <| both (r42 h) <| both (r43 h) <| both (r44 h) <| both (r45 h) <| both (r46 h) <| both (r47 h) <| both (r48 h) <| both (r49 h) <| nofun

def perms1 : List Perm := [⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 4, 3, 5], [0, 1, 2, 4, 3, 5]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 5, 3, 4], [0, 1, 2, 4, 5, 3]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 3, 2, 4, 5], [0, 1, 3, 2, 4, 5]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 3, 4, 2, 5], [0, 1, 4, 2, 3, 5]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 3, 5, 2, 4], [0, 1, 4, 2, 5, 3]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 4, 2, 3, 5], [0, 1, 3, 4, 2, 5]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 4, 3, 2, 5], [0, 1, 4, 3, 2, 5]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 4, 5, 2, 3], [0, 1, 4, 5, 2, 3]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 5, 2, 3, 4], [0, 1, 3, 4, 5, 2]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 5, 3, 2, 4], [0, 1, 4, 3, 5, 2]⟩, ⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 5, 4, 2, 3], [0, 1, 4, 5, 3, 2]⟩]

def perms2 : List Perm := [⟨[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 2, 4, 3, 5], [0, 1, 2, 4, 3, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 2, 5, 3, 4], [0, 1, 2, 4, 5, 3], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 3, 2, 4, 5], [0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 3, 4, 2, 5], [0, 1, 4, 2, 3, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 3, 5, 2, 4], [0, 1, 4, 2, 5, 3], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 4, 2, 3, 5], [0, 1, 3, 4, 2, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 4, 3, 2, 5], [0, 1, 4, 3, 2, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 4, 5, 2, 3], [0, 1, 4, 5, 2, 3], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 5, 2, 3, 4], [0, 1, 3, 4, 5, 2], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 5, 3, 2, 4], [0, 1, 4, 3, 5, 2], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩, ⟨[0, 1, 5, 4, 2, 3], [0, 1, 4, 5, 3, 2], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩]

theorem no_5_3 (G : List Game) : ¬ IsCMDRR 5 3 G := fun hG =>
  root_sound (H.of hG) (R := []) nofun (2, 0, 1) t53 [] (by decide +kernel) nofun

theorem no_6_2 (G : List Game) : ¬ IsCMDRR 6 2 G := fun hG => by
  obtain ⟨Q1, h1, s1⟩ := wlog (H.of hG) (2, 0, 1) (0, 2, 1, 3) perms1 [] (by decide +kernel) nofun
  obtain ⟨Q2, h2, s2⟩ := wlog h1 (3, 0, 1) (2, 0, 3, 1) perms2 _ (by decide +kernel) s1
  exact root_sound h2 (refuted_ok h2) (0, 0, 1) t62 _ (by decide +kernel) s2

theorem tournaments_do_not_exist :
    ∀ p ∈ [(5, 3), (6, 2)], ¬ ∃ G, IsCMDRR p.1 p.2 G := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact fun ⟨G, hG⟩ => no_5_3 G hG
  · exact fun ⟨G, hG⟩ => no_6_2 G hG

#print axioms tournaments_do_not_exist
