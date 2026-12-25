import Conjectures.SylverCoinage16.Layers

/-!
# The odd residue argument

After the finite-memory reduction only odd moves, answered by nearby odd moves, matter.
This file isolates the properties of the resulting game and derives a contradiction from them.
-/

namespace SylverCoinage16

open Finset

/-- The position after the opening `16` and the further moves `E`. -/
def pos (E : Set ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure (insert 16 E)

theorem pos_mono {E F : Set ℕ} (h : E ⊆ F) : pos E ≤ pos F :=
  AddSubmonoid.closure_mono (Set.insert_subset_insert h)

theorem mem_pos {E : Set ℕ} {a : ℕ} (h : a ∈ E) : a ∈ pos E :=
  AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ h)

theorem sixteen_mem_pos (E : Set ℕ) : 16 ∈ pos E :=
  AddSubmonoid.subset_closure (Set.mem_insert _ _)

theorem pos_insert (a : ℕ) (E : Set ℕ) : pos (insert a E) = adj (pos E) a := by
  unfold pos adj
  rw [Set.insert_comm, Set.insert_eq, AddSubmonoid.closure_union, sup_comm]

theorem mem_pos_empty {w : ℕ} : w ∈ pos ∅ ↔ 16 ∣ w := by
  unfold pos
  rw [insert_empty_eq, AddSubmonoid.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩

theorem mem_pos_pair {x y w : ℕ} :
    w ∈ pos {x, y} ↔ ∃ c i j : ℕ, w = 16 * c + i * x + j * y := by
  have e : pos {x, y} = adj (adj (pos ∅) x) y := by
    rw [← pos_insert, ← pos_insert, Set.pair_comm]
    simp
  rw [e, mem_adj]
  constructor
  · rintro ⟨s, hs, j, rfl⟩
    obtain ⟨t, ht, i, rfl⟩ := mem_adj.1 hs
    obtain ⟨c, rfl⟩ := mem_pos_empty.1 ht
    exact ⟨c, i, j, rfl⟩
  · rintro ⟨c, i, j, rfl⟩
    exact ⟨16 * c + i * x, mem_adj.2 ⟨16 * c, mem_pos_empty.2 (Dvd.intro c rfl), i, rfl⟩, j, rfl⟩

/-- A position of odd moves all at least `m0`: its odd members are at least `m0`, and its even
members are multiples of sixteen or at least `2 m0`. -/
theorem pos_shape {E : Set ℕ} {m0 : ℕ} (hE : ∀ e ∈ E, Odd e ∧ m0 ≤ e) {w : ℕ} (hw : w ∈ pos E) :
    (w % 2 = 1 → m0 ≤ w) ∧ (w % 2 = 0 → 16 ∣ w ∨ 2 * m0 ≤ w) := by
  unfold pos at hw
  induction hw using AddSubmonoid.closure_induction with
  | mem v hv =>
    rcases hv with rfl | hv
    · exact ⟨by omega, fun _ => Or.inl dvd_rfl⟩
    · have h := hE v hv
      have := Nat.odd_iff.1 h.1
      exact ⟨fun _ => h.2, by omega⟩
  | zero => exact ⟨by omega, fun _ => Or.inl (dvd_zero _)⟩
  | add u v _ _ hu hv =>
    constructor
    · intro h
      rcases (show u % 2 = 1 ∨ v % 2 = 1 by omega) with h' | h'
      · exact le_trans (hu.1 h') (Nat.le_add_right _ _)
      · exact le_trans (hv.1 h') (Nat.le_add_left _ _)
    · intro h
      rcases Nat.mod_two_eq_zero_or_one u with h' | h'
      · have h'' : v % 2 = 0 := by omega
        rcases hu.2 h' with a | a
        · rcases hv.2 h'' with b | b
          · exact Or.inl (Nat.dvd_add a b)
          · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · have h'' : v % 2 = 1 := by omega
        have := hu.1 h'
        have := hv.1 h''
        exact Or.inr (by omega)

/-- The column of a number. -/
abbrev col (w : ℕ) : ZMod 16 := (w : ZMod 16)

theorem col_mem {w : ℕ} (h : Odd w) : col w ∈ oddRes := by
  unfold oddRes col
  rw [mem_filter, ZMod.val_natCast]
  have := Nat.odd_iff.1 h
  exact ⟨mem_univ _, by omega⟩

theorem odd_of_col {w : ℕ} (h : col w ∈ oddRes) : Odd w := by
  unfold oddRes col at h
  rw [mem_filter, ZMod.val_natCast] at h
  rw [Nat.odd_iff]
  omega

theorem unit4 : ∀ c ∈ oddRes, c ^ 4 = 1 := by decide

theorem oddRes_mul : ∀ a ∈ oddRes, ∀ b ∈ oddRes, a * b ∈ oddRes := by decide

theorem oddRes_pow3 : ∀ a ∈ oddRes, a ^ 3 ∈ oddRes := by decide

theorem unit_cancel {c a : ZMod 16} (hc : c ∈ oddRes) : c * (a * c ^ 3) = a := by
  rw [mul_left_comm, ← pow_succ', unit4 c hc, mul_one]

theorem unit_cancel' {c a : ZMod 16} (hc : c ∈ oddRes) : (c * a) * c ^ 3 = a := by
  rw [mul_right_comm, ← pow_succ', unit4 c hc, one_mul]

theorem unit_inj {c a b : ZMod 16} (hc : c ∈ oddRes) (h : c * a = c * b) : a = b := by
  have := congrArg (· * c ^ 3) h
  simpa only [unit_cancel' hc] using this

theorem absorb_of_col {E : Set ℕ} {a w : ℕ} (ha : a ∈ pos E) (h : col w = col a) (hle : a ≤ w) :
    w ∈ pos E := by
  have h' : a ≡ w [MOD 16] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h.symm
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).1 h'
  have : w = a + c • 16 := by rw [smul_eq_mul]; omega
  rw [this]
  exact (pos E).add_mem ha (nsmul_mem (sixteen_mem_pos E) c)

/-- The odd game. `K n i` says that the responder's state `i` can be reached after `n` rounds,
`V n i E` that it can be so reached with the odd moves `E` already made. -/
structure OddGame (σ : Type*) where
  f : σ → ℕ → ℕ
  τ : σ → ℕ → σ
  K : ℕ → σ → Prop
  V : ℕ → σ → Set ℕ → Prop
  X : ℕ
  D : ℕ
  step : ∀ n i x, n < 100 → K n i → Odd x → X ≤ x →
    Odd (f i x) ∧ x ≤ f i x + D ∧ f i x ≤ x + D ∧ K (n + 1) (τ i x)
  pos_step : ∀ n i E x, n < 100 → K n i → V n i E → Odd x → X ≤ x → x ∉ pos E →
    f i x ∉ pos (insert x E) ∧ x ∉ pos (insert (f i x) E) ∧
      V (n + 1) (τ i x) (insert x (insert (f i x) E))
  restart : ∀ n i, K n i → V n i ∅
  isP : ∀ n i E, n ≤ 100 → K n i → V n i E → (∃ e ∈ E, Odd e) → IsP (pos E)

namespace OddGame

variable {σ : Type*} (G : OddGame σ)

/-- All numbers used are at least this large. -/
def big : ℕ := 5 * G.X + 2000 * (G.D + 16)

/-- Testing the parity of the number of unfilled columns in a wide interval. -/
theorem parity (lo hi m0 : ℕ) (U : Finset (ZMod 16)) (hodd : U.card % 2 = 1) (hU : U ⊆ oddRes)
    (n : ℕ) (i : σ) (E : Set ℕ) (hK : G.K n i) (hV : G.V n i E)
    (hn : n + (U.card + 1) / 2 ≤ 100) (hE : ∀ e ∈ E, Odd e ∧ m0 ≤ e) (hX : G.X ≤ lo)
    (hm : m0 + G.D ≤ lo) (hhi : hi + G.D < lo + 2 * m0) (hlen : lo + U.card * (16 + 2 * G.D) ≤ hi)
    (filled : ∀ c ∈ oddRes, c ∉ U → ∃ e ∈ pos E, col e = c ∧ e + G.D ≤ lo)
    (unfilled : ∀ c ∈ U, ∀ z ∈ pos E, col z = c → hi < z) : False := by
  induction hN : U.card using Nat.strong_induction_on generalizing U n i E lo with
  | _ N ih =>
    obtain ⟨c, hc⟩ : U.Nonempty := card_pos.1 (by omega)
    have hlen' : lo + (16 + 2 * G.D) ≤ hi :=
      le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _) hlen
    -- the first number of the column `c` above `lo`
    set x := lo + 1 + (c - col (lo + 1)).val with hx
    have hxv := ZMod.val_lt (c - col (lo + 1))
    have cx : col x = c := by
      unfold col
      rw [hx, Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
    have xodd : Odd x := odd_of_col (cx ▸ hU hc)
    have xpos : x ∉ pos E := fun h => by
      have := unfilled c hc x h cx
      omega
    have hn' : n < 100 := by omega
    have st := G.step n i x hn' hK xodd (by omega)
    have ps := G.pos_step n i E x hn' hK hV xodd (by omega) xpos
    set y := G.f i x with hy
    obtain ⟨yodd, y1, y2, hK'⟩ := st
    obtain ⟨yne, xne, hV'⟩ := ps
    set c' := col y with hc'
    have cc : c' ≠ c := by
      intro e
      rcases le_total x y with h | h
      · exact yne (absorb_of_col (mem_pos (Set.mem_insert _ _)) (by rw [← hc', e, cx]) h)
      · exact xne (absorb_of_col (mem_pos (Set.mem_insert _ _)) (by rw [cx, ← hc', e]) h)
    have c'U : c' ∈ U := by
      by_contra h
      obtain ⟨e, he, ec, el⟩ := filled c' (col_mem yodd) h
      exact yne (pos_mono (Set.subset_insert _ _) (absorb_of_col he (by rw [ec]) (by omega)))
    set U' := (U.erase c).erase c' with hU'
    have card' : U'.card + 2 = U.card := by
      have h1 := card_erase_add_one hc
      have h2 := card_erase_add_one (mem_erase.2 ⟨cc, c'U⟩)
      rw [← hU'] at h2
      omega
    have U'sub : U' ⊆ oddRes := fun d hd => hU (mem_of_mem_erase (mem_of_mem_erase hd))
    set E' := insert x (insert y E) with hE'
    have EE : E ⊆ E' := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    have hE'm : ∀ e ∈ E', Odd e ∧ m0 ≤ e := by
      intro e he
      rcases he with rfl | rfl | he
      · exact ⟨xodd, by omega⟩
      · exact ⟨yodd, by omega⟩
      · exact hE e he
    have mul' : U'.card * (16 + 2 * G.D) + 2 * (16 + 2 * G.D) = U.card * (16 + 2 * G.D) := by
      rw [← card', add_mul]
    refine ih U'.card (by omega) (lo + 16 + 2 * G.D) U' (by omega) U'sub (n + 1) (G.τ i x) E'
      hK' hV' (by omega) hE'm (by omega) (by omega) (by omega) (by omega) ?_ ?_ rfl
    · intro d hd hdU
      by_cases h1 : d = c
      · exact ⟨x, mem_pos (Set.mem_insert _ _), by rw [cx, h1], by omega⟩
      by_cases h2 : d = c'
      · exact ⟨y, mem_pos (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), by rw [h2], by omega⟩
      have : d ∉ U := fun h => hdU (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, h⟩⟩)
      obtain ⟨e, he, ec, el⟩ := filled d hd this
      exact ⟨e, pos_mono EE he, ec, by omega⟩
    · intro d hd z hz hzd
      have hdc' : d ≠ c' := (mem_erase.1 hd).1
      have hdc : d ≠ c := (mem_erase.1 (mem_erase.1 hd).2).1
      have hdU : d ∈ U := (mem_erase.1 (mem_erase.1 hd).2).2
      by_contra hz'
      have zodd : z % 2 = 1 := Nat.odd_iff.1 (odd_of_col (hzd ▸ hU hdU))
      rw [hE', pos_insert, pos_insert] at hz
      obtain ⟨w, hw, a, rfl⟩ := mem_adj.1 hz
      obtain ⟨p, hp, b, rfl⟩ := mem_adj.1 hw
      have shape := pos_shape hE hp
      have xo := Nat.odd_iff.1 xodd
      have yo := Nat.odd_iff.1 yodd
      have low : lo ≤ x + G.D ∧ lo ≤ y + G.D := by omega
      rcases (show a + b = 0 ∨ a + b = 1 ∨ a + b = 2 ∨ 3 ≤ a + b by omega) with h | h | h | h
      · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
        simp only [zero_mul, add_zero] at hzd hz'
        have := unfilled d hdU p hp hzd
        exact hz' this
      · have one : ∃ v, (v = x ∨ v = y) ∧ p + b * y + a * x = p + v := by
          rcases (show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x, Or.inl rfl, by ring⟩
          · exact ⟨y, Or.inr rfl, by ring⟩
        obtain ⟨v, hv, e⟩ := one
        rw [e] at zodd hzd hz'
        have pe : p % 2 = 0 := by rcases hv with rfl | rfl <;> omega
        rcases shape.2 pe with h16 | h2m
        · have : col (p + v) = col v := by
            unfold col
            rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff p 16).2 h16, zero_add]
          rw [this] at hzd
          rcases hv with rfl | rfl
          · exact hdc (hzd.symm.trans cx)
          · exact hdc' hzd.symm
        · have : lo ≤ v + G.D := by rcases hv with rfl | rfl <;> omega
          omega
      · have two : ∃ v w', (v = x ∨ v = y) ∧ (w' = x ∨ w' = y) ∧
            p + b * y + a * x = p + v + w' := by
          rcases (show (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) by omega) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x, x, Or.inl rfl, Or.inl rfl, by ring⟩
          · exact ⟨x, y, Or.inl rfl, Or.inr rfl, by ring⟩
          · exact ⟨y, y, Or.inr rfl, Or.inr rfl, by ring⟩
        obtain ⟨v, w', hv, hw', e⟩ := two
        rw [e] at zodd hz'
        have po : p % 2 = 1 := by
          rcases hv with rfl | rfl <;> rcases hw' with rfl | rfl <;> omega
        have := shape.1 po
        have : lo ≤ v + G.D := by rcases hv with rfl | rfl <;> omega
        have : lo ≤ w' + G.D := by rcases hw' with rfl | rfl <;> omega
        omega
      · have h3 : 3 * (lo - G.D) ≤ (a + b) * (lo - G.D) := Nat.mul_le_mul_right _ h
        have h4 : (a + b) * (lo - G.D) ≤ a * x + b * y := by
          rw [add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
            (Nat.mul_le_mul_left _ (by omega))
        omega

/-- A pair of odd moves forming a P-position over `⟨16⟩`, neither generating the other. -/
structure PairP (a b : ℕ) : Prop where
  isP : IsP (pos {a, b})
  left : a ∉ pos {b}
  right : b ∉ pos {a}

theorem PairP.symm {a b : ℕ} (h : PairP a b) : PairP b a :=
  ⟨by rw [Set.pair_comm]; exact h.isP, h.right, h.left⟩

/-- A number has at most one partner in each column. -/
theorem unique_partner {a b b' : ℕ} (h : PairP a b) (h' : PairP a b') (hc : col b = col b')
    (hb : 2 ≤ b) (hb' : 2 ≤ b') : b = b' := by
  by_contra hne
  wlog hlt : b < b' generalizing b b'
  · exact this h' h hc.symm hb' hb (Ne.symm hne) (by omega)
  have mem' : b' ∈ pos {b} := absorb_of_col (mem_pos rfl) hc.symm hlt.le
  have safe : Safe (pos {a, b'}) b := by
    refine ⟨hb, fun c => ?_⟩
    obtain ⟨k, i, j, e⟩ := mem_pos_pair.1 c
    have hj : j = 0 := by
      by_contra hj
      have : b' ≤ j * b' := Nat.le_mul_of_pos_left _ (by omega)
      omega
    subst hj
    apply h.right
    rw [zero_mul, add_zero] at e
    rw [e]
    refine (pos {a}).add_mem ?_ ?_
    · have := nsmul_mem (sixteen_mem_pos {a}) k
      rwa [smul_eq_mul, mul_comm] at this
    · have := nsmul_mem (mem_pos (E := {a}) rfl) i
      rwa [smul_eq_mul] at this
  refine not_isP_adj h'.isP safe ?_
  have e : adj (pos {a, b'}) b = pos {a, b} := by
    rw [← pos_insert]
    refine le_antisymm ?_ (pos_mono (by
      rintro v (rfl | rfl)
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact Set.mem_insert _ _))
    unfold pos
    rw [AddSubmonoid.closure_le]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with h1 | h1 | h1 | h1 <;> rw [h1]
    · exact sixteen_mem_pos _
    · exact mem_pos (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · exact mem_pos (Set.mem_insert _ _)
    · exact pos_mono (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))) mem'
  rw [e]
  exact h.isP

/-- A pair produced by one round from a reachable state, after `r` rounds in all. -/
structure Node (r x y : ℕ) : Prop where
  xodd : Odd x
  yodd : Odd y
  large : G.big ≤ x
  lt : x < y
  le : y ≤ x + G.D
  pair : PairP x y
  state : ∃ i, G.K r i ∧ G.V r i {x, y}

/-- One round on a large legal input produces a pair. -/
theorem round {n : ℕ} {i : σ} {a : ℕ} (hn : n < 100) (hK : G.K n i) (ha : Odd a) (hX : G.X ≤ a) :
    PairP a (G.f i a) ∧ Odd (G.f i a) ∧ a ≤ G.f i a + G.D ∧ G.f i a ≤ a + G.D ∧
      G.K (n + 1) (G.τ i a) ∧ G.V (n + 1) (G.τ i a) {a, G.f i a} := by
  have st := G.step n i a hn hK ha hX
  have ane : a ∉ pos ∅ := fun c => by
    rw [mem_pos_empty] at c
    have := Nat.odd_iff.1 ha
    omega
  have ps := G.pos_step n i ∅ a hn hK (G.restart n i hK) ha hX ane
  obtain ⟨bodd, h1, h2, hK'⟩ := st
  obtain ⟨p1, p2, hV⟩ := ps
  have e : (insert a (insert (G.f i a) ∅) : Set ℕ) = {a, G.f i a} := by simp
  rw [e] at hV
  have e1 : (insert a ∅ : Set ℕ) = {a} := by simp
  have e2 : (insert (G.f i a) ∅ : Set ℕ) = {G.f i a} := by simp
  rw [e1] at p1
  rw [e2] at p2
  exact ⟨⟨G.isP _ _ _ (by omega) hK' hV ⟨a, Set.mem_insert _ _, ha⟩, p2, p1⟩,
    bodd, h1, h2, hK', hV⟩

theorem Node.ne_one {r x y : ℕ} (h : G.Node r x y) : col y * col x ^ 3 ≠ 1 := by
  intro e
  have cx := col_mem h.xodd
  have : col y = col x := by
    have := congrArg (col x * ·) e
    simpa only [unit_cancel cx, mul_one] using this
  exact h.pair.right (absorb_of_col (mem_pos rfl) this h.lt.le)

/-- The ratio of the two labels of a pair. -/
abbrev ratio (x y : ℕ) : ZMod 16 := col y * col x ^ 3

theorem Node.ratio_mem {r x y : ℕ} (h : G.Node r x y) : ratio x y ∈ oddRes :=
  oddRes_mul _ (col_mem h.yodd) _ (oddRes_pow3 _ (col_mem h.xodd))

theorem Node.col_y {r x y : ℕ} (h : G.Node r x y) : col x * ratio x y = col y :=
  unit_cancel (col_mem h.xodd)

/-- Membership of odd numbers in the position of a pair. -/
theorem Node.mem_iff {r x y : ℕ} (h : G.Node r x y) {v : ℕ} {l : ZMod 16} (hl : l ∈ oddRes)
    (hv : col v = col x * l) :
    v ∈ pos {x, y} ↔ lay (ratio x y) l * x + idx (ratio x y) l * (y - x) ≤ v := by
  set s := ratio x y with hs
  have sm : s ∈ oddRes := h.ratio_mem
  have s1 : s ≠ 1 := h.ne_one
  have cx := col_mem h.xodd
  have cy : col y = col x * s := (h.col_y).symm
  obtain ⟨hh, hj, heq⟩ := first_spec s sm s1 l hl
  set k := lay s l with hk
  set j := idx s l with hj'
  have k7 : k ≤ 7 := by omega
  have hxy := h.lt
  have val : ∀ a b : ℕ, col (a * x + b * y) = col x * (((a + b : ℕ) : ZMod 16) + (s - 1) * b) := by
    intro a b
    unfold col
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    change (a : ZMod 16) * col x + (b : ZMod 16) * col y = _
    rw [cy]
    push_cast
    change _ = col x * _
    ring
  have base : (k - j) * x + j * y = k * x + j * (y - x) := by
    obtain ⟨d, hd⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
    rw [show y - x = d by omega, hd, mul_add, ← add_assoc, ← add_mul, Nat.sub_add_cancel hj]
  have cbase : col (k * x + j * (y - x)) = col v := by
    rw [← base, val, hv, Nat.sub_add_cancel hj, heq]
  constructor
  · intro hm
    obtain ⟨c, a, b, e⟩ := mem_pos_pair.1 hm
    have cv : col v = col (a * x + b * y) := by
      unfold col
      rw [e, add_assoc, Nat.cast_add, (ZMod.natCast_eq_zero_iff (16 * c) 16).2 (Dvd.intro c rfl),
        zero_add]
    have lab : ((a + b : ℕ) : ZMod 16) + (s - 1) * (b : ZMod 16) = l :=
      unit_inj cx (by rw [← val, ← cv, hv])
    have odd : (a + b) % 2 = 1 := by
      have o : v % 2 = 1 := Nat.odd_iff.1 (odd_of_col (by rw [hv]; exact oddRes_mul _ cx _ hl))
      have xo := Nat.odd_iff.1 h.xodd
      have yo := Nat.odd_iff.1 h.yodd
      have e1 : (a * x) % 2 = a % 2 := by rw [Nat.mul_mod, xo, mul_one, Nat.mod_mod]
      have e2 : (b * y) % 2 = b % 2 := by rw [Nat.mul_mod, yo, mul_one, Nat.mod_mod]
      omega
    have expand : a * x + b * y = (a + b) * x + b * (y - x) := by
      obtain ⟨d, hd⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
      rw [show y - x = d by omega, hd]; ring
    have le : k * x + j * (y - x) ≤ (a + b) * x + b * (y - x) := by
      by_cases hab : a + b ≤ 7
      · have mem : a + b ∈ ([1, 3, 5, 7] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
        have m := (first_min s sm _ mem b (by omega)).2
        simp only [lab, ← hk, ← hj'] at m
        rcases m with m | ⟨m1, m2⟩
        · have h1 : (k + 2) * x ≤ (a + b) * x := Nat.mul_le_mul_right _ (by omega)
          have h2 : j * (y - x) ≤ 7 * G.D := Nat.mul_le_mul (by omega) (by have := h.le; omega)
          have h3 : 7 * G.D ≤ 2 * x := by
            have := h.large
            unfold big at this
            omega
          rw [add_mul] at h1
          omega
        · rw [m1]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ m2) _
      · have h1 : 8 * x ≤ (a + b) * x := Nat.mul_le_mul_right _ (by omega)
        have h2 : j * (y - x) ≤ 7 * G.D := Nat.mul_le_mul (by omega) (by have := h.le; omega)
        have h3 : k * x ≤ 7 * x := Nat.mul_le_mul_right _ k7
        have h4 : 7 * G.D ≤ x := by
          have := h.large
          unfold big at this
          omega
        omega
    omega
  · intro hle
    have m : k * x + j * (y - x) ∈ pos {x, y} := by
      refine mem_pos_pair.2 ⟨0, k - j, j, ?_⟩
      rw [mul_zero, zero_add, base]
    exact absorb_of_col m cbase.symm hle

/-- The column of a label is filled by the layer's first number. -/
theorem Node.fill {r x y : ℕ} (h : G.Node r x y) {l : ZMod 16} (hl : l ∈ oddRes) :
    ∃ v ∈ pos {x, y}, col v = col x * l ∧ v ≤ lay (ratio x y) l * x + 7 * G.D ∧
      v = lay (ratio x y) l * x + idx (ratio x y) l * (y - x) := by
  obtain ⟨hh, hj, heq⟩ := first_spec _ h.ratio_mem h.ne_one l hl
  set v := lay (ratio x y) l * x + idx (ratio x y) l * (y - x) with hv
  have cv : col v = col x * l := by
    have cy := h.col_y
    have hxy := h.lt
    have e : col (y - x) = col x * (ratio x y - 1) := by
      unfold col
      rw [Nat.cast_sub h.lt.le]
      change col y - col x = col x * _
      rw [mul_sub, cy, mul_one]
    conv_rhs => rw [← heq]
    unfold col
    rw [hv, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    change _ * col x + _ * col (y - x) = col x * _
    rw [e]; ring
  refine ⟨v, (h.mem_iff G hl cv).2 le_rfl, cv, ?_, rfl⟩
  have : idx (ratio x y) l * (y - x) ≤ 7 * G.D :=
    Nat.mul_le_mul (by omega) (by have := h.le; omega)
  omega

/-- The columns of the labels satisfying a property. -/
def columns (x : ℕ) (L : Finset (ZMod 16)) : Finset (ZMod 16) := L.image (col x * ·)

theorem card_columns {x : ℕ} (hx : Odd x) (L : Finset (ZMod 16)) : (columns x L).card = L.card :=
  card_image_of_injective _ fun _ _ => unit_inj (col_mem hx)

theorem columns_sub {x : ℕ} (hx : Odd x) {L : Finset (ZMod 16)} (hL : L ⊆ oddRes) :
    columns x L ⊆ oddRes := by
  intro c hc
  obtain ⟨l, hl, rfl⟩ := mem_image.1 hc
  exact oddRes_mul _ (col_mem hx) _ (hL hl)

theorem label_of {x : ℕ} (hx : Odd x) {c : ZMod 16} (hc : c ∈ oddRes) :
    ∃ l ∈ oddRes, c = col x * l :=
  ⟨c * col x ^ 3, oddRes_mul _ hc _ (oddRes_pow3 _ (col_mem hx)),
    (unit_cancel (col_mem hx)).symm⟩

/-- The ratios `3` and `11` cannot occur. -/
theorem Node.good {r x y : ℕ} (h : G.Node r x y) (hr : r + 3 ≤ 100) : ratio x y ∈ good := by
  rcases ratio_cases _ h.ratio_mem h.ne_one with hg | hg
  · exact hg
  exfalso
  have bad := bad_layers (ratio x y) (by
    rcases hg with e | e <;> rw [e] <;> decide)
  obtain ⟨i, hK, hV⟩ := h.state
  set L := oddRes.filter fun l => 3 < lay (ratio x y) l with hL
  have big := h.large
  unfold OddGame.big at big
  have hxy := h.lt
  have hle := h.le
  have card : (columns x L).card = 3 := by rw [card_columns h.xodd, bad.1]
  refine G.parity (7 * x / 2) (4 * x) x (columns x L) (by omega)
    (columns_sub h.xodd (filter_subset _ _)) r i {x, y} hK hV (by omega) ?_ (by omega) (by omega)
    (by omega) (by rw [card]; omega) ?_ ?_
  · rintro e (rfl | rfl)
    · exact ⟨h.xodd, le_rfl⟩
    · exact ⟨h.yodd, hxy.le⟩
  · intro c hc hcU
    obtain ⟨l, hl, rfl⟩ := label_of h.xodd hc
    have l3 : lay (ratio x y) l ≤ 3 := by
      by_contra c'
      exact hcU (mem_image_of_mem _ (mem_filter.2 ⟨hl, by omega⟩))
    obtain ⟨v, hv, cv, vle, _⟩ := h.fill G hl
    have : lay (ratio x y) l * x ≤ 3 * x := Nat.mul_le_mul_right _ l3
    exact ⟨v, hv, cv, by omega⟩
  · intro c hc z hz hzc
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hc
    rw [hL, mem_filter] at hl
    have m := (h.mem_iff G hl.1 hzc).1 hz
    have l5 : 5 ≤ lay (ratio x y) l := by
      have := (first_spec _ h.ratio_mem h.ne_one l hl.1).1
      omega
    have : 5 * x ≤ lay (ratio x y) l * x := Nat.mul_le_mul_right _ l5
    omega

/-- **Forcing.** An input just inside layer `k` must be answered inside layer `k`. -/
theorem Node.force {r x y : ℕ} (h : G.Node r x y) (hr : r + 6 ≤ 100) {n : ℕ} {i : σ}
    (hn : n + 6 ≤ 100) (hK : G.K n i) (hV : G.V n i {x, y}) {a : ℕ} {la : ZMod 16}
    (hla : la ∈ oddRes) (ha : col a = col x * la)
    (below : a < lay (ratio x y) la * x + idx (ratio x y) la * (y - x))
    (above : 5 * ((lay (ratio x y) la - 1) * x) + 2 * x ≤ 5 * a) :
    ∃ lb ∈ oddRes, col (G.f i a) = col x * lb ∧ lb ≠ la ∧
      lay (ratio x y) lb = lay (ratio x y) la ∧
      G.f i a < lay (ratio x y) lb * x + idx (ratio x y) lb * (y - x) := by
  set s := ratio x y with hs
  have sg : s ∈ SylverCoinage16.good := h.good G (by omega)
  have sm := h.ratio_mem
  have s1 := h.ne_one
  set k := lay s la with hk
  have big := h.large
  unfold OddGame.big at big
  have hxy := h.lt
  have hle := h.le
  have k1 := (first_spec s sm s1 la hla).1
  rw [← hk] at k1
  have aodd : Odd a := odd_of_col (by rw [ha]; exact oddRes_mul _ (col_mem h.xodd) _ hla)
  have aX : G.X ≤ a := by omega
  have apos : a ∉ pos {x, y} := fun c => by
    exact absurd ((h.mem_iff G hla ha).1 c) (not_le.2 below)
  have st := G.step n i a (by omega) hK aodd aX
  have ps := G.pos_step n i {x, y} a (by omega) hK hV aodd aX apos
  set b := G.f i a with hb
  obtain ⟨bodd, b1, b2, hK'⟩ := st
  obtain ⟨bpos, apos', hV'⟩ := ps
  have bpos2 : b ∉ pos {x, y} := fun c => bpos (pos_mono (Set.subset_insert _ _) c)
  obtain ⟨lb, hlb, cb⟩ := label_of h.xodd (col_mem bodd)
  have ne : lb ≠ la := by
    intro e
    have same : col b = col a := by rw [cb, ha, e]
    rcases le_total a b with c | c
    · exact bpos (absorb_of_col (mem_pos (Set.mem_insert _ _)) same c)
    · exact apos' (absorb_of_col (mem_pos (Set.mem_insert _ _)) same.symm c)
  have bup : b < lay s lb * x + idx s lb * (y - x) := by
    by_contra c
    exact bpos2 ((h.mem_iff G hlb cb).2 (not_lt.1 c))
  have kb1 := (first_spec s sm s1 lb hlb).1
  have jb := (first_spec s sm s1 lb hlb).2.1
  have ja := (first_spec s sm s1 la hla).2.1
  rw [← hk] at ja
  have jbD : idx s lb * (y - x) ≤ 7 * G.D := Nat.mul_le_mul (by omega) (by omega)
  have jaD : idx s la * (y - x) ≤ 7 * G.D := Nat.mul_le_mul (by omega) (by omega)
  have mulk : ∀ p q : ℕ, p ≤ q → p * x ≤ q * x := fun p q c => Nat.mul_le_mul_right _ c
  have kx : (k - 1) * x + x = k * x := by
    rw [← Nat.succ_mul]; congr 1; omega
  -- the answer cannot lie in an earlier layer
  have lbk : k ≤ lay s lb := by
    by_contra c
    have h1 := mulk (lay s lb) (k - 2) (by omega)
    have h2 : (k - 2) * x + 2 * x = k * x := by
      rw [← add_mul]; congr 1; omega
    omega
  have lbeq : lay s lb = k := by
    by_contra c
    have kb : k + 2 ≤ lay s lb := by omega
    have k5 : k ≤ 5 := by omega
    -- parity test just above the layer `k`
    set L := oddRes.filter fun l => k < lay s l ∧ l ≠ lb with hL
    have even := good_layers s sg k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    have cardL : L.card % 2 = 1 := by
      have split : (oddRes.filter fun l => k < lay s l) = insert lb L := by
        ext l
        rw [mem_insert, hL, mem_filter, mem_filter]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases c' : l = lb
          · exact Or.inl c'
          · exact Or.inr ⟨h1, h2, c'⟩
        · rintro (rfl | ⟨h1, h2, _⟩)
          · exact ⟨hlb, by omega⟩
          · exact ⟨h1, h2⟩
      have tot := card_filter_add_card_filter_not (s := oddRes) (fun l => lay s l ≤ k)
      have e : (oddRes.filter fun l => ¬ lay s l ≤ k) = oddRes.filter fun l => k < lay s l := by
        exact filter_congr fun l _ => by omega
      have o8 : oddRes.card = 8 := by decide
      rw [e, split, card_insert_of_notMem (by simp [hL]), o8] at tot
      omega
    have card8 : L.card ≤ 8 := by
      have o8 : oddRes.card = 8 := by decide
      exact o8 ▸ card_filter_le _ _
    have kx5 := mulk k 5 k5
    set lo := k * x + x / 16 with hlo
    set hi := k * x + x / 10 with hhi
    set m0 := 2 * x / 5 - G.D with hm0
    have k0 : x ≤ k * x := by
      have := mulk 1 k (by omega)
      omega
    have alow : m0 + G.D ≤ a ∧ m0 ≤ b := by omega
    set E : Set ℕ := insert a (insert b {x, y}) with hE
    have hEm : ∀ e ∈ E, Odd e ∧ m0 ≤ e := by
      rintro e (rfl | rfl | rfl | rfl)
      · exact ⟨aodd, by omega⟩
      · exact ⟨bodd, by omega⟩
      · exact ⟨h.xodd, by omega⟩
      · exact ⟨h.yodd, by omega⟩
    have sub : ({x, y} : Set ℕ) ⊆ E := (Set.subset_insert _ _).trans (Set.subset_insert _ _)
    refine G.parity lo hi m0 (columns x L) (by rw [card_columns h.xodd]; exact cardL)
      (columns_sub h.xodd (filter_subset _ _)) (n + 1) (G.τ i a) E hK' hV'
      (by rw [card_columns h.xodd]; omega) hEm (by omega) (by omega) (by omega)
      (by
        rw [card_columns h.xodd]
        have := Nat.mul_le_mul_right (16 + 2 * G.D) card8
        omega) ?_ ?_
    · intro c' hc hcU
      obtain ⟨l, hl, rfl⟩ := label_of h.xodd hc
      by_cases c2 : l = lb
      · refine ⟨b, mem_pos (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), by rw [cb, c2], ?_⟩
        omega
      have lk : lay s l ≤ k := by
        by_contra c'
        exact hcU (mem_image_of_mem _ (mem_filter.2 ⟨hl, by omega, c2⟩))
      obtain ⟨v, hv, cv, vle, _⟩ := h.fill G hl
      have vle' : v ≤ lay s l * x + 7 * G.D := vle
      have := mulk _ _ lk
      exact ⟨v, pos_mono sub hv, cv, by omega⟩
    · intro c' hc z hz hzc
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hc
      rw [hL, mem_filter] at hl
      obtain ⟨hl, lk, llb⟩ := hl
      by_contra hz'
      have l2 : k + 2 ≤ lay s l := by
        have := (first_spec s sm s1 l hl).1
        omega
      have lx := mulk _ _ l2
      rw [add_mul] at lx
      have zodd : z % 2 = 1 :=
        Nat.odd_iff.1 (odd_of_col (by rw [hzc]; exact oddRes_mul _ (col_mem h.xodd) _ hl))
      rw [hE, pos_insert, pos_insert] at hz
      obtain ⟨w, hw, α, rfl⟩ := mem_adj.1 hz
      obtain ⟨p, hp, β, rfl⟩ := mem_adj.1 hw
      have hbase : ∀ e ∈ ({x, y} : Set ℕ), Odd e ∧ x ≤ e := by
        rintro e (rfl | rfl)
        · exact ⟨h.xodd, le_rfl⟩
        · exact ⟨h.yodd, hxy.le⟩
      have shape := pos_shape hbase hp
      have ao := Nat.odd_iff.1 aodd
      have bo := Nat.odd_iff.1 bodd
      rcases (show α + β = 0 ∨ α + β = 1 ∨ α + β = 2 ∨ 3 ≤ α + β by omega) with c3 | c3 | c3 | c3
      · obtain ⟨rfl, rfl⟩ : α = 0 ∧ β = 0 := by omega
        simp only [zero_mul, add_zero] at hzc hz'
        have : lay s l * x + idx s l * (y - x) ≤ p := (h.mem_iff G hl hzc).1 hp
        omega
      · have one : ∃ v, (v = a ∨ v = b) ∧ p + β * b + α * a = p + v := by
          rcases (show (α = 1 ∧ β = 0) ∨ (α = 0 ∧ β = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a, Or.inl rfl, by ring⟩
          · exact ⟨b, Or.inr rfl, by ring⟩
        obtain ⟨v, hv, e⟩ := one
        rw [e] at zodd hzc hz'
        have pe : p % 2 = 0 := by rcases hv with rfl | rfl <;> omega
        rcases shape.2 pe with h16 | h2m
        · have : col (p + v) = col v := by
            unfold col
            rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff p 16).2 h16, zero_add]
          rw [this] at hzc
          rcases hv with rfl | rfl
          · have e' : l = la := unit_inj (col_mem h.xodd) (hzc.symm.trans ha)
            rw [e', ← hk] at lk
            omega
          · exact llb (unit_inj (col_mem h.xodd) (hzc.symm.trans cb))
        · have : a ≤ v + G.D := by rcases hv with rfl | rfl <;> omega
          omega
      · have two : ∃ v w', (v = a ∨ v = b) ∧ (w' = a ∨ w' = b) ∧
            p + β * b + α * a = p + v + w' := by
          rcases (show (α = 2 ∧ β = 0) ∨ (α = 1 ∧ β = 1) ∨ (α = 0 ∧ β = 2) by omega) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a, a, Or.inl rfl, Or.inl rfl, by ring⟩
          · exact ⟨a, b, Or.inl rfl, Or.inr rfl, by ring⟩
          · exact ⟨b, b, Or.inr rfl, Or.inr rfl, by ring⟩
        obtain ⟨v, w', hv, hw', e⟩ := two
        rw [e] at zodd hz'
        have po : p % 2 = 1 := by
          rcases hv with rfl | rfl <;> rcases hw' with rfl | rfl <;> omega
        have := shape.1 po
        have : a ≤ v + G.D := by rcases hv with rfl | rfl <;> omega
        have : a ≤ w' + G.D := by rcases hw' with rfl | rfl <;> omega
        omega
      · have h3 : 3 * (a - G.D) ≤ (α + β) * (a - G.D) := Nat.mul_le_mul_right _ c3
        have h4 : (α + β) * (a - G.D) ≤ α * a + β * b := by
          rw [add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
            (Nat.mul_le_mul_left _ (by omega))
        omega
  exact ⟨lb, hlb, cb, ne, lbeq, bup⟩

theorem node_below {n : ℕ} {i : σ} {a : ℕ} (hn : n < 100) (hK : G.K n i) (ha : Odd a)
    (large : G.big + G.D ≤ a) (lt : G.f i a < a) : G.Node (n + 1) (G.f i a) a := by
  have X : G.X ≤ a := by unfold OddGame.big at large; omega
  obtain ⟨p, bodd, h1, h2, hK', hV⟩ := G.round hn hK ha X
  exact ⟨bodd, ha, by omega, lt, h1, p.symm, _, hK', by rwa [Set.pair_comm]⟩

/-- An input just below a member of a pair, in its column, is answered in the other column. -/
theorem force_one {r x y : ℕ} (h : G.Node r x y) (hr : r + 6 ≤ 100) {n : ℕ} {i : σ}
    (hn : n + 6 ≤ 100) (hK : G.K n i) (hV : G.V n i {x, y}) {v w z : ℕ}
    (hw : w = x ∧ z = y ∨ w = y ∧ z = x) (cv : col v = col w) (lt : v < w) (low : 2 * x ≤ 5 * v) :
    col (G.f i v) = col z ∧ G.f i v < z := by
  set s := ratio x y with hs
  have sm : s ∈ oddRes := h.ratio_mem
  have s1 : s ≠ 1 := h.ne_one
  have cx := col_mem h.xodd
  have one_mem : (1 : ZMod 16) ∈ oddRes := by decide
  obtain ⟨f1, fs⟩ := first_one s sm s1
  have l1 : lay s 1 = 1 ∧ idx s 1 = 0 := by unfold lay idx; rw [f1]; exact ⟨rfl, rfl⟩
  have ls : lay s s = 1 ∧ idx s s = 1 := by unfold lay idx; rw [fs]; exact ⟨rfl, rfl⟩
  have hxy := h.lt
  have thr1 : lay s 1 * x + idx s 1 * (y - x) = x := by
    rw [l1.1, l1.2, one_mul, zero_mul, add_zero]
  have thrs : lay s s * x + idx s s * (y - x) = y := by
    rw [ls.1, ls.2, one_mul, one_mul]; omega
  have cxy : col y = col x * s := (h.col_y).symm
  have key : ∀ la ∈ oddRes, lay s la = 1 → col v = col x * la →
      v < lay s la * x + idx s la * (y - x) →
      ∃ lb, (lb = 1 ∨ lb = s) ∧ lb ≠ la ∧ col (G.f i v) = col x * lb ∧
        G.f i v < lay s lb * x + idx s lb * (y - x) := by
    intro la hla l1a ca below
    obtain ⟨lb, hlb, cb, ne, lbl, blt⟩ := h.force G hr hn hK hV hla ca below (by
      change 5 * ((lay s la - 1) * x) + 2 * x ≤ 5 * v
      rw [l1a]; omega)
    change lay s lb = lay s la at lbl
    rw [l1a] at lbl
    exact ⟨lb, (lay_one s sm s1 lb hlb).1 lbl, ne, cb, blt⟩
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨lb, hlb, ne, cb, blt⟩ := key 1 one_mem l1.1 (by rw [cv, mul_one]) (by rwa [thr1])
    have e : lb = s := hlb.resolve_left ne
    subst e
    exact ⟨by rw [cb, cxy], by rwa [thrs] at blt⟩
  · obtain ⟨lb, hlb, ne, cb, blt⟩ := key s sm ls.1 (by rw [cv, cxy]) (by rwa [thrs])
    have e : lb = 1 := hlb.resolve_right ne
    subst e
    exact ⟨by rw [cb, mul_one], by rwa [thr1] at blt⟩

theorem le_sub_of_col {v w : ℕ} (h : col v = col w) (lt : v < w) : v + 16 ≤ w := by
  have h' : v ≡ w [MOD 16] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' lt.le).1 h'
  rcases Nat.eq_zero_or_pos c with rfl | hc'
  · omega
  omega

/-- **The downward step.** The upper member of a pair can be lowered within its column, keeping
the column of the lower member and not decreasing the difference. -/
theorem down {r x y : ℕ} (h : G.Node r x y) (hr : r + 7 ≤ 100) {a : ℕ} (ca : col a = col y)
    (lt : a < y) (low : 2 * x ≤ 5 * a) (large : G.big + G.D ≤ a) :
    ∃ b, G.Node (r + 1) b a ∧ col b = col x ∧ y - x ≤ a - b := by
  obtain ⟨i, hK, hV⟩ := h.state
  have aodd : ∀ v : ℕ, col v = col y → Odd v := fun v cv =>
    odd_of_col (cv ▸ col_mem h.yodd)
  have first : ∀ v : ℕ, col v = col y → v < y → 2 * x ≤ 5 * v →
      col (G.f i v) = col x ∧ G.f i v < x := fun v cv vlt vlow =>
    G.force_one h (by omega) (n := r) (by omega) hK hV (Or.inr ⟨rfl, rfl⟩) cv vlt vlow
  have dec : ∀ m v : ℕ, y - v = m → col v = col y → v < y → a ≤ v → G.f i v + (y - v) ≤ x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hm cv vlt av
      have v16 := le_sub_of_col cv vlt
      obtain ⟨cb, blt⟩ := first v cv vlt (by omega)
      have b16 := le_sub_of_col cb blt
      by_cases top : v + 16 = y
      · omega
      -- compare with the next input above
      have cv' : col (v + 16) = col y := by
        unfold col
        rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff 16 16).2 dvd_rfl, add_zero]
        exact cv
      have vlt' : v + 16 < y := by
        have := le_sub_of_col cv vlt
        omega
      have prev := ih (y - (v + 16)) (by omega) (v + 16) rfl cv' vlt' (by omega)
      set w := v + 16 with hw
      obtain ⟨cbw, bltw⟩ := first w cv' vlt' (by omega)
      have vX : G.X ≤ w := by unfold OddGame.big at large; omega
      obtain ⟨pw, bodd, d1, d2, hK', hV'⟩ :=
        G.round (a := w) (n := r) (by omega) hK (aodd w cv') vX
      set bw := G.f i w with hbw
      have ne : bw ≠ w := fun e => pw.left (by rw [e]; exact mem_pos rfl)
      -- the second input in the position of the pair `(w, bw)`
      have second : col (G.f (G.τ i w) v) = col bw ∧ G.f (G.τ i w) v < bw := by
        have cvw : col v = col w := cv.trans cv'.symm
        have vw : v < w := by omega
        rcases lt_or_gt_of_ne ne with c | c
        · have node : G.Node (r + 1) bw w :=
            ⟨bodd, aodd w cv', by omega, c, d1, pw.symm, _, hK', by rwa [Set.pair_comm]⟩
          exact G.force_one node (by omega) (n := r + 1) (by omega) hK'
            (by rwa [Set.pair_comm]) (Or.inr ⟨rfl, rfl⟩) cvw vw (by omega)
        · have node : G.Node (r + 1) w bw :=
            ⟨aodd w cv', bodd, by omega, c, d2, pw, _, hK', hV'⟩
          exact G.force_one node (by omega) (n := r + 1) (by omega) hK' hV'
            (Or.inl ⟨rfl, rfl⟩) cvw vw (by omega)
      have vX' : G.X ≤ v := by unfold OddGame.big at large; omega
      have p1 := (G.round (a := v) (n := r + 1) (by omega) hK' (aodd v cv) vX')
      have p2 := (G.round (a := v) (n := r) (by omega) hK (aodd v cv) vX')
      have big : 2 ≤ G.f (G.τ i w) v ∧ 2 ≤ G.f i v := by
        have := p1.2.2.1
        have := p2.2.2.1
        unfold OddGame.big at large
        omega
      have e := unique_partner p1.1 p2.1 (second.1.trans (cbw.trans cb.symm)) big.1 big.2
      have : G.f i v < bw := e ▸ second.2
      have := le_sub_of_col (cb.trans cbw.symm) this
      omega
  have m := dec (y - a) a rfl ca lt le_rfl
  obtain ⟨cb, blt⟩ := first a ca lt low
  have hxy := h.lt
  have ba : G.f i a < a := by omega
  exact ⟨_, G.node_below (n := r) (by omega) hK (aodd a ca) large ba, cb, by omega⟩

/-- Iterating the downward step reaches any smaller target in the column of the upper member. -/
theorem descend {t : ℕ} (large : G.big + G.D ≤ t) : ∀ k r x y : ℕ, G.Node r x y →
    r + k + 7 ≤ 100 → col t = col y → t < y → 2 * x ≤ 5 * t * 2 ^ k →
    ∃ r' b, G.Node r' b t ∧ col b = col x ∧ y - x ≤ t - b := by
  intro k
  induction k with
  | zero =>
    intro r x y h hr ct lt le
    rw [pow_zero, mul_one] at le
    obtain ⟨b, hb, cb, d⟩ := G.down h (by omega) ct lt (by omega) large
    exact ⟨_, b, hb, cb, d⟩
  | succ k ih =>
    intro r x y h hr ct lt le
    by_cases direct : 2 * x ≤ 5 * t
    · obtain ⟨b, hb, cb, d⟩ := G.down h (by omega) ct lt direct large
      exact ⟨_, b, hb, cb, d⟩
    have hxy := h.lt
    set a := x / 2 - (col (x / 2) - col y).val with ha
    have hv := ZMod.val_lt (col (x / 2) - col y)
    have big := h.large
    unfold OddGame.big at big
    have ca : col a = col y := by
      unfold col
      rw [ha, Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
      exact sub_sub_cancel _ _
    have ta : t < a := by
      unfold OddGame.big at large
      omega
    obtain ⟨b, hb, cb, d⟩ := G.down h (by omega) ca (by omega) (by omega)
      (by omega)
    have blt := hb.lt
    have le' : 2 * b ≤ 5 * t * 2 ^ k := by
      rw [pow_succ, ← mul_assoc] at le
      omega
    obtain ⟨r', b', hb', cb', d'⟩ := ih (r + 1) b a hb (by omega) (ct.trans ca.symm) ta le'
    exact ⟨r', b', hb', cb'.trans cb, by omega⟩

/-- **The upward step.** -/
theorem up {r x y : ℕ} (h : G.Node r x y) (hr : r + 6 ≤ 100) (large : G.big + G.D ≤ x) :
    ∃ m ∈ moves (ratio x y), ∃ x' y', G.Node (r + 1) x' y' ∧ col x' = col x * m.1 ∧
      ratio x' y' = m.2.1 ∧ 1 ≤ m.2.2 ∧ m.2.2 * (y - x) ≤ y' - x' ∧ 2 * x ≤ x' ∧ x' ≤ 8 * x := by
  set s := ratio x y with hs
  have sg : s ∈ SylverCoinage16.good := h.good G (by omega)
  have sm : s ∈ oddRes := h.ratio_mem
  have s1 : s ≠ 1 := h.ne_one
  have cx := col_mem h.xodd
  obtain ⟨hk, top, laytop, maxtop⟩ := star_spec s sg
  set k := (star s).1 with hk'
  set l := (star s).2 with hl'
  have k37 : 3 ≤ k ∧ k ≤ 7 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  have hxy := h.lt
  have hle := h.le
  have big := h.large
  unfold OddGame.big at big
  obtain ⟨v, _, cv, _, ve⟩ := h.fill G top
  change v = lay s l * x + idx s l * (y - x) at ve
  rw [laytop] at ve
  have jl := (first_spec s sm s1 l top).2.1
  rw [laytop] at jl
  have jD : idx s l * (y - x) ≤ 7 * G.D := Nat.mul_le_mul (by omega) (by omega)
  have k3 : 3 * x ≤ k * x := Nat.mul_le_mul_right _ k37.1
  have k7 : k * x ≤ 7 * x := Nat.mul_le_mul_right _ k37.2
  set a := v - 16 with ha
  have ca : col a = col x * l := by
    rw [← cv]
    unfold col
    rw [ha, Nat.cast_sub (by omega), (ZMod.natCast_eq_zero_iff 16 16).2 dvd_rfl, sub_zero]
  have aodd : Odd a := odd_of_col (by rw [ca]; exact oddRes_mul _ cx _ top)
  obtain ⟨i, hK, hV⟩ := h.state
  have kx : (k - 1) * x + x = k * x := by
    rw [← Nat.succ_mul]; congr 1; omega
  obtain ⟨lb, hlb, cb, ne, lbl, blt⟩ := h.force G hr hr hK hV top ca (by
      change a < lay s l * x + idx s l * (y - x)
      rw [laytop]; omega) (by
      change 5 * ((lay s l - 1) * x) + 2 * x ≤ 5 * a
      rw [laytop]; omega)
  change lay s lb = lay s l at lbl
  rw [laytop] at lbl
  change G.f i a < lay s lb * x + idx s lb * (y - x) at blt
  rw [lbl] at blt
  have jlt := maxtop lb hlb lbl ne
  set b := G.f i a with hb
  -- the threshold of the answering column
  obtain ⟨w, _, cw, _, we⟩ := h.fill G hlb
  change w = lay s lb * x + idx s lb * (y - x) at we
  rw [lbl] at we
  have b16 := le_sub_of_col (cb.trans cw.symm) (by omega : b < w)
  have gap : (idx s l - idx s lb) * (y - x) ≤ a - b := by
    rw [Nat.sub_mul]
    have : idx s lb * (y - x) ≤ idx s l * (y - x) := Nat.mul_le_mul_right _ jlt.le
    omega
  have gpos : y - x ≤ (idx s l - idx s lb) * (y - x) := Nat.le_mul_of_pos_left _ (by omega)
  have ba : b < a := by omega
  have alarge : G.big + G.D ≤ a := by
    unfold OddGame.big at large ⊢
    omega
  have node := G.node_below (n := r) (by omega) hK aodd alarge ba
  have aX : G.X ≤ a := by unfold OddGame.big at alarge; omega
  have st := G.step r i a (by omega) hK aodd aX
  rw [← hb] at st node
  refine ⟨_, mem_moves hlb lbl ne, b, a, node, cb, ?_, Nat.sub_pos_of_lt jlt, gap, ?_,
    show b ≤ 8 * x by omega⟩
  · change col a * col b ^ 3 = l * lb ^ 3
    rw [ca, cb, mul_pow, mul_mul_mul_comm, ← pow_succ', unit4 _ cx, one_mul]
  · have := st.2.1
    unfold OddGame.big at large
    omega

/-- Following the walk through the layers until a pair repeats in a usable way. -/
theorem follow : ∀ (fuel : ℕ) (hist : List ((ZMod 16 × ZMod 16) × Bool)) (r x y : ℕ),
    G.Node r x y → G.big + G.D ≤ x → r + fuel + 6 ≤ 100 →
    walk fuel hist (col x) (ratio x y) = true →
    (∀ e ∈ hist, ∃ r0 u v, G.Node r0 u v ∧ G.big + G.D ≤ u ∧ (col u, col v) = e.1 ∧
      v - u ≤ y - x ∧ (e.2 = true → v - u < y - x) ∧ v < x ∧ x ≤ 8 ^ hist.length * u) →
    ∃ r1 r2 u v x' y', G.Node r1 u v ∧ G.Node r2 x' y' ∧ G.big + G.D ≤ u ∧ r2 ≤ r + fuel ∧
      v < x' ∧ x' ≤ 8 ^ (hist.length + fuel) * u ∧
      (col x' = col v ∧ col y' = col u ∨
        col x' = col u ∧ col y' = col v ∧ v - u < y' - x') := by
  intro fuel
  have done : ∀ (hist : List ((ZMod 16 × ZMod 16) × Bool)) (r x y : ℕ), G.Node r x y →
      hit hist (col x, col x * ratio x y) = true →
      (∀ e ∈ hist, ∃ r0 u v, G.Node r0 u v ∧ G.big + G.D ≤ u ∧ (col u, col v) = e.1 ∧
        v - u ≤ y - x ∧ (e.2 = true → v - u < y - x) ∧ v < x ∧ x ≤ 8 ^ hist.length * u) →
      ∀ n, ∃ r1 r2 u v x' y', G.Node r1 u v ∧ G.Node r2 x' y' ∧ G.big + G.D ≤ u ∧ r2 ≤ r + n ∧
        v < x' ∧ x' ≤ 8 ^ (hist.length + n) * u ∧
        (col x' = col v ∧ col y' = col u ∨
          col x' = col u ∧ col y' = col v ∧ v - u < y' - x') := by
    intro hist r x y h hh inv n
    have cur : col x * ratio x y = col y := h.col_y
    rw [cur] at hh
    unfold hit at hh
    obtain ⟨e, he, p⟩ := List.any_eq_true.1 hh
    obtain ⟨r0, u, v, hn, ul, ce, _, strict, vx, xu⟩ := inv e he
    have xu' : x ≤ 8 ^ (hist.length + n) * u :=
      xu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
    refine ⟨r0, r, u, v, x, y, hn, h, ul, by omega, vx, xu', ?_⟩
    rw [← ce] at p
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at p
    rcases p with ⟨p1, p2⟩ | ⟨p1, p2⟩
    · exact Or.inl ⟨p1.symm, p2.symm⟩
    · rw [Prod.mk.injEq] at p1
      obtain ⟨q1, q2⟩ := p1
      exact Or.inr ⟨q1.symm, q2.symm, strict p2⟩
  induction fuel with
  | zero =>
    intro hist r x y h _ _ w inv
    rw [walk] at w
    exact done hist r x y h w inv 0
  | succ fuel ih =>
    intro hist r x y h large hr w inv
    rw [walk, Bool.or_eq_true] at w
    rcases w with w | w
    · exact done hist r x y h w inv (fuel + 1)
    obtain ⟨m, hm, x', y', h', cx', rt, g1, gap, x2, x8⟩ := G.up h (by omega) large
    rw [List.all_eq_true] at w
    have w' := w m hm
    have cur : col x * ratio x y = col y := h.col_y
    rw [cur, ← cx', ← rt] at w'
    have hxy := h.lt
    have hle := h.le
    have big := h.large
    unfold OddGame.big at big
    have grow : y - x ≤ y' - x' := le_trans (Nat.le_mul_of_pos_left _ g1) gap
    have strictg : 1 < m.2.2 → y - x < y' - x' := fun c => by
      have : 2 * (y - x) ≤ m.2.2 * (y - x) := Nat.mul_le_mul_right _ c
      omega
    obtain ⟨r1, r2, u, v, x'', y'', n1, n2, ul, rb, vx, xb, fin⟩ :=
      ih _ (r + 1) x' y' h' (by omega) (by omega) w' (by
        intro e he
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        simp only [List.length_map, List.length_cons, Bool.or_eq_true, decide_eq_true_eq]
        rcases List.mem_cons.1 he0 with rfl | he0
        · refine ⟨r, x, y, h, large, rfl, grow, fun c => ?_, by omega, ?_⟩
          · rcases c with c | c
            · exact absurd c Bool.false_ne_true
            · exact strictg c
          · exact x8.trans (Nat.mul_le_mul_right _
              (by simpa using Nat.pow_le_pow_right (n := 8) (by omega) (Nat.succ_pos hist.length)))
        · obtain ⟨r0, u, v, hn, ul, ce, le, strict, vx, xu⟩ := inv e0 he0
          refine ⟨r0, u, v, hn, ul, ce, le.trans grow, fun c => ?_, by omega, ?_⟩
          · rcases c with c | c
            · exact lt_of_lt_of_le (strict c) grow
            · exact lt_of_le_of_lt le (strictg c)
          · rw [pow_succ', mul_assoc]
            exact x8.trans (Nat.mul_le_mul_left _ xu))
    refine ⟨r1, r2, u, v, x'', y'', n1, n2, ul, by omega, vx, ?_, fin⟩
    simp only [List.length_map, List.length_cons] at xb
    rwa [show hist.length + (fuel + 1) = hist.length + 1 + fuel by omega]

/-- **The odd game does not exist.** No state is reachable within four rounds. -/
theorem false {n : ℕ} {i : σ} (hn : n ≤ 4) (hK : G.K n i) : False := by
  set a := 2 * (G.big + G.D) + 1 with ha
  have aodd : Odd a := ⟨_, ha⟩
  have aX : G.X ≤ a := by unfold OddGame.big at ha; omega
  have large : G.big + G.D + G.D ≤ a := by unfold OddGame.big at ha ⊢; omega
  obtain ⟨p, bodd, d1, d2, hK', hV⟩ := G.round (n := n) (by omega) hK aodd aX
  have ne : G.f i a ≠ a := fun e => p.left (by rw [e]; exact mem_pos rfl)
  obtain ⟨x, y, h, xl⟩ : ∃ x y, G.Node (n + 1) x y ∧ G.big + G.D ≤ x := by
    rcases lt_or_gt_of_ne ne with c | c
    · exact ⟨_, _, ⟨bodd, aodd, by omega, c, d1, p.symm, _, hK', by rwa [Set.pair_comm]⟩,
        by omega⟩
    · exact ⟨_, _, ⟨aodd, bodd, by omega, c, d2, p, _, hK', hV⟩, by omega⟩
  have w := walk_all (col x) (col_mem h.xodd) (ratio x y) (h.good G (by omega))
  obtain ⟨r1, r2, u, v, x', y', n1, n2, ul, rb, vx, xb, fin⟩ :=
    G.follow 20 [] (n + 1) x y h xl (by omega) w (by simp)
  rw [List.length_nil, zero_add] at xb
  have e60 : (8 : ℕ) ^ 20 = 2 ^ 60 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  rw [e60] at xb
  have uv := n1.lt
  have xy := n2.lt
  have bound : ∀ t, u ≤ t → 2 * x' ≤ 5 * t * 2 ^ 60 := by
    intro t ht
    have h1 : 2 ^ 60 * u ≤ 2 ^ 60 * t := Nat.mul_le_mul_left _ ht
    have h2 : 5 * t * 2 ^ 60 = 5 * (2 ^ 60 * t) := by
      rw [mul_assoc, mul_comm t]
    rw [h2]
    omega
  have two : ∀ z, G.big ≤ z → 2 ≤ z := fun z hz => by unfold OddGame.big at hz; omega
  have vl : G.big + G.D ≤ v := by omega
  rcases fin with ⟨c1, c2⟩ | ⟨c1, c2, gap⟩
  · obtain ⟨_, b, hb, cb, _⟩ := G.descend (t := u) ul 60 r2 x' y' n2 (by omega) c2.symm
      (by omega) (bound u le_rfl)
    have blt := hb.lt
    have e := unique_partner hb.pair.symm n1.pair (cb.trans c1) (two b hb.large)
      (two v (by omega))
    omega
  · obtain ⟨_, b, hb, cb, d⟩ := G.descend (t := v) vl 60 r2 x' y' n2 (by omega) c2.symm
      (by omega) (bound v uv.le)
    have blt := hb.lt
    have e := unique_partner hb.pair.symm n1.pair.symm (cb.trans c1) (two b hb.large)
      (two u n1.large)
    omega

end OddGame

end SylverCoinage16
