import Conjectures.SylverCoinage16.Columns

/-!
# The restriction on the gcd for `g⟨2, b⟩`
-/

namespace SylverCoinage16

open Filter Finset

variable {g b : ℕ}

/-- The position `g⟨2, b⟩`. -/
abbrev two (g b : ℕ) : AddSubmonoid ℕ := AddSubmonoid.closure {g * 2, g * b}

theorem two_mem_left : g * 2 ∈ two g b := AddSubmonoid.subset_closure (by simp)

theorem two_mem_right : g * b ∈ two g b := AddSubmonoid.subset_closure (by simp)

theorem two_pos (hg : 0 < g) : ∃ s ∈ two g b, 0 < s :=
  ⟨g * 2, two_mem_left, by omega⟩

theorem gg_two (hb : b % 2 = 1) : gg (two g b) = g :=
  gg_scaled ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))

theorem mm_two (hg : 0 < g) (hb : 2 < b) : mm (two g b) = g * 2 :=
  mm_scaled hg (by omega) hb

/-- An element of `g⟨2, b⟩` is either a multiple of `2g` or at least `g b`. -/
theorem two_elem {s : ℕ} (hs : s ∈ two g b) : g * 2 ∣ s ∨ g * b ≤ s := by
  obtain ⟨k, hk, rfl⟩ := mem_scaled.1 hs
  obtain ⟨p, q, rfl⟩ := mem_pair.1 hk
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · left
    exact ⟨p, by ring⟩
  · right
    refine Nat.mul_le_mul_left g (le_trans ?_ (Nat.le_add_left _ _))
    exact Nat.le_mul_of_pos_left b hq

variable {P : Pairing (two g b)}

/-- Each nonzero fixed residue has a single starting class modulo `2g`. -/
theorem one_start (hg : 0 < g) (hb : b % 2 = 1) (hb3 : 2 < b) (T : Tau P)
    (r : ZMod (gg (two g b))) (hr : r ≠ 0) (hfix : T.τ r = r) :
    ∃ X, ∀ x y : ℕ, X ≤ x → X ≤ y → (x : ZMod (gg (two g b))) = r →
      (y : ZMod (gg (two g b))) = r → x < P.π x → y < P.π y → x % (g * 2) = y % (g * 2) := by
  have hS := two_pos (b := b) hg
  obtain ⟨A, _, hc, hev⟩ := half P hS T r hr hfix
  have h := card_lifts hS r
  have h2 : (lifts hS r).card = 2 :=
    Nat.eq_of_mul_eq_mul_left (gg_pos hS) (h.trans (by rw [mm_two hg hb3, gg_two hb]))
  have h1 : A.card = 1 := by omega
  obtain ⟨i, hi⟩ := card_eq_one.1 h1
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  refine ⟨X, fun x y hx hy cx cy sx sy => ?_⟩
  have e1 := (hX x hx cx).1 sx
  have e2 := (hX y hy cy).1 sy
  rw [hi, mem_singleton] at e1 e2
  have := e1.trans e2.symm
  rw [ZMod.natCast_eq_natCast_iff, mm_two hg hb3] at this
  exact this

/-- On a moved residue the pairing is a single translation. -/
theorem delta (hg : 0 < g) (hb : b % 2 = 1) (hb3 : 2 < b) (T : Tau P)
    (r : ZMod (gg (two g b))) (hr : r ≠ 0) (hne : T.τ r ≠ r) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ᶠ x : ℕ in atTop, (x : ZMod (gg (two g b))) = r → (P.π x : ℤ) = x + c := by
  have hS := two_pos (b := b) hg
  have := neZero_mm hS
  have hgg := gg_two (g := g) hb
  have hmm := mm_two hg hb3
  have D : ∀ i : ZMod (mm (two g b)), ∃ c : ℤ, φ hS i ≠ 0 → T.τ (φ hS i) ≠ φ hS i →
      ∀ᶠ x : ℕ in atTop, (x : ZMod (mm (two g b))) = i → (P.π x : ℤ) = x + c := by
    intro i
    by_cases h : φ hS i ≠ 0 ∧ T.τ (φ hS i) ≠ φ hS i
    · obtain ⟨c, hc⟩ := delta_class P hS T i h.1 h.2
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose D hD using D
  have all : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg (two g b))) ≠ 0 → T.τ x ≠ x →
      (P.π x : ℤ) = x + D x := by
    have : ∀ᶠ x : ℕ in atTop, ∀ i : ZMod (mm (two g b)), φ hS i ≠ 0 → T.τ (φ hS i) ≠ φ hS i →
        (x : ZMod (mm (two g b))) = i → (P.π x : ℤ) = x + D i := by
      rw [eventually_all]
      intro i
      by_cases h : φ hS i ≠ 0 ∧ T.τ (φ hS i) ≠ φ hS i
      · filter_upwards [hD i h.1 h.2] with x hx _ _ using hx
      · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
    filter_upwards [this] with x hx h1 h2
    have := hx x
    rw [φ_natCast] at this
    exact this h1 h2 rfl
  have gb : (g * b) % (g * 2) = g := by
    rw [Nat.mul_mod_mul_left, hb, mul_one]
  have gbS : g * b ∈ two g b := two_mem_right
  have cgb : ((g * b : ℕ) : ZMod (gg (two g b))) = 0 := cast_of_mem gbS
  obtain ⟨B, hB⟩ := bounded P hS
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((one_copy P hS (g * b)).and
    (all.and ((large_dom P).and T.ev)))
  -- comparing the translation on the two classes above `r`
  have cmp : ∀ x : ℕ, X + B ≤ x → (x : ZMod (gg (two g b))) = r →
      D x ≤ D ((x + g * b : ℕ) : ZMod (mm (two g b))) := by
    intro x hx cx
    have cx' : ((x + g * b : ℕ) : ZMod (gg (two g b))) = r := by
      rw [Nat.cast_add, cgb, add_zero, cx]
    have x0 : (x : ZMod (gg (two g b))) ≠ 0 := by rw [cx]; exact hr
    have x0' : ((x + g * b : ℕ) : ZMod (gg (two g b))) ≠ 0 := by rw [cx']; exact hr
    have h1 := hX x (by omega)
    have h2 := hX (x + g * b) (by omega)
    have e1 := h1.2.1 x0 (by rw [cx]; exact hne)
    have e2 := h2.2.1 x0' (by rw [cx']; exact hne)
    have Dx := h1.2.2.1 x0
    have Dx' := h2.2.2.1 x0'
    have p1 : (P.π x : ZMod (gg (two g b))) = T.τ r := by rw [h1.2.2.2 x0, cx]
    have p2 : (P.π (x + g * b) : ZMod (gg (two g b))) = T.τ r := by rw [h2.2.2.2 x0', cx']
    rcases h1.1 (notMem_of_cast x0) _ gbS le_rfl with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
    · refine absurd ?_ hne
      rw [← p2, e, Nat.cast_add, cast_of_mem hs, add_zero, cx]
    have hsb : g * b ≤ s := by
      refine (two_elem hs).resolve_left fun hd => ?_
      -- the two partners would lie in the same class
      have hcl : (P.π (x + g * b) : ZMod (mm (two g b))) = (P.π x : ZMod (mm (two g b))) := by
        rw [e, Nat.cast_add, (ZMod.natCast_eq_zero_iff s _).2 (by rw [hmm]; exact hd), add_zero]
      have inv := P.invol x Dx
      have inv' := P.invol _ Dx'
      have y1 : X ≤ P.π x := by
        have := hB _ (P.dom _ Dx)
        rw [inv] at this
        omega
      have y2 : X ≤ P.π (x + g * b) := by
        have := hB _ (P.dom _ Dx')
        rw [inv'] at this
        omega
      have q0 : T.τ r ≠ 0 := (T.inv r hr).1
      have qne : T.τ (T.τ r) ≠ T.τ r := by rw [(T.inv r hr).2]; exact hne.symm
      have f1 := (hX _ y1).2.1 (by rw [p1]; exact q0) (by rw [p1]; exact qne)
      have f2 := (hX _ y2).2.1 (by rw [p2]; exact q0) (by rw [p2]; exact qne)
      rw [inv] at f1
      rw [inv', hcl] at f2
      have hs' : s = g * b := by omega
      rw [hs'] at hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    omega
  have cls2 : ∀ x : ℕ, ((x + g * b + g * b : ℕ) : ZMod (mm (two g b))) = x := by
    intro x
    have : ((g * b + g * b : ℕ) : ZMod (mm (two g b))) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, hmm]
      exact ⟨b, by ring⟩
    rw [add_assoc, Nat.cast_add, this, add_zero]
  obtain ⟨x0, hx0, cx0⟩ := exists_large_cast hS r (X + B)
  refine ⟨D x0, ?_, ?_⟩
  · intro h
    have x00 : (x0 : ZMod (gg (two g b))) ≠ 0 := by rw [cx0]; exact hr
    have h1 := hX x0 (by omega)
    have e1 := h1.2.1 x00 (by rw [cx0]; exact hne)
    have Dx := h1.2.2.1 x00
    have : P.π x0 = x0 := by omega
    exact P.indep _ Dx (by rw [this]; exact self_mem_adj _ _)
  · have c1 : ((x0 + g * b : ℕ) : ZMod (gg (two g b))) = r := by
      rw [Nat.cast_add, cgb, add_zero, cx0]
    have eqD : D ((x0 + g * b : ℕ) : ZMod (mm (two g b))) = D x0 := by
      have h1 := cmp x0 hx0 cx0
      have h2 := cmp (x0 + g * b) (by omega) c1
      rw [cls2] at h2
      omega
    filter_upwards [all] with x hx cx
    have h := hx (by rw [cx]; exact hr) (by rw [cx]; exact hne)
    -- `x` lies in one of the two classes
    have hcl : (x : ZMod (mm (two g b))) = x0 ∨
        (x : ZMod (mm (two g b))) = ((x0 + g * b : ℕ) : ZMod (mm (two g b))) := by
      have m1 : x % g = x0 % g := by
        have := cx.trans cx0.symm
        rwa [ZMod.natCast_eq_natCast_iff, hgg] at this
      have m2 : ∀ y : ℕ, y % (g * 2) = y % g ∨ y % (g * 2) = y % g + g := by
        intro y
        rw [Nat.mod_mul]
        rcases Nat.mod_two_eq_zero_or_one (y / g) with h | h <;> rw [h] <;> simp
      rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, hmm]
      unfold Nat.ModEq
      have l := Nat.mod_lt x0 hg
      have e : (x0 + g * b) % (g * 2) = (x0 % (g * 2) + g) % (g * 2) := by
        rw [Nat.add_mod, gb]
      rw [e]
      have l' := Nat.mod_lt x hg
      rcases m2 x with h1 | h1 <;> rcases m2 x0 with h2 | h2
      · left; omega
      · right
        have : x0 % (g * 2) + g = x0 % g + g * 2 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show x0 % g < g * 2 by omega)]
        omega
      · right
        have : x0 % (g * 2) + g = x0 % g + g := by omega
        rw [this, Nat.mod_eq_of_lt (show x0 % g + g < g * 2 by omega)]
        omega
      · left; omega
    rcases hcl with e | e
    · rw [h, e]
    · rw [h, e, eqD]

end SylverCoinage16
