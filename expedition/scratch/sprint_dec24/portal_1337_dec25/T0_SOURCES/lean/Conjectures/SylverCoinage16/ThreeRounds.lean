import Conjectures.SylverCoinage16.Classify
import Conjectures.SylverCoinage16.Translation

/-!
# Three rounds: an even gcd greater than four rules out fixed replies
-/

namespace SylverCoinage16

open Filter Finset

variable {S : AddSubmonoid ℕ} {P : Pairing S}

/-- The monoid after completing two pairs. -/
abbrev M2 (P : Pairing S) (x y : ℕ) : AddSubmonoid ℕ := adj (adj (M P x) y) (P.π y)

theorem comb_mem2 (x y a b c d : ℕ) :
    a * x + b * P.π x + c * y + d * P.π y ∈ M2 P x y :=
  mem_adj2.2 ⟨a * x + b * P.π x, comb_mem _ _, c, d, rfl⟩

/-- Small elements of `M2` use at most two entries. -/
theorem decomp2 {B L x y w : ℕ} (hx : L ≤ x) (_hy : L ≤ y) (hL : 3 * B + 1 + 2 * B ≤ L)
    (hxy : x ≤ y + B) (hyx : y ≤ x + B) (hπx : x ≤ P.π x + B) (hπy : y ≤ P.π y + B)
    (hL' : 16 * B < L) (hw : w ∈ M2 P x y) (hle : w ≤ x + y + 2 * B) :
    ∃ s ∈ S, ∃ a b c d, a + b + c + d ≤ 2 ∧
      w = s + a * x + b * P.π x + c * y + d * P.π y := by
  obtain ⟨m, hm, c, d, e⟩ := mem_adj2.1 hw
  obtain ⟨s, hs, a, b, em⟩ := mem_adj2.1 hm
  refine ⟨s, hs, a, b, c, d, ?_, by rw [e, em]⟩
  by_contra h
  set l := x - 2 * B with hl
  have h1 : (a + b + c + d) * l ≤ a * x + b * P.π x + c * y + d * P.π y := by
    rw [add_mul, add_mul, add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul_left _ (by omega)))
      (Nat.mul_le_mul_left _ (by omega))
  have h2 : 3 * l ≤ (a + b + c + d) * l := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Sums of distinct fixed residues are fixed, and the sum of starting classes is starting. -/
theorem fixed_add (hS : ∃ s ∈ S, 0 < s) (T : Tau P) (hW : P.Whole₂) {r s : ZMod (gg S)}
    (hr : r ≠ 0) (hs : s ≠ 0) (hfr : T.τ r = r) (hfs : T.τ s = s) (hrs : r ≠ s)
    (hsum : r + s ≠ 0) :
    T.τ (r + s) = r + s ∧ ∀ i ∈ lifts hS r, ∀ j ∈ lifts hS s,
      (∀ᶠ x : ℕ in atTop, (x : ZMod (mm S)) = i → x < P.π x) →
      (∀ᶠ y : ℕ in atTop, (y : ZMod (mm S)) = j → y < P.π y) →
      ∃ X : ℕ, ∀ N : ℕ, X ≤ N → ∃ z : ℕ, N ≤ z ∧ (z : ZMod (mm S)) = i + j ∧ z < P.π z := by
  have := neZero_mm hS
  have := neZero_gg hS
  have hm0 := (mm_spec hS).2
  obtain ⟨B, Z, thr⟩ := exists_threshold hS T
  set D := B + mm S with hD
  -- the construction from two large starts
  have main : ∀ x y : ℕ, Z + 40 * D + 40 ≤ x → x ≤ y → y ≤ x + mm S →
      (x : ZMod (gg S)) = r → (y : ZMod (gg S)) = s → x < P.π x → y < P.π y →
      x + y < P.π (x + y) ∧ (P.π (x + y) : ZMod (gg S)) = r + s := by
    intro x y hx hxy hyx cx cy sx sy
    have x0 : (x : ZMod (gg S)) ≠ 0 := by rw [cx]; exact hr
    have y0 : (y : ZMod (gg S)) ≠ 0 := by rw [cy]; exact hs
    obtain ⟨Dx, x1, x2, _, x4⟩ := thr x (by omega) x0
    obtain ⟨Dy, y1, y2, _, y4⟩ := thr y (by omega) y0
    have zc : ((x + y : ℕ) : ZMod (gg S)) = r + s := by rw [Nat.cast_add, cx, cy]
    have z0 : ((x + y : ℕ) : ZMod (gg S)) ≠ 0 := by rw [zc]; exact hsum
    obtain ⟨Dz, z1, _, z3, _⟩ := thr (x + y) (by omega) z0
    have zM : x + y ∈ M2 P x y := by
      have := comb_mem2 (P := P) x y 1 0 1 0
      simpa using this
    have πzM := hW x y (x + y) Dx Dy Dz zM
    obtain ⟨σ, hσ, a, b, c, d, hn, e⟩ := decomp2 (B := D) (L := x) (x := x) (y := y) le_rfl hxy
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) πzM (by omega)
    have cπx : (P.π x : ZMod (gg S)) = r := by rw [x4, cx, hfr]
    have cπy : (P.π y : ZMod (gg S)) = s := by rw [y4, cy, hfs]
    have ce : (P.π (x + y) : ZMod (gg S)) = (a + b) • r + (c + d) • s := by
      rw [e]
      push_cast
      rw [cast_of_mem hσ, cx, cy, cπx, cπy]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    have cτ : (P.π (x + y) : ZMod (gg S)) = T.τ (r + s) := by
      rw [← zc]
      exact (thr (x + y) (by omega) z0).2.2.2.2
    have τ0 : T.τ (r + s) ≠ 0 := (T.inv _ hsum).1
    have ne1 : ∀ u : ZMod (gg S), u ≠ 0 → T.τ u = u → u ≠ r + s → T.τ (r + s) ≠ u := by
      intro u u0 fu hu c
      have := congrArg T.τ c
      rw [(T.inv _ hsum).2, fu] at this
      exact hu this.symm
    have nr : T.τ (r + s) ≠ r := ne1 r hr hfr fun c => hs (left_eq_add.1 c)
    have ns : T.τ (r + s) ≠ s := ne1 s hs hfs fun c => hr (right_eq_add.1 c)
    have two : a + b = 1 ∧ c + d = 1 := by
      by_contra h
      rcases (show (a + b = 0 ∧ c + d = 0) ∨ (a + b = 1 ∧ c + d = 0) ∨ (a + b = 0 ∧ c + d = 1)
        ∨ (a + b = 2 ∧ c + d = 0) ∨ (a + b = 0 ∧ c + d = 2) by omega) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at ce <;>
        simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at ce <;>
        rw [cτ] at ce
      · exact τ0 ce
      · exact nr ce
      · exact ns ce
      · have r2 : r + r ≠ 0 := by
          intro c'
          rw [c'] at ce
          exact τ0 ce
        have f2 : T.τ (r + r) = r + r := by
          have o : 2 < addOrderOf r := by
            have h1 : 0 < addOrderOf r := addOrderOf_pos r
            have h2 : addOrderOf r ≠ 1 := fun h => hr (AddMonoid.addOrderOf_eq_one_iff.1 h)
            have h3 : addOrderOf r ≠ 2 := fun h => r2 (by
              rw [← two_nsmul, ← h, addOrderOf_nsmul_eq_zero])
            omega
          rw [← two_nsmul]
          exact (multiples hS T r hr hfr 2 (by omega) o).1
        exact ne1 _ r2 f2 (fun c' => hrs (add_left_cancel c')) ce
      · have s2 : s + s ≠ 0 := by
          intro c'
          rw [c'] at ce
          exact τ0 ce
        have f2 : T.τ (s + s) = s + s := by
          have o : 2 < addOrderOf s := by
            have h1 : 0 < addOrderOf s := addOrderOf_pos s
            have h2 : addOrderOf s ≠ 1 := fun h => hs (AddMonoid.addOrderOf_eq_one_iff.1 h)
            have h3 : addOrderOf s ≠ 2 := fun h => s2 (by
              rw [← two_nsmul, ← h, addOrderOf_nsmul_eq_zero])
            omega
          rw [← two_nsmul]
          exact (multiples hS T s hs hfs 2 (by omega) o).1
        exact ne1 _ s2 f2 (fun c' => hrs (add_right_cancel c').symm) ce
    obtain ⟨h1, h2⟩ := two
    have cls : (P.π (x + y) : ZMod (gg S)) = r + s := by rw [ce, h1, h2, one_nsmul, one_nsmul]
    refine ⟨?_, cls⟩
    have l1 : x ≤ a * x + b * P.π x := by
      rcases (show (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have l2 : y ≤ c * y + d * P.π y := by
      rcases (show (c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    omega
  -- two starts in the two classes, close to each other
  have pick : ∀ (j : ZMod (mm S)) (x : ℕ), ∃ y, x ≤ y ∧ y ≤ x + mm S ∧ (y : ZMod (mm S)) = j := by
    intro j x
    refine ⟨x + (j - (x : ZMod (mm S))).val, by omega, ?_, ?_⟩
    · have := ZMod.val_lt (j - (x : ZMod (mm S)))
      omega
    · rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
  have prog : ∀ (i : ZMod (mm S)) (N : ℕ), ∃ x, N ≤ x ∧ (x : ZMod (mm S)) = i := by
    intro i N
    obtain ⟨y, h1, _, h3⟩ := pick i N
    exact ⟨y, h1, h3⟩
  constructor
  · obtain ⟨x, hx, cx, sx⟩ := exists_start hS T r hr hfr (Z + 40 * D + 40)
    obtain ⟨A, hAs, hA, ev⟩ := half P hS T s hs hfs
    have hpos : 0 < (lifts hS s).card := by
      have h := card_lifts hS s
      rcases Nat.eq_zero_or_pos (lifts hS s).card with h0 | h0
      · rw [h0, mul_zero] at h; omega
      · exact h0
    obtain ⟨j, hj⟩ : A.Nonempty := card_pos.1 (by omega)
    obtain ⟨Y, hY⟩ := eventually_atTop.1 ev
    have hj' := (mem_lifts hS).1 (hAs hj)
    have cys : ∀ y : ℕ, (y : ZMod (mm S)) = j → (y : ZMod (gg S)) = s := by
      intro y h
      rw [← φ_natCast hS, h, hj']
    obtain ⟨x', hx', cx', sx'⟩ := exists_start hS T r hr hfr (Z + 40 * D + 40 + Y)
    obtain ⟨y', hxy', hyx', cy'⟩ := pick j x'
    have sy' := (hY y' (by omega) (cys _ cy')).2 (by rw [cy']; exact hj)
    have res := main x' y' (by omega) hxy' hyx' cx' (cys _ cy') sx' sy'
    have z0 : ((x' + y' : ℕ) : ZMod (gg S)) ≠ 0 := by
      rw [Nat.cast_add, cx', cys _ cy']; exact hsum
    have h := (thr (x' + y') (by omega) z0).2.2.2.2
    rw [res.2, Nat.cast_add, cx', cys _ cy'] at h
    exact h.symm
  · intro i hi j hj evi evj
    obtain ⟨X1, h1⟩ := eventually_atTop.1 evi
    obtain ⟨X2, h2⟩ := eventually_atTop.1 evj
    refine ⟨0, fun N _ => ?_⟩
    obtain ⟨x, hx, cx⟩ := prog i (N + X1 + X2 + Z + 40 * D + 40)
    obtain ⟨y, hxy, hyx, cy⟩ := pick j x
    have res := main x y (by omega) hxy hyx (by rw [← φ_natCast hS, cx, (mem_lifts hS).1 hi])
      (by rw [← φ_natCast hS, cy, (mem_lifts hS).1 hj]) (h1 x (by omega) cx) (h2 y (by omega) cy)
    exact ⟨x + y, by omega, by rw [Nat.cast_add, cx, cy], res.1⟩

section
variable (hS : ∃ s ∈ S, 0 < s) (T : Tau P) (hg : Even (gg S))
include hS hg

/-- The residue `g/2`. -/
noncomputable abbrev tt (S : AddSubmonoid ℕ) : ZMod (gg S) := ((gg S / 2 : ℕ) : ZMod (gg S))

theorem tt_add : tt S + tt S = 0 := by
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  obtain ⟨q, hq⟩ := hg
  exact ⟨1, by omega⟩

omit hg in
theorem two_torsion' {a : ZMod (gg S)} (h : a + a = 0) : a = 0 ∨ a = tt S := by
  have := neZero_gg hS
  rcases eq_or_ne a 0 with ha | ha
  · exact Or.inl ha
  right
  have h1 : ((a.val + a.val : ℕ) : ZMod (gg S)) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, h]
  have hd := (ZMod.natCast_eq_zero_iff _ _).1 h1
  have hv := ZMod.val_lt a
  have hv0 : a.val ≠ 0 := fun c => ha ((ZMod.val_eq_zero a).1 c)
  have e1 : a.val + a.val = gg S := by
    obtain ⟨c, hc⟩ := hd
    have : c < 2 := by
      by_contra h2
      have : gg S * 2 ≤ gg S * c := Nat.mul_le_mul_left _ (by omega)
      omega
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> omega
  have e2 : a.val = gg S / 2 := by omega
  unfold tt
  rw [← e2, ZMod.natCast_zmod_val]

include T

/-- With a third round, `g/2` is the only nonzero fixed residue. -/
theorem fixed_only3 (hW : P.Whole₂) {r : ZMod (gg S)} (hr : r ≠ 0) (hfix : T.τ r = r) :
    r = tt S := by
  classical
  have := neZero_gg hS
  have := neZero_mm hS
  by_contra hrt
  have t_add := tt_add hS hg
  obtain ⟨t0, tfix⟩ := half_fixed hS T hg
  change tt S ≠ 0 at t0
  change T.τ (tt S) = tt S at tfix
  set t := tt S with ht
  have tneg : -t = t := neg_eq_of_add_eq_zero_left t_add
  -- there are at least four fixed residues, counting zero
  set F := (Finset.univ : Finset (ZMod (gg S))).filter fun r => r ≠ 0 ∧ T.τ r = r with hF
  have memF : ∀ a, a ∈ F ↔ a ≠ 0 ∧ T.τ a = a := by
    intro a; rw [hF, mem_filter]; simp
  have negF : ∀ a, a ≠ 0 → T.τ a = a → T.τ (-a) = -a := by
    intro a ha hfa
    have h0 : 0 < addOrderOf a := addOrderOf_pos a
    have h1 : addOrderOf a ≠ 1 := fun c => ha (AddMonoid.addOrderOf_eq_one_iff.1 c)
    have e : (addOrderOf a - 1) • a = -a := by
      apply eq_neg_of_add_eq_zero_left
      rw [← succ_nsmul, show addOrderOf a - 1 + 1 = addOrderOf a by omega,
        addOrderOf_nsmul_eq_zero]
    rw [← e]
    exact (multiples hS T a ha hfa _ (by omega) (by omega)).1
  have other : ∀ a, a ≠ 0 → T.τ a = a → ∃ b, b ≠ 0 ∧ T.τ b = b ∧ b ≠ a ∧ b ≠ -a := by
    intro a ha hfa
    by_cases hat : a = t
    · subst hat
      exact ⟨r, hr, hfix, hrt, by rwa [tneg]⟩
    · refine ⟨t, t0, tfix, Ne.symm hat, fun c => hat ?_⟩
      have := congrArg (-·) c
      simpa [tneg] using this.symm
  -- the starting classes of a fixed residue lie in one class modulo `2g`
  have one : ∀ a, a ≠ 0 → T.τ a = a → ∃ X : ℕ, ∀ x x' : ℕ, X ≤ x → X ≤ x' →
      (x : ZMod (gg S)) = a → (x' : ZMod (gg S)) = a → x < P.π x → x' < P.π x' →
      2 * gg S ∣ x' - x + (x - x') := by
    intro a ha hfa
    obtain ⟨b, hb, hfb, hba, hbna⟩ := other a ha hfa
    have hab : a ≠ b := hba.symm
    have sum : a + b ≠ 0 := fun c => hbna (eq_neg_of_add_eq_zero_right c)
    obtain ⟨_, incl⟩ := fixed_add hS T hW ha hb hfa hfb hab sum
    obtain ⟨Aa, sa, ca, eva⟩ := half P hS T a ha hfa
    obtain ⟨Ab, sb, cb, evb⟩ := half P hS T b hb hfb
    have sumfix := (fixed_add hS T hW ha hb hfa hfb hab sum).1
    obtain ⟨As, ss, cs, evs⟩ := half P hS T (a + b) sum sumfix
    -- a starting class is a class all of whose large members start
    have starting : ∀ (c : ZMod (gg S)) (A : Finset (ZMod (mm S))), A ⊆ lifts hS c →
        (∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = c → (x < P.π x ↔ (x : ZMod (mm S)) ∈ A)) →
        ∀ i ∈ A, ∀ᶠ x : ℕ in atTop, (x : ZMod (mm S)) = i → x < P.π x := by
      intro c A hA ev i hi
      filter_upwards [ev] with x hx hxi
      refine (hx ?_).2 (hxi ▸ hi)
      rw [← φ_natCast hS, hxi, (mem_lifts hS).1 (hA hi)]
    have trans : ∀ i ∈ Aa, ∀ j ∈ Ab, i + j ∈ As := by
      intro i hi j hj
      obtain ⟨X, hX⟩ := incl i (sa hi) j (sb hj) (starting a Aa sa eva i hi)
        (starting b Ab sb evb j hj)
      obtain ⟨Y, hY⟩ := eventually_atTop.1 evs
      obtain ⟨z, hz, zc, zs⟩ := hX (X + Y) (by omega)
      have zg : (z : ZMod (gg S)) = a + b := by
        rw [← φ_natCast hS, zc, map_add, (mem_lifts hS).1 (sa hi), (mem_lifts hS).1 (sb hj)]
      exact zc ▸ (hY z (by omega) zg).1 zs
    have card_eq : ∀ c c' : ZMod (gg S), (lifts hS c).card = (lifts hS c').card := by
      intro c c'
      exact Nat.eq_of_mul_eq_mul_left (gg_pos hS) ((card_lifts hS c).trans (card_lifts hS c').symm)
    have AbAs : Ab.card = As.card := by
      have := card_eq b (a + b)
      omega
    have AaAb : Aa.card = Ab.card := by
      have := card_eq a b
      omega
    have hpos : 0 < Aa.card := by
      have h := card_lifts hS a
      rw [← ca] at h
      have := (mm_spec hS).2
      rcases Nat.eq_zero_or_pos Aa.card with h0 | h0
      · rw [h0] at h; simp at h; omega
      · exact h0
    have image : ∀ i ∈ Aa, Ab.image (i + ·) = As := by
      intro i hi
      refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
        exact trans i hi j hj
      · rw [card_image_of_injective _ (add_right_injective i), AbAs]
    -- the translations preserving `Ab`
    let H : AddSubgroup (ZMod (mm S)) :=
      { carrier := {v | ∀ j ∈ Ab, v + j ∈ Ab}
        zero_mem' := fun j hj => by rwa [zero_add]
        add_mem' := fun {u v} hu hv j hj => by rw [add_assoc]; exact hu _ (hv j hj)
        neg_mem' := fun {v} hv j hj => by
          have himg : Ab.image (v + ·) = Ab := by
            refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
            · obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
              exact hv k hk
            · rw [card_image_of_injective _ (add_right_injective v)]
          rw [← himg] at hj
          obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
          rwa [neg_add_cancel_left] }
    have diff : ∀ i ∈ Aa, ∀ i' ∈ Aa, i - i' ∈ H := by
      intro i hi i' hi' j hj
      have : i + j ∈ Ab.image (i' + ·) := by
        rw [image i' hi', ← image i hi]
        exact mem_image_of_mem _ hj
      obtain ⟨k, hk, e⟩ := mem_image.1 this
      have : i - i' + j = k := by
        rw [sub_add_eq_add_sub, ← e, add_sub_cancel_left]
      rwa [this]
    obtain ⟨j0, hj0⟩ : Ab.Nonempty := card_pos.1 (by omega)
    have Hle : Nat.card H ≤ Ab.card := by
      have : Nat.card H ≤ Nat.card Ab :=
        Nat.card_le_card_of_injective (fun v : H => ⟨v.1 + j0, v.2 j0 hj0⟩)
          (fun u v h => Subtype.ext (add_right_cancel (congrArg Subtype.val h)))
      rwa [Nat.card_eq_finsetCard] at this
    obtain ⟨i0, hi0⟩ : Aa.Nonempty := card_pos.1 hpos
    have Hge : Aa.card ≤ Nat.card H := by
      have : Nat.card Aa ≤ Nat.card H :=
        Nat.card_le_card_of_injective (fun i : Aa => (⟨i.1 - i0, diff i.1 i.2 i0 hi0⟩ : H))
          (fun u v h => Subtype.ext (sub_left_injective (congrArg Subtype.val h)))
      rwa [Nat.card_eq_finsetCard] at this
    have Hcard : Nat.card H = Aa.card := by omega
    have size : mm S = gg S * (2 * Aa.card) := by
      rw [ca]; exact (card_lifts hS a).symm
    obtain ⟨X, hX⟩ := eventually_atTop.1 eva
    refine ⟨X, fun x x' hx hx' cx cx' sx sx' => ?_⟩
    have key : ∀ y y' : ℕ, X ≤ y → X ≤ y' → (y : ZMod (gg S)) = a → (y' : ZMod (gg S)) = a →
        y < P.π y → y' < P.π y' → y ≤ y' → 2 * gg S ∣ y' - y := by
      intro y y' hy hy' cy cy' sy sy' le
      have m1 := (hX y hy cy).1 sy
      have m2 := (hX y' hy' cy').1 sy'
      have hv := diff _ m2 _ m1
      have h0 : Aa.card • ((y' : ZMod (mm S)) - y) = 0 := by
        have := card_nsmul_eq_zero' (G := H) (x := ⟨_, hv⟩)
        rw [Hcard] at this
        exact congrArg Subtype.val this
      rw [← Nat.cast_sub le, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h0
      have e : mm S = Aa.card * (2 * gg S) := size.trans (by ring)
      exact Nat.dvd_of_mul_dvd_mul_left hpos (dvd_trans (dvd_of_eq e.symm) h0)
    rcases le_total x x' with le | le
    · rw [Nat.sub_eq_zero_of_le le, add_zero]
      exact key x x' hx hx' cx cx' sx sx' le
    · rw [Nat.sub_eq_zero_of_le le, zero_add]
      exact key x' x hx' hx cx' cx sx' sx le
  -- now `r` and `r + g/2`
  have rr : r + r ≠ 0 := fun c => by
    rcases two_torsion' hS c with h | h
    · exact hr h
    · exact hrt h
  have rtfix : r + t ≠ 0 ∧ T.τ (r + t) = r + t := by
    have h0 : r + t ≠ 0 := fun c => hrt (by
      rw [eq_neg_of_add_eq_zero_left c, tneg])
    exact ⟨h0, (fixed_add hS T hW hr t0 hfix tfix hrt h0).1⟩
  have dbl : ∀ a : ZMod (gg S), a ≠ 0 → T.τ a = a → a + a ≠ 0 →
      T.τ (a + a) = a + a ∧ ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = a → x < P.π x →
        2 * x < P.π (2 * x) := by
    intro a ha hfa haa
    have o : 2 < addOrderOf a := by
      have h1 : 0 < addOrderOf a := addOrderOf_pos a
      have h2 : addOrderOf a ≠ 1 := fun h => ha (AddMonoid.addOrderOf_eq_one_iff.1 h)
      have h3 : addOrderOf a ≠ 2 := fun h => haa (by
        rw [← two_nsmul, ← h, addOrderOf_nsmul_eq_zero])
      omega
    rw [← two_nsmul]
    exact multiples hS T a ha hfa 2 (by omega) o
  have d2 : (r + t) + (r + t) = r + r := by rw [add_add_add_comm, t_add, add_zero]
  obtain ⟨f1, m1⟩ := dbl r hr hfix rr
  obtain ⟨_, m2⟩ := dbl (r + t) rtfix.1 rtfix.2 (by rwa [d2])
  obtain ⟨X, hX⟩ := one (r + r) rr f1
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (m1.and m2)
  obtain ⟨x, hx, cx, sx⟩ := exists_start hS T r hr hfix (max X Y)
  obtain ⟨y, hy, cy, sy⟩ := exists_start hS T _ rtfix.1 rtfix.2 (max X Y)
  have s1 := (hY x (by omega)).1 cx sx
  have s2 := (hY y (by omega)).2 cy sy
  have h := hX (2 * x) (2 * y) (by omega) (by omega) (by rw [Nat.cast_mul, cx, Nat.cast_ofNat, two_mul])
    (by rw [Nat.cast_mul, cy, Nat.cast_ofNat, two_mul, d2]) s1 s2
  rw [show 2 * y - 2 * x + (2 * x - 2 * y) = 2 * (y - x + (x - y)) by omega] at h
  have h' := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2) h
  have : (x : ZMod (gg S)) = y := by
    rw [ZMod.natCast_eq_natCast_iff]
    rcases le_total x y with le | le
    · rw [Nat.sub_eq_zero_of_le le, add_zero] at h'
      exact (Nat.modEq_iff_dvd' le).2 h'
    · rw [Nat.sub_eq_zero_of_le le, zero_add] at h'
      exact ((Nat.modEq_iff_dvd' le).2 h').symm
  rw [cx, cy] at this
  exact t0 (left_eq_add.1 this)

/-- With a third round every residue other than `0` and `g/2` has double `g/2`. -/
theorem all_quarter (hW : P.Whole₂) {r : ZMod (gg S)} (hr : r ≠ 0) (hrt : r ≠ tt S) :
    r + r = tt S := by
  classical
  have := neZero_gg hS
  have := neZero_mm hS
  have t_add := tt_add hS hg
  obtain ⟨t0, tfix⟩ := half_fixed hS T hg
  change tt S ≠ 0 at t0
  change T.τ (tt S) = tt S at tfix
  have only : ∀ a : ZMod (gg S), a ≠ 0 → T.τ a = a → a = tt S :=
    fun a ha h => fixed_only3 hS T hg hW ha h
  set t := tt S with ht
  have tneg : -t = t := neg_eq_of_add_eq_zero_left t_add
  -- basic facts on a residue other than `0` and `g/2`
  have basic : ∀ a : ZMod (gg S), a ≠ 0 → a ≠ t → T.τ a ≠ a ∧ T.τ a ≠ 0 ∧ T.τ a ≠ t ∧
      T.τ (T.τ a) = a := by
    intro a ha hat
    obtain ⟨h1, h2⟩ := T.inv a ha
    refine ⟨fun c => hat (only a ha c), h1, fun c => hat ?_, h2⟩
    rw [c, tfix] at h2
    exact h2.symm
  obtain ⟨B, Z, thr⟩ := exists_threshold hS T
  have mkbig : ∀ (a : ZMod (gg S)) (N : ℕ), a ≠ 0 → ∃ x, N ≤ x ∧ Big T B Z x ∧
      (x : ZMod (gg S)) = a := by
    intro a N ha
    obtain ⟨x, hx, cx⟩ := exists_large_cast hS a (N + Z + 8 * B + 8)
    exact ⟨x, by omega, ⟨thr, by omega, by rw [cx]; exact ha⟩, cx⟩
  -- a single pair cannot reach `g/2` by one combination only
  have lonely : ∀ (a : ZMod (gg S)) (i0 j0 : ℕ), a ≠ 0 → i0 + j0 = 2 →
      i0 • a + j0 • T.τ a = t →
      (∀ i < 3, ∀ j < 3, i + j ≤ 2 → i • a + j • T.τ a = t → i = i0 ∧ j = j0) → False := by
    intro a i0 j0 ha hsum ev hu
    obtain ⟨x, _, big, cx⟩ := mkbig a 0 ha
    have e : i0 • (x : ZMod (gg S)) + j0 • T.τ x = t := by rw [cx, ev]
    refine big.no_lonely (n := 2) (i0 := i0) (j0 := j0) (by omega) (by omega) hsum
      (fun i j hij h => ?_) (by rw [e]; exact t0) (by rw [e]; exact tfix)
    rw [e, cx] at h
    exact hu i (by omega) j (by omega) hij h
  -- residues whose double is `g/2` are paired among themselves
  have quarter : ∀ a : ZMod (gg S), a + a = t → T.τ a + T.τ a = t := by
    intro a h2a
    have a0 : a ≠ 0 := fun c => t0 (by rw [← h2a, c, add_zero])
    have at' : a ≠ t := fun c => t0 (by rw [← h2a, c, t_add])
    obtain ⟨am, v0, vt, vv⟩ := basic a a0 at'
    by_contra c
    refine lonely a 2 0 a0 rfl (by rw [zero_nsmul, add_zero, two_nsmul, h2a]) ?_
    intro i hi j hj hij h
    interval_cases i <;> interval_cases j <;>
      simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at h <;>
      first
        | omega
        | exact absurd h.symm t0
        | exact absurd h at'
        | exact absurd h vt
        | exact absurd (add_left_cancel (h.trans h2a.symm)) am
        | exact absurd h c
  by_contra h2r
  obtain ⟨rm, s0, st, ss⟩ := basic r hr hrt
  set s := T.τ r with hs
  have h2s : s + s ≠ t := fun c => h2r (by
    have := quarter s c
    rwa [ss] at this)
  have rs : r + s ≠ t := fun c => by
    refine lonely r 1 1 hr rfl (by rw [one_nsmul, one_nsmul, ← hs, c]) ?_
    intro i hi j hj hij h
    rw [← hs] at h
    interval_cases i <;> interval_cases j <;>
      simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at h <;>
      first
        | omega
        | exact absurd h.symm t0
        | exact absurd h hrt
        | exact absurd h st
        | exact absurd h h2r
        | exact absurd h h2s
  -- the residue complementary to `r`
  set r' := t - r with hr'
  have r'0 : r' ≠ 0 := fun c => hrt (sub_eq_zero.1 c).symm
  have r't : r' ≠ t := fun c => hr (sub_eq_self.1 c)
  have r'r : r' + r = t := sub_add_cancel t r
  have h2r' : r' + r' ≠ t := fun c => h2r (by
    have e : (r' + r') + (r + r) = t + t := by rw [add_add_add_comm, r'r]
    rw [c, t_add] at e
    rw [eq_neg_of_add_eq_zero_right e, tneg])
  obtain ⟨r'm, s'0, s't, ss'⟩ := basic r' r'0 r't
  set s' := T.τ r' with hs'
  have h2s' : s' + s' ≠ t := fun c => h2r' (by
    have := quarter s' c
    rwa [ss'] at this)
  have r's' : r' + s' ≠ t := fun c => by
    refine lonely r' 1 1 r'0 rfl (by rw [one_nsmul, one_nsmul, ← hs', c]) ?_
    intro i hi j hj hij h
    rw [← hs'] at h
    interval_cases i <;> interval_cases j <;>
      simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at h <;>
      first
        | omega
        | exact absurd h.symm t0
        | exact absurd h r't
        | exact absurd h s't
        | exact absurd h h2r'
        | exact absurd h h2s'
  have r'r2 : r' ≠ r := fun c => h2r (by rw [← r'r, c])
  have r's : r' ≠ s := fun c => rs (by rw [← c, add_comm, r'r])
  have s'r : s' ≠ r := fun c => r's (by rw [← ss', c])
  have s's : s' ≠ s := fun c => r'r2 (by rw [← ss', c, ss])
  -- the two translations
  obtain ⟨δ, δ'⟩ : (∃ c : ℤ, ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r → (P.π x : ℤ) = x + c) ∧
      (∃ c : ℤ, ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r' → (P.π x : ℤ) = x + c) := by
    exact ⟨translation P hS T r hr rm, translation P hS T r' r'0 r'm⟩
  obtain ⟨d, hd⟩ := δ
  obtain ⟨d', hd'⟩ := δ'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hd.and hd')
  have dB : -(B : ℤ) ≤ d ∧ d ≤ B := by
    obtain ⟨x, hx, big, cx⟩ := mkbig r N hr
    have := (hN x hx).1 cx
    have := big.facts.2.1
    have := big.facts.2.2.1
    omega
  have dB' : -(B : ℤ) ≤ d' ∧ d' ≤ B := by
    obtain ⟨x, hx, big, cx⟩ := mkbig r' N r'0
    have := (hN x hx).2 cx
    have := big.facts.2.1
    have := big.facts.2.2.1
    omega
  set J := ((range 2 ×ˢ range 2).filter fun q : ℕ × ℕ =>
    (r + q.1 • (s - r)) + (r' + q.2 • (s' - r')) = t) with hJ
  have J0 : (0, 0) ∈ J := by
    rw [hJ, mem_filter]
    exact ⟨by simp, by simp only [zero_nsmul, add_zero]; rw [add_comm, r'r]⟩
  obtain ⟨q, hq, qmin⟩ := exists_min_image J (fun q : ℕ × ℕ => (q.1 : ℤ) * d + (q.2 : ℤ) * d')
    ⟨_, J0⟩
  rw [hJ, mem_filter, mem_product, mem_range, mem_range] at hq
  obtain ⟨⟨q1, q2⟩, hqt⟩ := hq
  set c : ℤ := (q.1 : ℤ) * d + (q.2 : ℤ) * d' with hc
  have cB : -(2 * B : ℤ) ≤ c ∧ c ≤ 2 * B := by
    have : q.1 = 0 ∨ q.1 = 1 := by omega
    have : q.2 = 0 ∨ q.2 = 1 := by omega
    rcases ‹q.1 = 0 ∨ q.1 = 1› with h | h <;> rcases ‹q.2 = 0 ∨ q.2 = 1› with h' | h' <;>
      simp only [hc, h, h'] <;> push_cast <;> omega
  -- every large integer of class `g/2` is a start
  have every : ∀ᶠ w : ℕ in atTop, (w : ZMod (gg S)) = t → w < P.π w := by
    filter_upwards [eventually_ge_atTop (4 * (N + Z + 100 * B + 100 + 40 * gg S))] with w hw cw
    -- split `w - c` into two nearly equal parts
    obtain ⟨x, hx1, hx2, cx⟩ : ∃ x : ℕ, ((w : ℤ) - c) / 2 ≤ x ∧ (x : ℤ) ≤ ((w : ℤ) - c) / 2 + gg S ∧
        (x : ZMod (gg S)) = r := by
      have hh : 0 ≤ ((w : ℤ) - c) / 2 := by omega
      obtain ⟨h, eh⟩ := Int.eq_ofNat_of_zero_le hh
      refine ⟨h + (r - (h : ZMod (gg S))).val, by omega, ?_, ?_⟩
      · have := ZMod.val_lt (r - (h : ZMod (gg S)))
        omega
      · rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ w - c - x by omega)
    have hy' : (w : ℤ) = x + y + c := by omega
    have cc : (c : ZMod (gg S)) = 0 := by
      -- the offset is a sum of translations, each divisible by the gcd up to the residues
      have e1 : (d : ZMod (gg S)) = s - r := by
        obtain ⟨z, hz, big, cz⟩ := mkbig r N hr
        have h := (hN z hz).1 cz
        have h' := congrArg (fun k : ℤ => (k : ZMod (gg S))) h
        simp only [Int.cast_natCast, Int.cast_add] at h'
        rw [big.facts.2.2.2.2, cz, ← hs] at h'
        exact (eq_sub_of_add_eq' h'.symm)
      have e2 : (d' : ZMod (gg S)) = s' - r' := by
        obtain ⟨z, hz, big, cz⟩ := mkbig r' N r'0
        have h := (hN z hz).2 cz
        have h' := congrArg (fun k : ℤ => (k : ZMod (gg S))) h
        simp only [Int.cast_natCast, Int.cast_add] at h'
        rw [big.facts.2.2.2.2, cz, ← hs'] at h'
        exact (eq_sub_of_add_eq' h'.symm)
      have hqt' := hqt
      rw [nsmul_eq_mul, nsmul_eq_mul, ← e1, ← e2, add_add_add_comm, add_comm r r', r'r] at hqt'
      rw [hc]
      push_cast
      exact add_eq_left.1 hqt'
    have cy : (y : ZMod (gg S)) = r' := by
      have h := congrArg (fun k : ℤ => (k : ZMod (gg S))) hy'
      simp only [Int.cast_natCast, Int.cast_add] at h
      rw [cw, cx, cc, add_zero] at h
      rw [hr', h, add_sub_cancel_left]
    have xl : N + Z + 60 * B + 30 * gg S + 30 ≤ x := by omega
    have yl : N + Z + 60 * B + 30 * gg S + 30 ≤ y := by omega
    have big : Big T B Z x := ⟨thr, by omega, by rw [cx]; exact hr⟩
    have big' : Big T B Z y := ⟨thr, by omega, by rw [cy]; exact r'0⟩
    have dx := (hN x (by omega)).1 cx
    have dy := (hN y (by omega)).2 cy
    have w0 : (w : ZMod (gg S)) ≠ 0 := by rw [cw]; exact t0
    obtain ⟨Dw, w1, _, w3, w4⟩ := thr w (by omega) w0
    -- the elements of class `g/2` near `w`
    have val : ∀ a b' c' d'' : ℕ, a + b' = 1 → c' + d'' = 1 →
        ((a * x + b' * P.π x + c' * y + d'' * P.π y : ℕ) : ℤ) = x + y + (b' * d + d'' * d') ∧
        ((a * x + b' * P.π x + c' * y + d'' * P.π y : ℕ) : ZMod (gg S)) =
          (r + b' • (s - r)) + (r' + d'' • (s' - r')) := by
      intro a b' c' d'' h1 h2
      have px : (P.π x : ZMod (gg S)) = s := by rw [big.facts.2.2.2.2, cx]
      have py : (P.π y : ZMod (gg S)) = s' := by rw [big'.facts.2.2.2.2, cy]
      rcases (show (a = 1 ∧ b' = 0) ∨ (a = 0 ∧ b' = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases (show (c' = 1 ∧ d'' = 0) ∨ (c' = 0 ∧ d'' = 1) by omega) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;>
        simp only [zero_mul, one_mul, add_zero, zero_add, zero_nsmul, one_nsmul, Nat.cast_add,
          Nat.cast_zero, Nat.cast_one, cx, cy, px, py, dx, dy, add_sub_cancel] <;> omega
    have wM : w ∈ M2 P x y := by
      have h := (val (1 - q.1) q.1 (1 - q.2) q.2 (by omega) (by omega)).1
      have : (1 - q.1) * x + q.1 * P.π x + (1 - q.2) * y + q.2 * P.π y = w := by
        have : (((1 - q.1) * x + q.1 * P.π x + (1 - q.2) * y + q.2 * P.π y : ℕ) : ℤ) = w := by
          rw [h, hy', hc]
        exact_mod_cast this
      rw [← this]
      exact comb_mem2 x y _ _ _ _
    have πwM := hW x y w big.facts.1 big'.facts.1 Dw wM
    have cπw : (P.π w : ZMod (gg S)) = t := by rw [w4, cw, tfix]
    have low : w ≤ P.π w := by
      have key : ∀ x0 y0 : ℕ, (x0 = x ∧ y0 = y) → w ≤ P.π w := by
        intro _ _ _
        have dist : x ≤ y + (2 * B + 2 * gg S + 2) ∧ y ≤ x + (2 * B + 2 * gg S + 2) := by omega
        obtain ⟨σ, hσ, a, b', c', d'', hn, e⟩ : ∃ σ ∈ S, ∃ a b' c' d'', a + b' + c' + d'' ≤ 2 ∧
            P.π w = σ + a * x + b' * P.π x + c' * y + d'' * P.π y := by
          have := big.facts.2.2.1
          have := big'.facts.2.2.1
          exact decomp2 (B := 2 * B + 2 * gg S + 2) (L := min x y) (min_le_left _ _)
            (min_le_right _ _) (by omega) dist.1 dist.2 (by omega) (by omega)
            (lt_min (by omega) (by omega)) πwM
            (by omega)
        have ce : (P.π w : ZMod (gg S)) = a • r + b' • s + c' • r' + d'' • s' := by
          have px : (P.π x : ZMod (gg S)) = s := by rw [big.facts.2.2.2.2, cx]
          have py : (P.π y : ZMod (gg S)) = s' := by rw [big'.facts.2.2.2.2, cy]
          rw [e]
          push_cast
          rw [cast_of_mem hσ, cx, cy, px, py]
          simp only [nsmul_eq_mul]
          ring
        rw [cπw] at ce
        have two : a + b' = 1 ∧ c' + d'' = 1 := by
          have : a ≤ 2 := by omega
          have : b' ≤ 2 := by omega
          have : c' ≤ 2 := by omega
          have : d'' ≤ 2 := by omega
          interval_cases a <;> interval_cases b' <;> interval_cases c' <;> interval_cases d'' <;>
            simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at ce <;>
            first
              | omega
              | exact absurd ce t0
              | exact absurd ce.symm hrt
              | exact absurd ce.symm st
              | exact absurd ce.symm r't
              | exact absurd ce.symm s't
              | exact absurd ce.symm h2r
              | exact absurd ce.symm h2s
              | exact absurd ce.symm h2r'
              | exact absurd ce.symm h2s'
              | exact absurd ce.symm rs
              | exact absurd ce.symm r's'
        obtain ⟨v1, v2⟩ := val a b' c' d'' two.1 two.2
        have mem : (b', d'') ∈ J := by
          rw [hJ, mem_filter, mem_product, mem_range, mem_range]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [← v2, ← cπw, e, show σ + a * x + b' * P.π x + c' * y + d'' * P.π y =
              σ + (a * x + b' * P.π x + c' * y + d'' * P.π y) by ring, Nat.cast_add _ (_ + _),
            cast_of_mem hσ, zero_add]
        have m := qmin _ mem
        simp only at m
        have : (w : ℤ) ≤ P.π w := by
          rw [e, show σ + a * x + b' * P.π x + c' * y + d'' * P.π y =
            σ + (a * x + b' * P.π x + c' * y + d'' * P.π y) by ring, Nat.cast_add, v1]
          omega
        exact_mod_cast this
      exact key x y ⟨rfl, rfl⟩
    exact lt_of_le_of_ne low (Ne.symm w3)
  -- this contradicts the half count
  obtain ⟨A, hA, hcard, ev⟩ := half P hS T t t0 tfix
  have full : lifts hS t ⊆ A := by
    intro i hi
    obtain ⟨X, hX⟩ := eventually_atTop.1 (ev.and every)
    have e := class_of hS i X
    have l := le_prog hS i.val X
    have cg : ((i.val + X * mm S : ℕ) : ZMod (gg S)) = t := by
      rw [← φ_natCast hS, e, (mem_lifts hS).1 hi]
    have := ((hX _ l).1 cg).1 ((hX _ l).2 cg)
    rwa [e] at this
  have := card_le_card full
  have h := card_lifts hS t
  have := (mm_spec hS).2
  have : (lifts hS t).card = 0 := by omega
  rw [this, mul_zero] at h
  omega

end

/-- **Three rounds.** If the gcd of a position is even and greater than four, then no reply
function on large moves can be used for three rounds. -/
theorem no_three_rounds {S : AddSubmonoid ℕ} (hS : ∃ s ∈ S, 0 < s) (hg : Even (gg S))
    (h4 : 4 < gg S) : ¬ ∃ f N, FixedReply f N 3 S := by
  rintro ⟨f, N, h⟩
  have h2 : FixedReply f N 2 S := h.anti
  obtain ⟨P, hW⟩ := exists_pairing h2 hS
  have hW := hW 3 h le_rfl
  obtain ⟨T⟩ := tau_nonempty P hS
  have := neZero_gg hS
  have h6 : 6 ≤ gg S := by
    obtain ⟨q, hq⟩ := hg
    omega
  have cast_ne : ∀ a b : ℕ, a < gg S → b < gg S → a ≠ b → (a : ZMod (gg S)) ≠ (b : ZMod (gg S)) := by
    intro a b ha hb hab c
    rw [ZMod.natCast_eq_natCast_iff] at c
    exact hab (by
      have := c
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
  have h1 := all_quarter hS T hg hW (r := ((1 : ℕ) : ZMod (gg S)))
    (by simpa using cast_ne 1 0 (by omega) (by omega) (by omega))
    (cast_ne 1 (gg S / 2) (by omega) (by omega) (by omega))
  rw [← Nat.cast_add] at h1
  exact cast_ne (1 + 1) (gg S / 2) (by omega) (by omega) (by omega) h1

end SylverCoinage16
