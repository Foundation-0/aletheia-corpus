import Conjectures.SylverCoinage16.Orders
import Conjectures.SylverCoinage16.Exceptions
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Classification of two-generator positions with even gcd
-/

namespace SylverCoinage16

open Filter Finset

/-! ### First elements in a completed large pair -/

section
variable {S : AddSubmonoid ℕ} {P : Pairing S}

/-- What is known about an entry of nonzero residue beyond a threshold `Z`. -/
def Threshold (T : Tau P) (B Z : ℕ) : Prop :=
  ∀ z : ℕ, Z ≤ z → (z : ZMod (gg S)) ≠ 0 → P.Dom z ∧ P.π z ≤ z + B ∧ z ≤ P.π z + B ∧
    P.π z ≠ z ∧ (P.π z : ZMod (gg S)) = T.τ z

theorem exists_threshold (hS : ∃ s ∈ S, 0 < s) (T : Tau P) :
    ∃ B Z, Threshold T B Z := by
  obtain ⟨B, hB⟩ := bounded P hS
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 ((large_dom P).and T.ev)
  refine ⟨B, Z, fun z hz h0 => ?_⟩
  have hD := (hZ z hz).1 h0
  have h1 := hB _ (P.dom z hD)
  rw [P.invol z hD] at h1
  refine ⟨hD, hB z hD, h1, fun e => ?_, (hZ z hz).2 h0⟩
  exact P.indep z hD (by rw [e]; exact self_mem_adj _ _)

/-- A large completed pair: the entry `x` and its partner. -/
structure Big (T : Tau P) (B Z x : ℕ) : Prop where
  thr : Threshold T B Z
  large : Z + 8 * B + 8 ≤ x
  ne : (x : ZMod (gg S)) ≠ 0

variable {T : Tau P} {B Z x : ℕ}

theorem Big.facts (h : Big T B Z x) : P.Dom x ∧ P.π x ≤ x + B ∧ x ≤ P.π x + B ∧
    P.π x ≠ x ∧ (P.π x : ZMod (gg S)) = T.τ x :=
  h.thr x (by have := h.large; omega) h.ne

/-- The monoid after completing the pair. -/
abbrev M (P : Pairing S) (x : ℕ) : AddSubmonoid ℕ := adj (adj S x) (P.π x)

theorem mem_M {i j w s : ℕ} (hs : s ∈ S) (h : w = s + i * x + j * P.π x) : w ∈ M P x :=
  mem_adj2.2 ⟨s, hs, i, j, h⟩

theorem comb_mem (i j : ℕ) : i * x + j * P.π x ∈ M P x :=
  mem_M S.zero_mem (by rw [zero_add])

theorem Big.comb_cast (h : Big T B Z x) (i j : ℕ) :
    ((i * x + j * P.π x : ℕ) : ZMod (gg S)) = i • (x : ZMod (gg S)) + j • T.τ x := by
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h.facts.2.2.2.2, nsmul_eq_mul, nsmul_eq_mul]

theorem Big.decomp (h : Big T B Z x) {n w : ℕ} (hn : n ≤ 3) (hw : w ∈ M P x)
    (hle : w ≤ n * x + 4 * B) :
    ∃ s ∈ S, ∃ i j, i + j ≤ n ∧ w = s + i * x + j * P.π x ∧
      (w : ZMod (gg S)) = i • (x : ZMod (gg S)) + j • T.τ x := by
  obtain ⟨s, hs, i, j, e⟩ := mem_adj2.1 hw
  obtain ⟨_, h1, h2, _, h3⟩ := h.facts
  have hl := h.large
  refine ⟨s, hs, i, j, ?_, e, ?_⟩
  · by_contra c
    have a1 : (i + j) * (x - B) ≤ i * x + j * P.π x := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    have a2 : (n + 1) * (x - B) ≤ (i + j) * (x - B) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨x', rfl⟩ : ∃ x', x = x' + B := ⟨x - B, by omega⟩
    rw [Nat.add_sub_cancel] at a1 a2
    have a3 : n * B ≤ 3 * B := Nat.mul_le_mul_right _ hn
    have a4 : (n + 1) * x' = n * x' + x' := by ring
    have a5 : n * (x' + B) = n * x' + n * B := by ring
    omega
  · rw [e, add_assoc, Nat.cast_add, cast_of_mem hs, zero_add, h.comb_cast]

/-- The least element of a residue class can be read off the pair entries. -/
theorem Big.least (h : Big T B Z x) {n z : ℕ} (hn : n ≤ 3) (hzn : z ≤ n * x + 3 * B)
    (hmin : ∀ i j, i + j ≤ n →
      i • (x : ZMod (gg S)) + j • T.τ x = (z : ZMod (gg S)) → z ≤ i * x + j * P.π x) :
    ∀ w ∈ M P x, (w : ZMod (gg S)) = (z : ZMod (gg S)) → z ≤ w := by
  intro w hw hc
  by_contra hlt
  obtain ⟨s, _, i, j, hij, e, hcl⟩ := h.decomp hn hw (by omega)
  have := hmin i j hij (hcl.symm.trans hc)
  omega

/-- The partner of an element of the completed monoid. -/
theorem Big.partner (h : Big T B Z x) {z : ℕ} (hz : z ∈ M P x) (hzx : x ≤ z + B)
    (h0 : (z : ZMod (gg S)) ≠ 0) :
    P.π z ∈ M P x ∧ P.π z ≤ z + B ∧ P.π z ≠ z ∧ P.π (P.π z) = z ∧ P.Dom z ∧
      (P.π z : ZMod (gg S)) = T.τ z ∧ z ≤ P.π z + B := by
  have hl := h.large
  obtain ⟨hD, h1, h2, h3, h4⟩ := h.thr z (by omega) h0
  exact ⟨P.whole x z h.facts.1 hD hz, h1, h3, P.invol z hD, hD, h4, h2⟩

/-- Least elements of paired residue classes are partners. -/
theorem Big.least_partner (h : Big T B Z x) {z z' : ℕ} (hz : z ∈ M P x) (hz' : z' ∈ M P x)
    (hzx : x ≤ z + B) (hzx' : x ≤ z' + B) (h0 : (z : ZMod (gg S)) ≠ 0)
    (h0' : (z' : ZMod (gg S)) ≠ 0) (hτ : T.τ z = (z' : ZMod (gg S))) (hτ' : T.τ z' = z)
    (hmin : ∀ w ∈ M P x, (w : ZMod (gg S)) = z → z ≤ w)
    (hmin' : ∀ w ∈ M P x, (w : ZMod (gg S)) = z' → z' ≤ w)
    (hmono : ∃ c : ℤ, (P.π z : ℤ) = z + c ∧ (P.π z' : ℤ) = z' - c) : P.π z = z' := by
  obtain ⟨c, e1, e2⟩ := hmono
  have p1 := h.partner hz hzx h0
  have p2 := h.partner hz' hzx' h0'
  have a := hmin' _ p1.1 (p1.2.2.2.2.2.1.trans hτ)
  have b := hmin _ p2.1 (p2.2.2.2.2.2.1.trans hτ')
  omega

/-- If only one combination of at most `n` entries lies in a class, it is the least element of the
class, and nearby elements of the class lie above it in `S`. -/
theorem Big.unique (h : Big T B Z x) {n i0 j0 : ℕ} (hn : n ≤ 3) (h1 : 1 ≤ n) (hsum : i0 + j0 = n)
    (hu : ∀ i j, i + j ≤ n → i • (x : ZMod (gg S)) + j • T.τ x =
      i0 • (x : ZMod (gg S)) + j0 • T.τ x → i = i0 ∧ j = j0) :
    let z := i0 * x + j0 * P.π x
    z ∈ M P x ∧ x ≤ z + B ∧ z ≤ n * x + 3 * B ∧
      (∀ w ∈ M P x, (w : ZMod (gg S)) = z → z ≤ w) ∧
      (∀ w ∈ M P x, (w : ZMod (gg S)) = z → w ≤ z + B → ∃ s ∈ S, w = z + s) := by
  intro z
  obtain ⟨_, p1, p2, _, _⟩ := h.facts
  have hl := h.large
  have zcast : (z : ZMod (gg S)) = i0 • (x : ZMod (gg S)) + j0 • T.τ x := h.comb_cast i0 j0
  have zlow : x ≤ z + B := by
    rcases Nat.eq_zero_or_pos i0 with rfl | hi
    · have : P.π x ≤ j0 * P.π x := Nat.le_mul_of_pos_left _ (by omega)
      show x ≤ 0 * x + j0 * P.π x + B
      omega
    · have : x ≤ i0 * x := Nat.le_mul_of_pos_left _ hi
      show x ≤ i0 * x + j0 * P.π x + B
      omega
  have zup : z ≤ n * x + 3 * B := by
    have a1 : j0 * P.π x ≤ j0 * (x + B) := Nat.mul_le_mul_left _ p1
    have a2 : j0 * B ≤ 3 * B := Nat.mul_le_mul_right _ (by omega)
    have a3 : n * x = i0 * x + j0 * x := by rw [← hsum]; ring
    rw [mul_add] at a1
    show i0 * x + j0 * P.π x ≤ n * x + 3 * B
    omega
  refine ⟨comb_mem _ _, zlow, zup, h.least hn zup fun i j hij e => ?_, fun w hw hc hwz => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hu i j hij (e.trans zcast)
    exact le_rfl
  · obtain ⟨s, hs, i, j, hij, e, hcl⟩ := h.decomp hn hw (by omega)
    obtain ⟨rfl, rfl⟩ := hu i j hij ((hcl.symm.trans hc).trans zcast)
    exact ⟨s, hs, by rw [e]; show _ = i * x + j * P.π x + s; ring⟩

/-- A fixed residue cannot be reached by only one combination of entries. -/
theorem Big.no_lonely (h : Big T B Z x) {n i0 j0 : ℕ} (hn : n ≤ 3) (h1 : 1 ≤ n)
    (hsum : i0 + j0 = n)
    (hu : ∀ i j, i + j ≤ n → i • (x : ZMod (gg S)) + j • T.τ x =
      i0 • (x : ZMod (gg S)) + j0 • T.τ x → i = i0 ∧ j = j0)
    (h0 : i0 • (x : ZMod (gg S)) + j0 • T.τ x ≠ 0)
    (hfix : T.τ (i0 • (x : ZMod (gg S)) + j0 • T.τ x) = i0 • (x : ZMod (gg S)) + j0 • T.τ x) :
    False := by
  obtain ⟨hz, hzx, _, _, near⟩ := h.unique hn h1 hsum hu
  set z := i0 * x + j0 * P.π x with hzdef
  have zcast : (z : ZMod (gg S)) = i0 • (x : ZMod (gg S)) + j0 • T.τ x := h.comb_cast i0 j0
  have p := h.partner hz hzx (by rw [zcast]; exact h0)
  obtain ⟨s, hs, e⟩ := near _ p.1 (by rw [p.2.2.2.2.2.1, zcast, hfix]) p.2.1
  refine P.indep z p.2.2.2.2.1 ?_
  rw [e, add_comm]
  exact (adj S z).add_mem (mem_adj_of_mem hs) (self_mem_adj _ _)

end

/-! ### Labels -/

theorem addOrderOf_quot {S : AddSubmonoid ℕ} {g d : ℕ} (hg : 0 < g) (hd : d ∣ g) (hgg : gg S = g) :
    addOrderOf ((g / d : ℕ) : ZMod (gg S)) = d := by
  have hq : 0 < g / d := Nat.div_pos (Nat.le_of_dvd hg hd) (Nat.pos_of_dvd_of_pos hd hg)
  rw [ZMod.addOrderOf_coe _ (by omega), hgg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd (by omega)]

theorem label_eq {G : Type*} [AddGroup G] {e : G} {d n m : ℕ} (he : addOrderOf e = d) :
    n • e = m • e ↔ n % d = m % d := by
  rw [nsmul_eq_nsmul_iff_modEq, he]; rfl

/-! ### The gcd of `g⟨2, b⟩` -/

section
variable {g b : ℕ} {P : Pairing (two g b)}

/-- The data used throughout the case analysis. -/
structure Ctx (g b : ℕ) (P : Pairing (two g b)) where
  hg : 0 < g
  hge : Even g
  hb : b % 2 = 1
  hb3 : 2 < b
  T : Tau P

namespace Ctx
variable (C : Ctx g b P)
include C

theorem hS : ∃ s ∈ two g b, 0 < s := two_pos C.hg

theorem hgg : gg (two g b) = g := gg_two C.hb

/-- The residue `g/2`. -/
noncomputable def t (_ : Ctx g b P) : ZMod (gg (two g b)) := ((g / 2 : ℕ) : ZMod (gg (two g b)))

theorem t_spec : C.t ≠ 0 ∧ C.T.τ C.t = C.t := by
  have := half_fixed C.hS C.T (by rw [C.hgg]; exact C.hge)
  have e : gg (two g b) / 2 = g / 2 := by rw [C.hgg]
  unfold t
  rwa [e] at this

theorem t_add : C.t + C.t = 0 := by
  unfold t
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, C.hgg]
  obtain ⟨q, hq⟩ := C.hge
  exact ⟨1, by omega⟩

theorem moved_ne {r : ZMod (gg (two g b))} (hr : r ≠ 0) (h : C.T.τ r ≠ r) : C.T.τ r ≠ C.t := by
  intro c
  have := (C.T.inv r hr).2
  rw [c, C.t_spec.2] at this
  exact h (c.trans this)

theorem two_torsion {a : ZMod (gg (two g b))} (h : a + a = 0) : a = 0 ∨ a = C.t := by
  have := neZero_gg C.hS
  rcases eq_or_ne a 0 with ha | ha
  · exact Or.inl ha
  right
  have h1 : ((a.val + a.val : ℕ) : ZMod (gg (two g b))) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, h]
  have hd := (ZMod.natCast_eq_zero_iff _ _).1 h1
  have hv := ZMod.val_lt a
  have hv0 : a.val ≠ 0 := fun c => ha ((ZMod.val_eq_zero a).1 c)
  have e1 : a.val + a.val = gg (two g b) := by
    obtain ⟨c, hc⟩ := hd
    have : c < 2 := by
      by_contra h2
      have : gg (two g b) * 2 ≤ gg (two g b) * c := Nat.mul_le_mul_left _ (by omega)
      omega
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> omega
  have e2 : a.val = g / 2 := by have := C.hgg; omega
  unfold t
  rw [← e2, ZMod.natCast_zmod_val]

/-- A nonzero fixed residue other than `g/2` has odd order. -/
theorem fixed_odd {r : ZMod (gg (two g b))} (hr : r ≠ 0) (hfix : C.T.τ r = r)
    (heven : 2 ∣ addOrderOf r) : r = C.t := by
  have := neZero_gg C.hS
  by_contra hrt
  have hord : 0 < addOrderOf r := addOrderOf_pos r
  obtain ⟨j, hj⟩ := heven
  -- `j • r` is the element of order two
  have hjr : j • r = C.t := by
    have h2 : j • r + j • r = 0 := by
      rw [← add_nsmul, ← two_mul, ← hj, addOrderOf_nsmul_eq_zero]
    have h0 : j • r ≠ 0 := fun c => by
      have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero c)
      omega
    exact (C.two_torsion h2).resolve_left h0
  have hj2 : 2 ≤ j := by
    by_contra c
    have : j = 1 := by omega
    rw [this, one_nsmul] at hjr
    exact hrt hjr
  have hfix' : C.T.τ (r + C.t) = r + C.t := by
    have e : (j + 1) • r = r + C.t := by rw [succ_nsmul, hjr, add_comm]
    rw [← e]
    exact (multiples C.hS C.T r hr hfix (j + 1) (by omega) (by omega)).1
  have hr' : r + C.t ≠ 0 := by
    intro c
    apply hrt
    have := congrArg (· + C.t) c
    simpa [add_assoc, C.t_add] using this
  obtain ⟨X, hX⟩ := one_start C.hg C.hb C.hb3 C.T (r + r) (by
    intro c
    have h2 : (2 : ℕ) • r = 0 := by rw [two_nsmul]; exact c
    have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h2)
    omega) (by
    rw [← two_nsmul]
    exact (multiples C.hS C.T r hr hfix 2 (by omega) (by omega)).1)
  have m1 := (multiples C.hS C.T r hr hfix 2 (by omega) (by omega)).2
  have m2 : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg (two g b))) = r + C.t → x < P.π x →
      2 * x < P.π (2 * x) := by
    have e : (j + 1) • r = r + C.t := by rw [succ_nsmul, hjr, add_comm]
    have o : 2 < addOrderOf (r + C.t) := by
      -- `r + t` has the same double as `r`
      have d : (2 : ℕ) • (r + C.t) = (2 : ℕ) • r := by
        rw [nsmul_add, two_nsmul C.t, C.t_add, add_zero]
      by_contra c
      have h2 : (2 : ℕ) • (r + C.t) = 0 := by
        have h1 : 0 < addOrderOf (r + C.t) := addOrderOf_pos _
        have h3 : addOrderOf (r + C.t) ≠ 1 := fun h => hr' (AddMonoid.addOrderOf_eq_one_iff.1 h)
        rw [show (2 : ℕ) = addOrderOf (r + C.t) by omega, addOrderOf_nsmul_eq_zero]
      rw [d] at h2
      have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h2)
      omega
    exact (multiples C.hS C.T _ hr' hfix' 2 (by omega) o).2
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (m1.and m2)
  obtain ⟨x, hx, cx, sx⟩ := exists_start C.hS C.T r hr hfix (max X Y)
  obtain ⟨y, hy, cy, sy⟩ := exists_start C.hS C.T _ hr' hfix' (max X Y)
  have s1 := (hY x (by omega)).1 cx sx
  have s2 := (hY y (by omega)).2 cy sy
  have := hX (2 * x) (2 * y) (by omega) (by omega)
    (by rw [Nat.cast_mul, cx, Nat.cast_ofNat, two_mul])
    (by
      rw [Nat.cast_mul, cy, Nat.cast_ofNat, two_mul, add_add_add_comm, C.t_add, add_zero]) s1 s2
  -- the two starts lie in different classes modulo `2g`
  have h1 : x % g = y % g := by
    have e : (2 * x) % (2 * g) = (2 * y) % (2 * g) := by rwa [mul_comm g 2] at this
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at e
    omega
  have h2 : (x : ZMod (gg (two g b))) = y := by
    rw [ZMod.natCast_eq_natCast_iff, C.hgg]; exact h1
  rw [cx, cy] at h2
  exact C.t_spec.1 (left_eq_add.1 h2)

/-- `g/2` is the only nonzero fixed residue. -/
theorem fixed_only {r : ZMod (gg (two g b))} (hr : r ≠ 0) (hfix : C.T.τ r = r) : r = C.t := by
  by_contra hrt
  obtain ⟨m, hm⟩ : Odd (addOrderOf r) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun h => hrt (C.fixed_odd hr hfix h)
  have ord1 : addOrderOf r ≠ 1 := fun h => hr (AddMonoid.addOrderOf_eq_one_iff.1 h)
  have m1 : 1 ≤ m := by omega
  set u := r + C.t with hu
  have t0 := C.t_spec.1
  have tt := C.t_add
  have kill : (2 * m + 1) • r = 0 := by rw [← hm, addOrderOf_nsmul_eq_zero]
  have t2m : (2 * m) • C.t = 0 := by
    rw [mul_comm, mul_nsmul', two_nsmul, tt, nsmul_zero]
  have todd : (2 * m + 1) • C.t = C.t := by rw [succ_nsmul, t2m, zero_add]
  have dbl : u + u = r + r := by rw [hu, add_add_add_comm, tt, add_zero]
  have rr0 : r + r ≠ 0 := by
    intro c
    have h2 : (2 : ℕ) • r = 0 := by rw [two_nsmul]; exact c
    have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h2)
    omega
  have u0 : u ≠ 0 := fun c => rr0 (by rw [← dbl, c, add_zero])
  have ut : u ≠ C.t := fun c => hr (by
    have := congrArg (· + C.t) c
    simpa [hu, add_assoc, tt] using this)
  have umoved : C.T.τ u ≠ u := by
    intro c
    have hodd : ¬ 2 ∣ addOrderOf u := fun h => ut (C.fixed_odd u0 c h)
    obtain ⟨n, hn⟩ : Odd (addOrderOf u) := by
      rwa [← Nat.not_even_iff_odd, even_iff_two_dvd]
    have h1 : (2 * n + 1) • u = 0 := by rw [← hn, addOrderOf_nsmul_eq_zero]
    have tn : (2 * n + 1) • C.t = C.t := by
      rw [succ_nsmul, mul_comm, mul_nsmul', two_nsmul, tt, nsmul_zero, zero_add]
    rw [hu, nsmul_add, tn] at h1
    have h2 := congrArg ((2 * m + 1) • ·) h1
    simp only [nsmul_add, nsmul_zero] at h2
    rw [← mul_nsmul', mul_comm, mul_nsmul', kill, nsmul_zero, zero_add, todd] at h2
    exact t0 h2
  have hrr : C.T.τ (r + r) = r + r := by
    rw [← two_nsmul]
    exact (multiples C.hS C.T r hr hfix 2 (by omega) (by omega)).1
  obtain ⟨hv0, hvv⟩ := C.T.inv u u0
  set v := C.T.τ u with hv
  have vu : v ≠ u := umoved
  have vr : v ≠ r := by
    intro c
    rw [c, hfix] at hvv
    exact t0 (left_eq_add.1 (hvv.trans hu))
  have v2 : v ≠ r + r := by
    intro c
    rw [c, hrr] at hvv
    exact u0 (left_eq_add.1 (show u = u + u by rw [dbl, ← hvv]))
  have vv : v + v ≠ r + r := by
    intro c
    have : (v - u) + (v - u) = 0 := by
      rw [sub_add_sub_comm, c, dbl, sub_self]
    rcases C.two_torsion this with h | h
    · exact vu (sub_eq_zero.1 h)
    · apply vr
      rw [sub_eq_iff_eq_add] at h
      rw [h, hu, add_comm r, ← add_assoc, tt, zero_add]
  obtain ⟨B, Z, thr⟩ := exists_threshold C.hS C.T
  obtain ⟨x, hx, cx⟩ := exists_large_cast C.hS u (Z + 8 * B + 8)
  have big : Big C.T B Z x := ⟨thr, hx, by rw [cx]; exact u0⟩
  have e : (2 : ℕ) • (x : ZMod (gg (two g b))) + (0 : ℕ) • C.T.τ x = r + r := by
    rw [zero_nsmul, add_zero, two_nsmul, cx, dbl]
  refine big.no_lonely (n := 2) (i0 := 2) (j0 := 0) (by omega) (by omega) rfl ?_ (by rw [e]; exact rr0)
    (by rw [e]; exact hrr)
  intro i j hij h
  rw [e, cx, ← hv] at h
  have : i ≤ 2 := by omega
  have : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;>
    simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at h <;>
    first
      | exact ⟨rfl, rfl⟩
      | omega
      | exact absurd h.symm rr0
      | exact absurd (left_eq_add.1 (h.trans dbl.symm)) u0
      | exact absurd h v2
      | exact absurd (add_left_cancel (h.trans dbl.symm)) vu
      | exact absurd h vv

/-- The two residues with double `g/2` are partners. -/
theorem quarter {r : ZMod (gg (two g b))} (h2r : r + r = C.t) : C.T.τ r = r + C.t := by
  have t0 := C.t_spec.1
  have tt := C.t_add
  have r0 : r ≠ 0 := fun c => t0 (by rw [← h2r, c, add_zero])
  have rt : r ≠ C.t := fun c => t0 (by rw [← h2r, c, tt])
  have rmoved : C.T.τ r ≠ r := fun c => rt (C.fixed_only r0 c)
  obtain ⟨hv0, hvv⟩ := C.T.inv r r0
  by_contra hne
  set v := C.T.τ r with hv
  have vt : v ≠ C.t := by
    intro c
    rw [c, C.t_spec.2] at hvv
    exact rt hvv.symm
  have vr : r + v ≠ C.t := fun c => rmoved (add_left_cancel (c.trans h2r.symm))
  have vv : v + v ≠ C.t := by
    intro c
    have : (v - r) + (v - r) = 0 := by
      rw [sub_add_sub_comm, c, h2r, sub_self]
    rcases C.two_torsion this with h | h
    · exact rmoved (sub_eq_zero.1 h)
    · rw [sub_eq_iff_eq_add, add_comm] at h
      exact hne h
  obtain ⟨B, Z, thr⟩ := exists_threshold C.hS C.T
  obtain ⟨x, hx, cx⟩ := exists_large_cast C.hS r (Z + 8 * B + 8)
  have big : Big C.T B Z x := ⟨thr, hx, by rw [cx]; exact r0⟩
  have e : (2 : ℕ) • (x : ZMod (gg (two g b))) + (0 : ℕ) • C.T.τ x = C.t := by
    rw [zero_nsmul, add_zero, two_nsmul, cx, h2r]
  refine big.no_lonely (n := 2) (i0 := 2) (j0 := 0) (by omega) (by omega) rfl ?_ (by rw [e]; exact t0)
    (by rw [e]; exact C.t_spec.2)
  intro i j hij h
  rw [e, cx, ← hv] at h
  have : i ≤ 2 := by omega
  have : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;>
    simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at h <;>
    first
      | exact ⟨rfl, rfl⟩
      | omega
      | exact absurd h.symm t0
      | exact absurd h rt
      | exact absurd h vt
      | exact absurd h vr
      | exact absurd h vv

/-- The translation on the partner residue is the opposite one. -/
theorem delta_opp {r : ZMod (gg (two g b))} (hr : r ≠ 0) {c c' : ℤ}
    (h : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg (two g b))) = r → (P.π x : ℤ) = x + c)
    (h' : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg (two g b))) = C.T.τ r → (P.π x : ℤ) = x + c') :
    c' = -c := by
  obtain ⟨B, Z, thr⟩ := exists_threshold C.hS C.T
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨N', hN'⟩ := eventually_atTop.1 h'
  obtain ⟨x, hx, cx⟩ := exists_large_cast C.hS r (N + N' + Z + B)
  have x0 : (x : ZMod (gg (two g b))) ≠ 0 := by rw [cx]; exact hr
  obtain ⟨hD, _, h2, _, h4⟩ := thr x (by omega) x0
  have e1 := hN x (by omega) cx
  have e2 := hN' (P.π x) (by omega) (by rw [h4, cx])
  rw [P.invol x hD] at e2
  omega

/-- Six does not divide the gcd. -/
theorem not_six : ¬ 6 ∣ g := by
  intro h6
  set e : ZMod (gg (two g b)) := ((g / 6 : ℕ) : ZMod (gg (two g b))) with he
  have ord : addOrderOf e = 6 := addOrderOf_quot C.hg h6 C.hgg
  have te : C.t = (3 : ℕ) • e := by
    unfold t
    rw [he, nsmul_eq_mul, ← Nat.cast_mul]
    congr 1
    omega
  have t0 := C.t_spec.1
  have tt := C.t_add
  have lab : ∀ n m : ℕ, n • e = m • e ↔ n % 6 = m % 6 := fun n m => label_eq ord
  have e1 : (1 : ℕ) • e = e := one_nsmul e
  have e0 : e ≠ 0 := fun c => by
    have := (lab 1 0).1 (by rw [e1, zero_nsmul, c])
    omega
  have et : e ≠ C.t := fun c => by
    have := (lab 1 3).1 (by rw [e1, ← te, ← c])
    omega
  have emoved : C.T.τ e ≠ e := fun c => et (C.fixed_only e0 c)
  obtain ⟨s0, ss⟩ := C.T.inv e e0
  set s := C.T.τ e with hs
  have st : s ≠ C.t := fun c => by
    rw [c, C.t_spec.2] at ss
    exact et ss.symm
  have ee : e + e ≠ C.t := fun c => by
    have := (lab 2 3).1 (by rw [two_nsmul, c, te])
    omega
  have sst : s + s ≠ C.t := fun c => by
    have q := C.quarter c
    rw [ss] at q
    have h2 : e + e = C.t := by
      rw [q, add_add_add_comm, tt, add_zero, c]
    exact ee h2
  obtain ⟨c1, _, hc1⟩ := delta C.hg C.hb C.hb3 C.T e e0 emoved
  obtain ⟨B, Z, thr⟩ := exists_threshold C.hS C.T
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc1
  by_cases hst : e + s = C.t
  · obtain ⟨x, hx, cx⟩ := exists_large_cast C.hS e (Z + 8 * B + 8)
    have big : Big C.T B Z x := ⟨thr, hx, by rw [cx]; exact e0⟩
    have ev : (1 : ℕ) • (x : ZMod (gg (two g b))) + (1 : ℕ) • C.T.τ x = C.t := by
      rw [one_nsmul, one_nsmul, cx, ← hs, hst]
    refine big.no_lonely (n := 2) (i0 := 1) (j0 := 1) (by omega) (by omega) rfl ?_
      (by rw [ev]; exact t0) (by rw [ev]; exact C.t_spec.2)
    intro i j hij h
    rw [ev, cx, ← hs] at h
    have : i ≤ 2 := by omega
    have : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;>
      simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at h <;>
      first
        | exact ⟨rfl, rfl⟩
        | omega
        | exact absurd h.symm t0
        | exact absurd h et
        | exact absurd h st
        | exact absurd h ee
        | exact absurd h sst
  -- the first element of the class `g/2` uses three entries
  classical
  set A := (range 4).filter (fun k => (3 - k) • e + k • s = C.t) with hA
  have A0 : 0 ∈ A := by
    rw [hA, mem_filter]
    exact ⟨by simp, by rw [zero_nsmul, add_zero, te]⟩
  obtain ⟨k, hk, kmin⟩ := exists_min_image A (fun k : ℕ => (k : ℤ) * c1) ⟨0, A0⟩
  rw [hA, mem_filter, mem_range] at hk
  obtain ⟨hk4, hkt⟩ := hk
  have low : ∀ i j, i + j ≤ 2 → i • e + j • s ≠ C.t := by
    intro i j hij h
    have : i ≤ 2 := by omega
    have : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;>
      simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at h <;>
      first
        | omega
        | exact t0 h.symm
        | exact et h
        | exact st h
        | exact ee h
        | exact hst h
        | exact sst h
  obtain ⟨X, hX⟩ := one_start C.hg C.hb C.hb3 C.T C.t t0 C.t_spec.2
  have starts : ∀ x : ℕ, N + Z + 8 * B + 8 + X ≤ x → (x : ZMod (gg (two g b))) = e →
      ∃ z : ℕ, (z : ℤ) = 3 * x + k * c1 ∧ X ≤ z ∧ (z : ZMod (gg (two g b))) = C.t ∧ z < P.π z := by
    intro x hx cx
    have big : Big C.T B Z x := ⟨thr, by omega, by rw [cx]; exact e0⟩
    have hy := hN x (by omega) cx
    have val : ∀ i j : ℕ, i + j = 3 → ((i * x + j * P.π x : ℕ) : ℤ) = 3 * x + j * c1 := by
      intro i j h
      have : (i : ℤ) = 3 - j := by omega
      push_cast
      rw [hy, this]; ring
    set z := (3 - k) * x + k * P.π x with hz
    have zv : (z : ℤ) = 3 * x + k * c1 := val _ _ (by omega)
    have zc : (z : ZMod (gg (two g b))) = C.t := by
      rw [hz, big.comb_cast, cx, ← hs]; exact hkt
    have p1 := big.facts.2.1
    have zup : z ≤ 3 * x + 3 * B := by
      have a1 : k * P.π x ≤ k * (x + B) := Nat.mul_le_mul_left _ p1
      have a2 : k * B ≤ 3 * B := Nat.mul_le_mul_right _ (by omega)
      have a3 : 3 * x = (3 - k) * x + k * x := by rw [← add_mul]; congr 1; omega
      rw [mul_add] at a1
      omega
    have zlow : x ≤ z := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [hz, h0]; omega
      · have : B + B ≤ x := by omega
        have h1 : P.π x ≤ k * P.π x := Nat.le_mul_of_pos_left _ h0
        have h2 : x ≤ (3 - k) * x ∨ k = 3 := by
          rcases eq_or_ne k 3 with h | h
          · exact Or.inr h
          · exact Or.inl (Nat.le_mul_of_pos_left _ (by omega))
        rcases h2 with h2 | h2
        · omega
        · have := big.facts.2.2.1
          have : P.π x + P.π x ≤ k * P.π x := by
            rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)
          omega
    have least : ∀ w ∈ M P x, (w : ZMod (gg (two g b))) = (z : ZMod (gg (two g b))) → z ≤ w := by
      refine big.least (n := 3) le_rfl zup fun i j hij h => ?_
      rw [zc, cx, ← hs] at h
      have h3 : i + j = 3 := by
        by_contra c
        exact low i j (by omega) h
      have hj : j ∈ A := by
        rw [hA, mem_filter, mem_range]
        exact ⟨by omega, by rw [show 3 - j = i by omega]; exact h⟩
      have := kmin j hj
      have v := val i j h3
      omega
    have p := big.partner (comb_mem _ _) (show x ≤ z + B by omega) (by rw [zc]; exact t0)
    have le := least _ p.1 (by rw [p.2.2.2.2.2.1, zc, C.t_spec.2])
    exact ⟨z, zv, by omega, zc, lt_of_le_of_ne le (Ne.symm p.2.2.1)⟩
  obtain ⟨x, hx, cx⟩ := exists_large_cast C.hS e (N + Z + 8 * B + 8 + X)
  have cx' : ((x + g : ℕ) : ZMod (gg (two g b))) = e := by
    rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff g _).2 (by rw [C.hgg]), add_zero, cx]
  obtain ⟨z, zv, zX, zc, zs⟩ := starts x hx cx
  obtain ⟨z', zv', zX', zc', zs'⟩ := starts (x + g) (by omega) cx'
  have h := hX z z' zX zX' zc zc' zs zs'
  have ez : z' = z + g + g * 2 := by push_cast at zv'; omega
  rw [ez, Nat.add_mod_right] at h
  have h' : g * 2 ∣ (z + g) - z := (Nat.modEq_iff_dvd' (by omega)).1 h
  rw [Nat.add_sub_cancel_left] at h'
  have := Nat.le_of_dvd C.hg h'
  have := C.hg
  omega

/-- Eight does not divide the gcd. -/
theorem not_eight : ¬ 8 ∣ g := by
  intro h8
  set e : ZMod (gg (two g b)) := ((g / 8 : ℕ) : ZMod (gg (two g b))) with he
  have ord : addOrderOf e = 8 := addOrderOf_quot C.hg h8 C.hgg
  have te : C.t = (4 : ℕ) • e := by
    unfold t
    rw [he, nsmul_eq_mul, ← Nat.cast_mul]
    congr 1
    omega
  have t0 := C.t_spec.1
  have tt := C.t_add
  have lab : ∀ n m : ℕ, n • e = m • e ↔ n % 8 = m % 8 := fun n m => label_eq ord
  have z8 : (8 : ℕ) • e = 0 := by rw [← zero_nsmul e, lab]
  -- arithmetic of labels
  have comb : ∀ i j a c : ℕ, i • (a • e) + j • (c • e) = (i * a + j * c) • e := by
    intro i j a c
    rw [add_nsmul, mul_nsmul', mul_nsmul']
  have nz : ∀ a : ℕ, a % 8 ≠ 0 → a • e ≠ 0 := by
    intro a ha c
    rw [← zero_nsmul e, lab] at c
    omega
  have odd_moved : ∀ j : ℕ, j % 2 = 1 → C.T.τ (j • e) ≠ j • e := by
    intro j hj c
    have h := C.fixed_only (nz j (by omega)) c
    rw [te, lab] at h
    omega
  -- the residues `2e` and `6e` are partners
  have q2 : C.T.τ ((2 : ℕ) • e) = (6 : ℕ) • e := by
    rw [C.quarter (by rw [← add_nsmul, te]), te, ← add_nsmul]
  have q6 : C.T.τ ((6 : ℕ) • e) = (2 : ℕ) • e := by
    rw [← q2, (C.T.inv _ (nz 2 (by omega))).2]
  have qd : ∀ j : ℕ, j % 2 = 1 → C.T.τ ((2 * j) • e) = (6 * j) • e := by
    intro j hj
    rcases (show (2 * j) % 8 = 2 ∨ (2 * j) % 8 = 6 by omega) with h | h
    · rw [(lab (2 * j) 2).2 (by omega), q2, lab]; omega
    · rw [(lab (2 * j) 6).2 (by omega), q6, lab]; omega
  obtain ⟨B, Z, thr⟩ := exists_threshold C.hS C.T
  have mkbig : ∀ (j N : ℕ), j % 8 ≠ 0 → ∃ x, N ≤ x ∧ Big C.T B Z x ∧
      (x : ZMod (gg (two g b))) = j • e := by
    intro j N hj
    obtain ⟨x, hx, cx⟩ := exists_large_cast C.hS (j • e) (N + Z + 8 * B + 8)
    exact ⟨x, by omega, ⟨thr, by omega, by rw [cx]; exact nz j hj⟩, cx⟩
  -- the partner of an odd label is an odd label
  have partner : ∀ j : ℕ, j % 2 = 1 → C.T.τ (j • e) = (5 * j) • e ∨
      C.T.τ (j • e) = (7 * j) • e ∨ C.T.τ (j • e) = (3 * j) • e := by
    intro j hj
    set r := j • e with hr
    have r0 : r ≠ 0 := nz j (by omega)
    have rm := odd_moved j hj
    obtain ⟨s0, ss⟩ := C.T.inv r r0
    set s := C.T.τ r with hs
    set κ := (2 * j) • e with hκ
    have κ0 : κ ≠ 0 := nz _ (by omega)
    have τκ : C.T.τ κ = (6 * j) • e := qd j hj
    have s1 : s ≠ κ := by
      intro c
      rw [c, τκ, hr, lab] at ss
      omega
    obtain ⟨x, _, big, cx⟩ := mkbig j 0 (by omega)
    rw [← hr] at cx
    have two_x : ((2 * x + 0 * P.π x : ℕ) : ZMod (gg (two g b))) = κ := by
      rw [big.comb_cast, zero_nsmul, add_zero, cx, hr, ← mul_nsmul', hκ]
    have p1 := big.facts.2.1
    have p2 := big.facts.2.2.1
    have hl := big.large
    -- the least element of the class `κ`
    have low : ∀ i l, i + l ≤ 2 → i • r + l • s = κ → (i = 2 ∧ l = 0) ∨ (i = 0 ∧ l = 2 ∧ s + s = κ) := by
      intro i l hil h
      have : i ≤ 2 := by omega
      have : l ≤ 2 := by omega
      interval_cases i <;> interval_cases l <;>
        simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at h <;>
        first
          | omega
          | exact Or.inr ⟨rfl, rfl, h⟩
          | exact absurd h.symm κ0
          | exact absurd h s1
          | (rw [hr, hκ, lab] at h; omega)
          | (exfalso
             have h' : s = r := by
               have : r + s = r + r := by rw [h, hr, hκ, ← add_nsmul, two_mul]
               exact add_left_cancel this
             exact rm h')
    have ex : ∃ z, z ∈ M P x ∧ (z : ZMod (gg (two g b))) = κ ∧ x ≤ z + B ∧ z ≤ 2 * x ∧
        ∀ w ∈ M P x, (w : ZMod (gg (two g b))) = κ → z ≤ w := by
      by_cases hss : s + s = κ
      · set z := min (2 * x + 0 * P.π x) (0 * x + 2 * P.π x) with hz
        have c2 : ((0 * x + 2 * P.π x : ℕ) : ZMod (gg (two g b))) = κ := by
          rw [big.comb_cast, zero_nsmul, zero_add, cx, ← hs, two_nsmul, hss]
        have zc : (z : ZMod (gg (two g b))) = κ := by
          rcases min_choice (2 * x + 0 * P.π x) (0 * x + 2 * P.π x) with h | h
          · rw [hz, h, two_x]
          · rw [hz, h, c2]
        have zm : z ∈ M P x := by
          rcases min_choice (2 * x + 0 * P.π x) (0 * x + 2 * P.π x) with h | h
          · rw [hz, h]; exact comb_mem _ _
          · rw [hz, h]; exact comb_mem _ _
        refine ⟨z, zm, zc, by omega, by omega, fun w hw hwc => ?_⟩
        refine big.least (n := 2) (z := z) (by omega) (by omega) (fun i l hil h => ?_) w hw
          (hwc.trans zc.symm)
        rw [zc, cx, ← hs] at h
        rcases low i l hil h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
        · exact min_le_left _ _
        · exact min_le_right _ _
      · refine ⟨_, comb_mem 2 0, two_x, by omega, by omega, fun w hw hwc => ?_⟩
        refine big.least (n := 2) (z := 2 * x + 0 * P.π x) (by omega) (by omega)
          (fun i l hil h => ?_) w hw (hwc.trans two_x.symm)
        rw [two_x, cx, ← hs] at h
        rcases low i l hil h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, c⟩
        · exact le_rfl
        · exact absurd c hss
    obtain ⟨z, zm, zc, zx, zup, least⟩ := ex
    have p := big.partner zm zx (by rw [zc]; exact κ0)
    have pc : (P.π z : ZMod (gg (two g b))) = (6 * j) • e := by rw [p.2.2.2.2.2.1, zc, τκ]
    have := p.2.1
    obtain ⟨σ, _, i, l, hil, _, hcl⟩ := big.decomp (n := 2) (by omega) p.1 (by omega)
    rw [pc, cx, ← hs] at hcl
    have : i ≤ 2 := by omega
    have : l ≤ 2 := by omega
    interval_cases i <;> interval_cases l <;>
      simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero, zero_add] at hcl
    all_goals try (exfalso; omega)
    · exact absurd hcl (nz _ (by omega))
    · -- the partner itself
      exfalso
      rw [← hcl] at ss
      have h6 : C.T.τ ((6 * j) • e) = (2 * j) • e := by
        have h := (C.T.inv _ (nz (2 * j) (by omega))).2
        rwa [qd j hj] at h
      rw [h6, hr, lab] at ss
      omega
    · -- `s + s = κ'`
      have h0 : (s - (3 * j) • e) + (s - (3 * j) • e) = 0 := by
        rw [sub_add_sub_comm, ← hcl, ← add_nsmul, show 3 * j + 3 * j = 6 * j by ring, sub_self]
      rcases C.two_torsion h0 with h | h
      · exact Or.inr (Or.inr (sub_eq_zero.1 h))
      · refine Or.inr (Or.inl ?_)
        rw [sub_eq_iff_eq_add] at h
        rw [h, te, ← add_nsmul, lab]
        omega
    · exfalso
      rw [hr, lab] at hcl
      omega
    · refine Or.inl (add_left_cancel (a := r) (hcl.symm.trans ?_))
      rw [hr, ← add_nsmul, show j + 5 * j = 6 * j by ring]
    · exfalso
      rw [hr, ← add_nsmul, lab] at hcl
      omega
  -- the three possible matchings
  have odd1 := partner 1 rfl
  have odd3 := partner 3 rfl
  have odd5 := partner 5 rfl
  rw [one_nsmul] at odd1
  have inv1 : ∀ j : ℕ, j % 2 = 1 → ∀ k : ℕ, C.T.τ (j • e) = k • e → C.T.τ (k • e) = j • e := by
    intro j hj k h
    rw [← h, (C.T.inv _ (nz j (by omega))).2]
  have tau1 : C.T.τ e = (3 : ℕ) • e ∨ C.T.τ e = (5 : ℕ) • e ∨ C.T.τ e = (7 : ℕ) • e := by
    rcases odd1 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  -- unique representations for a pair with labels `a`, `c`
  have hu : ∀ (x a c n i0 j0 : ℕ), n ≤ 3 → (x : ZMod (gg (two g b))) = a • e →
      C.T.τ x = c • e →
      (∀ i < 4, ∀ j < 4, i + j ≤ n → (i * a + j * c) % 8 = (i0 * a + j0 * c) % 8 →
        i = i0 ∧ j = j0) →
      ∀ i j, i + j ≤ n → i • (x : ZMod (gg (two g b))) + j • C.T.τ x =
        i0 • (x : ZMod (gg (two g b))) + j0 • C.T.τ x → i = i0 ∧ j = j0 := by
    intro x a c n i0 j0 hn cx cy h i j hij eq
    rw [cy, cx, comb, comb, lab] at eq
    exact h i (by omega) j (by omega) hij eq
  have val : ∀ (x a c i j : ℕ), (x : ZMod (gg (two g b))) = a • e → C.T.τ x = c • e →
      i • (x : ZMod (gg (two g b))) + j • C.T.τ x = (i * a + j * c) • e := by
    intro x a c i j cx cy
    rw [cy, cx, comb]
  rcases tau1 with h13 | h15 | h17
  · -- `1` with `3`
    obtain ⟨x, _, big, cx⟩ := mkbig 1 0 (by omega)
    have cy : C.T.τ x = (3 : ℕ) • e := by rw [cx, one_nsmul, h13]
    have v : (1 : ℕ) • (x : ZMod (gg (two g b))) + (1 : ℕ) • C.T.τ x = C.t := by
      rw [val x 1 3 1 1 cx cy, te]
    exact big.no_lonely (n := 2) (i0 := 1) (j0 := 1) (by omega) (by omega) rfl
      (hu x 1 3 2 1 1 (by omega) cx cy (by decide))
      (by rw [v]; exact t0) (by rw [v]; exact C.t_spec.2)
  · -- `1` with `5`, and hence `3` with `7`
    have h37 : C.T.τ ((3 : ℕ) • e) = (7 : ℕ) • e := by
      have h51 : C.T.τ ((5 : ℕ) • e) = (1 : ℕ) • e := inv1 1 rfl 5 (by rw [one_nsmul, h15])
      rcases odd3 with h | h | h
      · rw [h, lab]
      · rw [(lab (7 * 3) 5).2 (by omega)] at h
        have h' := inv1 3 rfl 5 h
        rw [h51, lab] at h'
        omega
      · rw [(lab (3 * 3) 1).2 (by omega)] at h
        have h' := inv1 3 rfl 1 h
        rw [one_nsmul, h15, lab] at h'
        omega
    -- the translation from a class to its partner is positive
    have up : ∀ (j k : ℕ) (κ : ZMod (gg (two g b))), j % 2 = 1 → C.T.τ (j • e) = k • e →
        k % 2 = 1 → κ = (2 * j) • e → (2 * k) % 8 = (2 * j) % 8 → (j + k) % 8 = (6 * j) % 8 →
        (∀ i < 4, ∀ l < 4, i + l ≤ 2 → (i * j + l * k) % 8 = (6 * j) % 8 → i = 1 ∧ l = 1) →
        ∀ c : ℤ, (∀ᶠ z : ℕ in atTop, (z : ZMod (gg (two g b))) = κ → (P.π z : ℤ) = z + c) →
          0 < c := by
      intro j k κ hj hjk hk hκ h2 h6 huniq c hc
      obtain ⟨N, hN⟩ := eventually_atTop.1 hc
      obtain ⟨x, hx, big, cx⟩ := mkbig j (N + B) (by omega)
      have cy : C.T.τ x = k • e := by rw [cx, hjk]
      have p1 := big.facts.2.1
      have p2 := big.facts.2.2.1
      have hl := big.large
      have ne : P.π x ≠ x := big.facts.2.2.2.1
      set z := min (2 * x) (2 * P.π x) with hz
      have zc : (z : ZMod (gg (two g b))) = κ := by
        rcases min_choice (2 * x) (2 * P.π x) with h | h
        · rw [hz, h, Nat.cast_mul, cx, hκ, Nat.cast_ofNat, mul_nsmul', two_mul, two_nsmul]
        · rw [hz, h, Nat.cast_mul, big.facts.2.2.2.2, cy, hκ, Nat.cast_ofNat,
            (lab (2 * j) (2 * k)).2 h2.symm, mul_nsmul', two_mul, two_nsmul]
      have zm : z ∈ M P x := by
        rcases min_choice (2 * x) (2 * P.π x) with h | h
        · rw [hz, h]
          have := comb_mem (P := P) (x := x) 2 0
          rwa [zero_mul, add_zero] at this
        · rw [hz, h]
          have := comb_mem (P := P) (x := x) 0 2
          rwa [zero_mul, zero_add] at this
      have p := big.partner zm (by omega) (by rw [zc, hκ]; exact nz _ (by omega))
      have pc : (P.π z : ZMod (gg (two g b))) = (6 * j) • e := by
        rw [p.2.2.2.2.2.1, zc, hκ, qd j hj]
      have := p.2.1
      obtain ⟨σ, _, i, l, hil, eq, hcl⟩ := big.decomp (n := 2) (by omega) p.1 (by omega)
      rw [pc, val x j k i l cx cy, lab] at hcl
      obtain ⟨rfl, rfl⟩ := huniq i (by omega) l (by omega) hil hcl.symm
      have := hN z (by omega) zc
      omega
    have m2 : C.T.τ ((2 : ℕ) • e) ≠ (2 : ℕ) • e := by
      rw [q2]
      intro c
      rw [lab] at c
      omega
    obtain ⟨c, _, hc⟩ := delta C.hg C.hb C.hb3 C.T _ (nz 2 (by omega)) m2
    have m6 : C.T.τ (C.T.τ ((2 : ℕ) • e)) ≠ C.T.τ ((2 : ℕ) • e) := by
      rw [(C.T.inv _ (nz 2 (by omega))).2]
      exact m2.symm
    obtain ⟨c', _, hc'⟩ := delta C.hg C.hb C.hb3 C.T _ (C.T.inv _ (nz 2 (by omega))).1 m6
    have opp := C.delta_opp (nz 2 (by omega)) hc hc'
    rw [q2] at hc'
    have pos1 := up 1 5 _ rfl (by rw [one_nsmul, h15]) rfl rfl (by omega) (by omega) (by decide) c hc
    have pos3 := up 3 7 _ rfl h37 rfl rfl (by omega) (by omega) (by decide) c' hc'
    omega
  · -- `1` with `7`, and hence `3` with `5`
    have h35 : C.T.τ ((3 : ℕ) • e) = (5 : ℕ) • e := by
      have h71 : C.T.τ ((7 : ℕ) • e) = (1 : ℕ) • e := inv1 1 rfl 7 (by rw [one_nsmul, h17])
      rcases odd3 with h | h | h
      · rw [(lab (5 * 3) 7).2 (by omega)] at h
        have h' := inv1 3 rfl 7 h
        rw [h71, lab] at h'
        omega
      · rw [h, lab]
      · rw [(lab (3 * 3) 1).2 (by omega)] at h
        have h' := inv1 3 rfl 1 h
        rw [one_nsmul, h17, lab] at h'
        omega
    have e1 : (1 : ℕ) • e = e := one_nsmul e
    have m1 : C.T.τ e ≠ e := by
      have := odd_moved 1 rfl
      rwa [e1] at this
    have e0 : e ≠ 0 := by
      have := nz 1 (by omega)
      rwa [e1] at this
    -- the translations involved
    have dat : ∀ r : ZMod (gg (two g b)), r ≠ 0 → C.T.τ r ≠ r → ∃ c : ℤ, c ≠ 0 ∧
        ∀ᶠ x : ℕ in atTop, (x : ZMod (gg (two g b))) = r → (P.π x : ℤ) = x + c :=
      fun r h1 h2 => delta C.hg C.hb C.hb3 C.T r h1 h2
    have m2 : C.T.τ ((2 : ℕ) • e) ≠ (2 : ℕ) • e := by
      rw [q2]; intro c; rw [lab] at c; omega
    have m3 := odd_moved 3 rfl
    have m6 : C.T.τ ((6 : ℕ) • e) ≠ (6 : ℕ) • e := by
      rw [q6]; intro c; rw [lab] at c; omega
    obtain ⟨c1, c10, h1⟩ := dat e e0 m1
    obtain ⟨c2, _, h2⟩ := dat _ (nz 2 (by omega)) m2
    obtain ⟨c3, _, h3⟩ := dat _ (nz 3 (by omega)) m3
    obtain ⟨c6, _, h6⟩ := dat _ (nz 6 (by omega)) m6
    obtain ⟨c5, _, h5⟩ := dat _ (nz 5 (by omega)) (odd_moved 5 rfl)
    have o35 : c5 = -c3 := C.delta_opp (nz 3 (by omega)) h3 (by rw [h35]; exact h5)
    have opp : c6 = -c2 := C.delta_opp (nz 2 (by omega)) h2 (by rw [q2]; exact h6)
    have opp' : c2 = -c6 := by omega
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (h6.and h5))))
    -- two least elements which are partners
    have link : ∀ (x i j i' j' n k k' : ℕ) (a c : ℕ) (d : ℤ), Big C.T B Z x →
        (x : ZMod (gg (two g b))) = a • e → C.T.τ x = c • e → 1 ≤ n → n ≤ 3 →
        i + j = n → i' + j' = n →
        (∀ p < 4, ∀ q < 4, p + q ≤ n → (p * a + q * c) % 8 = (i * a + j * c) % 8 → p = i ∧ q = j) →
        (∀ p < 4, ∀ q < 4, p + q ≤ n → (p * a + q * c) % 8 = (i' * a + j' * c) % 8 →
          p = i' ∧ q = j') →
        (i * a + j * c) % 8 = k % 8 → (i' * a + j' * c) % 8 = k' % 8 → k % 8 ≠ 0 → k' % 8 ≠ 0 →
        C.T.τ (k • e) = k' • e →
        N ≤ i * x + j * P.π x → N ≤ i' * x + j' * P.π x →
        (∀ z : ℕ, N ≤ z → (z : ZMod (gg (two g b))) = k • e → (P.π z : ℤ) = z + d) →
        (∀ z : ℕ, N ≤ z → (z : ZMod (gg (two g b))) = k' • e → (P.π z : ℤ) = z - d) →
        ((i' * x + j' * P.π x : ℕ) : ℤ) = ((i * x + j * P.π x : ℕ) : ℤ) + d := by
      intro x i j i' j' n k k' a c d big cx cy n1 n3 s s' u u' lk lk' k0 k0' tk N1 N2 D D'
      have U := big.unique n3 n1 s (hu x a c n i j n3 cx cy u)
      have U' := big.unique n3 n1 s' (hu x a c n i' j' n3 cx cy u')
      have zc : ((i * x + j * P.π x : ℕ) : ZMod (gg (two g b))) = k • e := by
        rw [big.comb_cast, val x a c i j cx cy, lab]; exact lk
      have zc' : ((i' * x + j' * P.π x : ℕ) : ZMod (gg (two g b))) = k' • e := by
        rw [big.comb_cast, val x a c i' j' cx cy, lab]; exact lk'
      have tk' : C.T.τ (k' • e) = k • e := by
        rw [← tk, (C.T.inv _ (nz k k0)).2]
      have := big.least_partner U.1 U'.1 U.2.1 U'.2.1 (by rw [zc]; exact nz k k0)
        (by rw [zc']; exact nz k' k0') (by rw [zc, zc', tk]) (by rw [zc, zc', tk'])
        U.2.2.2.1 U'.2.2.2.1 ⟨d, D _ N1 zc, D' _ N2 zc'⟩
      have h := D _ N1 zc
      rw [this] at h
      exact h
    have big_le : ∀ x i j : ℕ, Big C.T B Z x → N + B ≤ x → 1 ≤ i + j → N ≤ i * x + j * P.π x := by
      intro x i j big hx hij
      have := big.facts.2.2.1
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have : P.π x ≤ j * P.π x := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have : x ≤ i * x := Nat.le_mul_of_pos_left _ hi
        omega
    -- the pair with labels `1`, `7`
    obtain ⟨x, hx, big, cx⟩ := mkbig 1 (N + B) (by omega)
    have cy : C.T.τ x = (7 : ℕ) • e := by rw [cx, e1, h17]
    have dx : (P.π x : ℤ) = x + c1 := (hN x (by omega)).1 (by rw [cx, e1])
    have t2 : C.T.τ ((2 : ℕ) • e) = (6 : ℕ) • e := q2
    have t3 := h35
    have l2 := link x 2 0 0 2 2 2 6 1 7 c2 big cx cy (by omega) (by omega) rfl rfl
      (by decide) (by decide) rfl rfl (by omega) (by omega) t2
      (big_le x 2 0 big hx (by omega)) (big_le x 0 2 big hx (by omega))
      (fun z hz c => (hN z hz).2.1 c)
      (fun z hz c => by rw [(hN z hz).2.2.2.1 c, opp, sub_eq_add_neg])
    have l3 := link x 3 0 0 3 3 3 5 1 7 c3 big cx cy (by omega) (by omega) rfl rfl
      (by decide) (by decide) rfl rfl (by omega) (by omega) t3
      (big_le x 3 0 big hx (by omega)) (big_le x 0 3 big hx (by omega))
      (fun z hz c => (hN z hz).2.2.1 c)
      (fun z hz c => by rw [(hN z hz).2.2.2.2 c, o35, sub_eq_add_neg])
    -- the pair with labels `3`, `5`
    have d2 : c2 = 2 * c1 := by push_cast at l2; omega
    have d3 : c3 = 3 * c1 := by push_cast at l3; omega
    obtain ⟨y, hy, big', cy3⟩ := mkbig 3 (N + B) (by omega)
    have cy5 : C.T.τ y = (5 : ℕ) • e := by rw [cy3, h35]
    have dy : (P.π y : ℤ) = y + c3 := (hN y (by omega)).2.2.1 cy3
    have l6 := link y 2 0 0 2 2 6 2 3 5 c6 big' cy3 cy5 (by omega) (by omega) rfl rfl
      (by decide) (by decide) rfl rfl (by omega) (by omega) q6
      (big_le y 2 0 big' hy (by omega)) (big_le y 0 2 big' hy (by omega))
      (fun z hz c => (hN z hz).2.2.2.1 c)
      (fun z hz c => by rw [(hN z hz).2.1 c, opp', sub_eq_add_neg])
    have d6 : c6 = 2 * c3 := by push_cast at l6; omega
    omega

end Ctx

end

/-! ### The classification -/

theorem not_isP_of_le_closure {S : AddSubmonoid ℕ} (hP : IsP S) {x : ℕ} (hx : Safe S x)
    (h : adj S x = AddSubmonoid.closure {x}) (h5 : x.Prime) (h5' : 5 ≤ x) : False :=
  not_isP_adj hP hx (h ▸ isP_prime h5 h5')

/-- A P-position `g⟨2, b⟩` with even `g` which carries a pairing is `⟨4, 6⟩` or `⟨8, 12⟩`. -/
theorem two_classify {g b : ℕ} (hg : 0 < g) (hge : Even g) (hb : b % 2 = 1) (hb3 : 2 < b)
    (P : Pairing (two g b)) (hP : IsP (two g b)) :
    two g b = AddSubmonoid.closure {4, 6} ∨ two g b = AddSubmonoid.closure {8, 12} := by
  have hS := two_pos (b := b) hg
  obtain ⟨T⟩ := tau_nonempty P hS
  let C : Ctx g b P := ⟨hg, hge, hb, hb3, T⟩
  have primes : ∀ p, p.Prime → p ∣ g → p = 2 ∨ p = 3 := by
    intro p hp hpg
    by_contra c
    rw [not_or] at c
    have p5 : 5 ≤ p := by
      have := hp.two_le
      rcases (show p = 4 ∨ 5 ≤ p by omega) with rfl | h
      · exact absurd hp (by decide)
      · exact h
    have even_mem : ∀ s ∈ two g b, 2 ∣ s ∧ p ∣ s := by
      intro s hs
      obtain ⟨k, _, rfl⟩ := mem_scaled.1 hs
      exact ⟨dvd_mul_of_dvd_left (even_iff_two_dvd.1 hge) k, dvd_mul_of_dvd_left hpg k⟩
    have safe : Safe (two g b) p := by
      refine ⟨hp.two_le, fun h => ?_⟩
      have := hp.eq_two_or_odd
      have := (even_mem p h).1
      omega
    refine not_isP_of_le_closure hP safe ?_ hp p5
    refine le_antisymm (adj_le (fun s hs => ?_) (AddSubmonoid.subset_closure rfl)) ?_
    · obtain ⟨k, hk⟩ := (even_mem s hs).2
      rw [AddSubmonoid.mem_closure_singleton]
      exact ⟨k, by rw [hk, smul_eq_mul, mul_comm]⟩
    · rw [AddSubmonoid.closure_le, Set.singleton_subset_iff]
      exact self_mem_adj _ _
  have g24 : g = 2 ∨ g = 4 := by
    have no3 : ¬ 3 ∣ g := fun h => C.not_six (by
      have := even_iff_two_dvd.1 hge
      omega)
    have only2 : ∀ p, p.Prime → p ∣ g → p = 2 := by
      intro p hp hpg
      rcases primes p hp hpg with h | h
      · exact h
      · exact absurd (h ▸ hpg) no3
    have pow := Nat.eq_prime_pow_of_unique_prime_dvd hg.ne' (fun {p} hp h => only2 p hp h)
    have le2 : g.primeFactorsList.length ≤ 2 := by
      by_contra c
      apply C.not_eight
      rw [pow]
      exact Nat.pow_dvd_pow 2 (show 3 ≤ g.primeFactorsList.length by omega)
    have := Nat.even_iff.1 hge
    revert pow le2
    generalize g.primeFactorsList.length = n
    intro pow le2
    interval_cases n <;> omega
  -- the second generator
  have gen : ∀ x y z : ℕ, y ∈ AddSubmonoid.closure ({x, z} : Set ℕ) →
      adj (AddSubmonoid.closure {x, y}) z = AddSubmonoid.closure {x, z} := by
    intro x y z hy
    refine le_antisymm (adj_le ?_ (AddSubmonoid.subset_closure (by simp))) ?_
    · rw [AddSubmonoid.closure_le]
      rintro w (rfl | rfl)
      · exact AddSubmonoid.subset_closure (by simp)
      · exact hy
    · rw [AddSubmonoid.closure_le]
      rintro w (rfl | rfl)
      · exact mem_adj_of_mem (AddSubmonoid.subset_closure (by simp))
      · exact self_mem_adj _ _
  have finish : ∀ u v : ℕ, two g b = AddSubmonoid.closure {u, g * b} → u = g * 2 → v = g * 3 →
      IsP (AddSubmonoid.closure {u, v}) → g * b ∈ AddSubmonoid.closure ({u, v} : Set ℕ) →
      b = 3 := by
    intro u v e hu hv hPv hmem
    by_contra c
    have safe : Safe (two g b) v := by
      refine ⟨by omega, fun h => ?_⟩
      rcases two_elem h with h | h
      · rw [hv] at h
        have := Nat.mod_eq_zero_of_dvd h
        rw [Nat.mul_mod_mul_left] at this
        omega
      · have : g * 3 < g * b := Nat.mul_lt_mul_of_pos_left (by omega) hg
        omega
    refine not_isP_adj hP safe ?_
    rw [e, gen u (g * b) v hmem]
    exact hPv
  have mem : ∀ u v : ℕ, u = g * 2 → v = g * 3 → g * b ∈ AddSubmonoid.closure ({u, v} : Set ℕ) := by
    intro u v hu hv
    rw [mem_pair]
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 3 := ⟨(b - 3) / 2, by omega⟩
    exact ⟨k, 1, by rw [hu, hv, hk]; ring⟩
  have P46 := (fixedReply_four_six 0).isP
  have P812 := (fixedReply_eight_twelve 0).isP
  rcases g24 with h | h
  · left
    have b3 : b = 3 := finish 4 6 (by rw [h]) (by rw [h]) (by rw [h]) P46
      (mem 4 6 (by rw [h]) (by rw [h]))
    unfold two
    rw [h, b3]
  · right
    have b3 : b = 3 := finish 8 12 (by rw [h]) (by rw [h]) (by rw [h]) P812
      (mem 8 12 (by rw [h]) (by rw [h]))
    unfold two
    rw [h, b3]

/-- **Classification of two-round fixed replies.** Among the positions generated by two positive
integers with even gcd, those from which the player who does not move has a winning strategy
using one reply function on large moves for two rounds are `⟨4, 6⟩` and `⟨8, 12⟩`. -/
theorem fixedReply_two_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (heven : Even (Nat.gcd x y)) :
    (∃ f N, FixedReply f N 2 (AddSubmonoid.closure {x, y})) ↔
      AddSubmonoid.closure ({x, y} : Set ℕ) = AddSubmonoid.closure {4, 6} ∨
      AddSubmonoid.closure ({x, y} : Set ℕ) = AddSubmonoid.closure {8, 12} := by
  constructor
  swap
  · rintro (h | h)
    · exact ⟨blok, 0, h ▸ fixedReply_four_six 2⟩
    · exact ⟨blok, 0, h ▸ fixedReply_eight_twelve 2⟩
  rintro ⟨f, N, h⟩
  -- order the two generators
  obtain ⟨x, y, hx, hxy, heven, h, e⟩ : ∃ x' y' : ℕ, 0 < x' ∧ x' ≤ y' ∧ Even (Nat.gcd x' y') ∧
      FixedReply f N 2 (AddSubmonoid.closure {x', y'}) ∧
      AddSubmonoid.closure ({x, y} : Set ℕ) = AddSubmonoid.closure {x', y'} := by
    rcases le_total x y with c | c
    · exact ⟨x, y, hx, c, heven, h, rfl⟩
    · exact ⟨y, x, hy, c, by rwa [Nat.gcd_comm], by rwa [Set.pair_comm], by rw [Set.pair_comm]⟩
  rw [e]
  obtain ⟨g, a, b, hg, hab, rfl, rfl, hge⟩ : ∃ g a b : ℕ, 0 < g ∧ Nat.Coprime a b ∧
      x = g * a ∧ y = g * b ∧ Even g := by
    obtain ⟨a, b, hab, hxa, hyb⟩ := Nat.exists_coprime x y
    exact ⟨_, a, b, Nat.gcd_pos_of_pos_left _ hx, hab, by rw [mul_comm]; exact hxa,
      by rw [mul_comm]; exact hyb, heven⟩
  clear heven
  have a0 : 0 < a := Nat.pos_of_mul_pos_left hx
  have ab : a ≤ b := Nat.le_of_mul_le_mul_left hxy hg
  have hS : ∃ s ∈ AddSubmonoid.closure ({g * a, g * b} : Set ℕ), 0 < s :=
    ⟨g * a, AddSubmonoid.subset_closure (by simp), hx⟩
  obtain ⟨P, _⟩ := exists_pairing h hS
  have hae : Even a := by
    have := even_quot P hS (by rw [gg_scaled hab]; exact hge)
    rcases lt_or_eq_of_le ab with c | c
    · rwa [mm_scaled hg a0 c, gg_scaled hab, Nat.mul_div_cancel_left _ hg] at this
    · have a1 : a = 1 := by
        rw [← c] at hab
        exact (Nat.coprime_self a).1 hab
      have m : mm (AddSubmonoid.closure ({g * a, g * b} : Set ℕ)) = g := by
        have mem : g ∈ AddSubmonoid.closure ({g * a, g * b} : Set ℕ) :=
          AddSubmonoid.subset_closure (by rw [a1, mul_one]; simp)
        refine le_antisymm (mm_le mem hg) ?_
        exact Nat.le_of_dvd (mm_spec hS).2 (by
          have := gg_dvd_mm hS
          rwa [gg_scaled hab] at this)
      rw [m, gg_scaled hab, Nat.div_self hg] at this
      exact absurd this (by decide)
  have a2 : 2 ≤ a := by
    obtain ⟨k, hk⟩ := hae
    omega
  have lt : a < b := by
    rcases lt_or_eq_of_le ab with c | c
    · exact c
    · rw [← c] at hab
      have := (Nat.coprime_self a).1 hab
      omega
  have two_a : a = 2 := columns hg hge hae a2 lt hab P
  subst two_a
  have hb : b % 2 = 1 :=
    Nat.odd_iff.1 (Nat.coprime_two_left.1 hab)
  exact two_classify hg hge hb lt P h.isP

end SylverCoinage16
