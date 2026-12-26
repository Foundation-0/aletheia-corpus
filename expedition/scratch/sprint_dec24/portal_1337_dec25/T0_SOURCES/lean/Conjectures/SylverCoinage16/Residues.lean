import Conjectures.SylverCoinage16.Pairing
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# The residue argument

Consequences of a pairing of the large gaps, for a position with even or arbitrary gcd `g`
and least positive element `m`.
-/

namespace SylverCoinage16

open Filter Finset

variable {S : AddSubmonoid ℕ} (P : Pairing S)

/-- The gcd of a position. -/
noncomputable def gg (S : AddSubmonoid ℕ) : ℕ := Nat.setGcd (S : Set ℕ)

/-- The least positive element of a position. -/
noncomputable def mm (S : AddSubmonoid ℕ) : ℕ := sInf {s | s ∈ S ∧ 0 < s}

theorem mm_spec (hS : ∃ s ∈ S, 0 < s) : mm S ∈ S ∧ 0 < mm S :=
  Nat.sInf_mem (s := {s | s ∈ S ∧ 0 < s}) hS

theorem mm_le {s : ℕ} (hs : s ∈ S) (h0 : 0 < s) : mm S ≤ s := Nat.sInf_le ⟨hs, h0⟩

theorem gg_dvd {s : ℕ} (hs : s ∈ S) : gg S ∣ s := Nat.setGcd_dvd_of_mem hs

theorem gg_pos (hS : ∃ s ∈ S, 0 < s) : 0 < gg S := by
  obtain ⟨s, hs, h0⟩ := hS
  exact Nat.pos_of_dvd_of_pos (gg_dvd hs) h0

theorem gg_dvd_mm (hS : ∃ s ∈ S, 0 < s) : gg S ∣ mm S := gg_dvd (mm_spec hS).1

theorem mem_of_large (S : AddSubmonoid ℕ) : ∀ᶠ n in atTop, gg S ∣ n → n ∈ S := by
  obtain ⟨n, hn⟩ := Nat.exists_mem_closure_of_ge (S : Set ℕ)
  rw [AddSubmonoid.closure_eq] at hn
  exact eventually_atTop.2 ⟨n, hn⟩

theorem cast_of_mem {s : ℕ} (hs : s ∈ S) : (s : ZMod (gg S)) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).2 (gg_dvd hs)

theorem notMem_of_cast {x : ℕ} (h : (x : ZMod (gg S)) ≠ 0) : x ∉ S :=
  fun c => h (cast_of_mem c)

theorem large_dom (P : Pairing S) : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) ≠ 0 → P.Dom x := by
  filter_upwards [P.large] with x hx h
  exact hx (notMem_of_cast h)

/-- Partners are at bounded distance. -/
theorem bounded (P : Pairing S) (hS : ∃ s ∈ S, 0 < s) :
    ∃ B, ∀ x, P.Dom x → P.π x ≤ x + B := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 P.large
  obtain ⟨hm, hm0⟩ := mm_spec hS
  set m := mm S
  set X1 := X + 2 * m + 1
  set B := max m ((range X1).sup P.π)
  refine ⟨B, fun x => ?_⟩
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    set y := P.π x with hy
    by_cases h1 : y ≤ x + m
    · have : m ≤ B := le_max_left _ _
      omega
    by_cases h2 : x < X1
    · have : y ≤ (range X1).sup P.π := le_sup (f := P.π) (mem_range.2 h2)
      have : (range X1).sup P.π ≤ B := le_max_right _ _
      omega
    have hDy : P.Dom y := P.dom x hx
    set z := y - m with hz
    have hzS : z ∉ S := by
      intro c
      refine P.notMem y hDy ?_
      have : y = z + m := by omega
      rw [this]; exact S.add_mem c hm
    have hDz : P.Dom z := hX z (by omega) hzS
    set w := P.π z with hw
    have hyM : y ∈ adj (adj S z) w :=
      mem_adj2.2 ⟨m, hm, 1, 0, by omega⟩
    have hxM : x ∈ adj (adj S z) w := by
      have := P.whole z y hDz hDy hyM
      rwa [hy, P.invol x hx] at this
    obtain ⟨s, hs, i, j, hij⟩ := mem_adj2.1 hxM
    have hi : i = 0 := by
      by_contra hi
      have : z ≤ i * z := Nat.le_mul_of_pos_left z (by omega)
      omega
    subst hi
    have hj : j ≠ 0 := by
      rintro rfl
      exact P.notMem x hx (by rw [hij]; simpa using hs)
    have hwx : w ≤ x := by
      have : w ≤ j * w := Nat.le_mul_of_pos_left w (by omega)
      omega
    have hDw : P.Dom w := P.dom z hDz
    have hwz : P.π w = z := P.invol z hDz
    have hne : w ≠ x := by
      intro e
      rw [e, ← hy] at hwz
      omega
    have hmw : w + m ≤ x := by
      rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h2j
      · have hs0 : 0 < s := by omega
        have := mm_le hs hs0
        omega
      · have : 2 * w ≤ j * w := Nat.mul_le_mul_right w h2j
        omega
    have := ih w (by omega) hDw
    omega

/-- A large entry plus a bounded element of `S` is paired within one copy of the pair. -/
theorem one_copy (P : Pairing S) (hS : ∃ s ∈ S, 0 < s) (H : ℕ) :
    ∀ᶠ x in atTop, x ∉ S → ∀ h ∈ S, h ≤ H →
      (∃ s ∈ S, P.π (x + h) = x + s) ∨ (∃ s ∈ S, P.π (x + h) = P.π x + s) := by
  obtain ⟨B, hB⟩ := bounded P hS
  obtain ⟨X, hX⟩ := eventually_atTop.1 P.large
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (mem_of_large S)
  filter_upwards [eventually_ge_atTop (X + Y + H + 4 * B + 1)] with x hx hxS h hh hhH
  have hDx : P.Dom x := hX x (by omega) hxS
  set y := P.π x with hy
  have hxy : x ≤ y + B := by
    have := hB y (P.dom x hDx)
    rwa [hy, P.invol x hDx] at this
  have hxh : x + h ∈ adj (adj S x) y := mem_adj2.2 ⟨h, hh, 1, 0, by omega⟩
  have hxhS : x + h ∉ S := fun c =>
    hxS (hY x (by omega) ((Nat.dvd_add_left (gg_dvd hh)).1 (gg_dvd c)))
  have hDxh : P.Dom (x + h) := hX _ (by omega) hxhS
  have hw := P.whole x (x + h) hDx hDxh hxh
  have hwB := hB _ hDxh
  obtain ⟨s, hs, i, j, hij⟩ := mem_adj2.1 hw
  have h0 : ¬ (i = 0 ∧ j = 0) := by
    rintro ⟨rfl, rfl⟩
    exact P.notMem _ (P.dom _ hDxh) (by rw [hij]; simpa using hs)
  have h2 : i + j < 2 := by
    by_contra c
    have hmin : x - B ≤ x := by omega
    have h3 : (x - B) * (i + j) ≤ i * x + j * y := by
      have e1 : i * (x - B) ≤ i * x := Nat.mul_le_mul_left i hmin
      have e2 : j * (x - B) ≤ j * y := Nat.mul_le_mul_left j (by omega)
      nlinarith
    have h4 : (x - B) * 2 ≤ (x - B) * (i + j) := Nat.mul_le_mul_left _ (by omega)
    have h5 : (x - B) * 2 ≤ P.π (x + h) := by
      rw [hij]
      exact le_trans (le_trans h4 h3) (Nat.add_le_add_right (Nat.le_add_left _ _) _)
    have h6 : x + h + B < (x - B) * 2 := by omega
    exact absurd (lt_of_lt_of_le h6 h5) (not_lt.2 hwB)
  rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨s, hs, by omega⟩
  · exact Or.inr ⟨s, hs, by omega⟩

/-- Arbitrarily large entries exist in every residue class. -/
theorem exists_large_cast (hS : ∃ s ∈ S, 0 < s) (r : ZMod (gg S)) (X : ℕ) :
    ∃ x : ℕ, X ≤ x ∧ (x : ZMod (gg S)) = r := by
  have hg := gg_pos hS
  have : NeZero (gg S) := ⟨by omega⟩
  refine ⟨r.val + gg S * X, ?_, ?_⟩
  · have : X ≤ gg S * X := Nat.le_mul_of_pos_left X hg
    omega
  · push_cast
    rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring

/-- The partner residue of a large entry depends only on its residue. -/
theorem partner_residue (P : Pairing S) (hS : ∃ s ∈ S, 0 < s) (r : ZMod (gg S)) (hr : r ≠ 0) :
    ∃ t : ZMod (gg S), ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r → (P.π x : ZMod (gg S)) = t := by
  have hg := gg_pos hS
  obtain ⟨C0, hC0⟩ := eventually_atTop.1 (mem_of_large S)
  set C := (gg S) * (C0 + 1) with hC
  have hCg : (gg S) ≤ C := Nat.le_mul_of_pos_right (gg S) (by omega)
  have hC0C : C0 ≤ C := by
    have : C0 + 1 ≤ C := Nat.le_mul_of_pos_left _ hg
    omega
  have hcC : (C : ZMod (gg S)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_mul_right _ _)
  have hmem : ∀ n, C ≤ n → (gg S) ∣ n → n ∈ S := fun n hn hd => hC0 n (by omega) hd
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((one_copy P hS (2 * C)).and (large_dom P))
  -- propagation of one partner residue
  have prop : ∀ t : ZMod (gg S),
      (∀ x h, X ≤ x → (x : ZMod (gg S)) = r → (P.π x : ZMod (gg S)) = t → (gg S) ∣ h → C ≤ h → h ≤ 2 * C →
        (P.π (x + h) : ZMod (gg S)) = t) →
      ∀ n, C ≤ n → (gg S) ∣ n → ∀ x, X ≤ x → (x : ZMod (gg S)) = r → (P.π x : ZMod (gg S)) = t →
        (P.π (x + n) : ZMod (gg S)) = t := by
    intro t step n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hd x hx hxr hxt
      by_cases h2 : n ≤ 2 * C
      · exact step x n hx hxr hxt hd hn h2
      have h1 := step x C hx hxr hxt (Nat.dvd_mul_right _ _) le_rfl (by omega)
      have h3 : (((x + C : ℕ)) : ZMod (gg S)) = r := by rw [Nat.cast_add, hcC, add_zero, hxr]
      have := ih (n - C) (by omega) (by omega) (Nat.dvd_sub hd (Nat.dvd_mul_right _ _))
        (x + C) (by omega) h3 h1
      rwa [show x + C + (n - C) = x + n by omega] at this
  -- one step: the partner of `x + h` has the residue of `x` or of its partner
  have two : ∀ x h, X ≤ x → (x : ZMod (gg S)) = r → (gg S) ∣ h → C ≤ h → h ≤ 2 * C →
      (P.π (x + h) : ZMod (gg S)) = r ∨ (P.π (x + h) : ZMod (gg S)) = (P.π x : ZMod (gg S)) := by
    intro x h hx hxr hd hCh hh
    have hxS : x ∉ S := notMem_of_cast (by rw [hxr]; exact hr)
    rcases (hX x hx).1 hxS h (hmem h hCh hd) hh with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
    · left; rw [e, Nat.cast_add, cast_of_mem hs, add_zero, hxr]
    · right; rw [e, Nat.cast_add, cast_of_mem hs, add_zero]
  have conclude : ∀ t : ZMod (gg S), ∀ x0, X ≤ x0 → (x0 : ZMod (gg S)) = r →
      (∀ n, C ≤ n → (gg S) ∣ n → (P.π (x0 + n) : ZMod (gg S)) = t) →
      ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r → (P.π x : ZMod (gg S)) = t := by
    intro t x0 hx0 hx0r hall
    filter_upwards [eventually_ge_atTop (x0 + C)] with x hx hxr
    have hd : (gg S) ∣ x - x0 := by
      have : x0 ≡ x [MOD (gg S)] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [hx0r, hxr])
      exact (Nat.modEq_iff_dvd' (by omega)).1 this
    have := hall (x - x0) (by omega) hd
    rwa [show x0 + (x - x0) = x by omega] at this
  by_cases hA : ∀ Y : ℕ, ∃ x : ℕ, Y ≤ x ∧ (x : ZMod (gg S)) = r ∧ (P.π x : ZMod (gg S)) = r
  · obtain ⟨x0, hx0, hx0r, hx0t⟩ := hA X
    refine ⟨r, conclude r x0 hx0 hx0r fun n hn hd => ?_⟩
    refine prop r (fun x h hx hxr hxt hd hCh hh => ?_) n hn hd x0 hx0 hx0r hx0t
    rcases two x h hx hxr hd hCh hh with e | e
    · exact e
    · rw [e, hxt]
  · push Not at hA
    obtain ⟨Y, hY⟩ := hA
    obtain ⟨x0, hx0, hx0r⟩ := exists_large_cast hS r (max X Y)
    refine ⟨P.π x0, conclude _ x0 (by omega) hx0r fun n hn hd => ?_⟩
    have prop' : ∀ n, C ≤ n → (gg S) ∣ n → ∀ x, max X Y ≤ x → (x : ZMod (gg S)) = r →
        (P.π x : ZMod (gg S)) = P.π x0 → (P.π (x + n) : ZMod (gg S)) = P.π x0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn hd x hx hxr hxt
        have step : ∀ h, (gg S) ∣ h → C ≤ h → h ≤ 2 * C → (P.π (x + h) : ZMod (gg S)) = P.π x0 := by
          intro h hd hCh hh
          rcases two x h (by omega) hxr hd hCh hh with e | e
          · refine absurd e (hY (x + h) (by omega) ?_)
            rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 hd, add_zero, hxr]
          · rw [e, hxt]
        by_cases h2 : n ≤ 2 * C
        · exact step n hd hn h2
        have h1 := step C (Nat.dvd_mul_right _ _) le_rfl (by omega)
        have h3 : (((x + C : ℕ)) : ZMod (gg S)) = r := by rw [Nat.cast_add, hcC, add_zero, hxr]
        have := ih (n - C) (by omega) (by omega) (Nat.dvd_sub hd (Nat.dvd_mul_right _ _))
          (x + C) (by omega) h3 h1
        rwa [show x + C + (n - C) = x + n by omega] at this
    exact prop' n hn hd x0 hx0 hx0r rfl

/-- The involution of the nonzero residues induced by the pairing. -/
theorem exists_tau (P : Pairing S) (hS : ∃ s ∈ S, 0 < s) :
    ∃ τ : ZMod (gg S) → ZMod (gg S), (∀ r, r ≠ 0 → τ r ≠ 0 ∧ τ (τ r) = r) ∧
      ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) ≠ 0 → (P.π x : ZMod (gg S)) = τ x := by
  have hg := gg_pos hS
  have : NeZero (gg S) := ⟨by omega⟩
  have : ∀ r : ZMod (gg S), ∃ t, r ≠ 0 →
      ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) = r → (P.π x : ZMod (gg S)) = t := by
    intro r
    by_cases hr : r = 0
    · exact ⟨0, fun h => absurd hr h⟩
    · obtain ⟨t, ht⟩ := partner_residue P hS r hr
      exact ⟨t, fun _ => ht⟩
  choose τ hτ using this
  have ev : ∀ᶠ x : ℕ in atTop, (x : ZMod (gg S)) ≠ 0 → (P.π x : ZMod (gg S)) = τ x := by
    have : ∀ᶠ x : ℕ in atTop, ∀ r : ZMod (gg S), r ≠ 0 → (x : ZMod (gg S)) = r →
        (P.π x : ZMod (gg S)) = τ r := by
      rw [eventually_all]
      intro r
      by_cases hr : r = 0
      · exact Eventually.of_forall fun _ h => absurd hr h
      · filter_upwards [hτ r hr] with x hx _ using hx
    filter_upwards [this] with x hx h using hx _ h rfl
  refine ⟨τ, fun r hr => ?_, ev⟩
  obtain ⟨B, hB⟩ := bounded P hS
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (ev.and ((large_dom P).and (mem_of_large S)))
  obtain ⟨x, hx, hxr⟩ := exists_large_cast hS r (Y + B)
  have hx0 : (x : ZMod (gg S)) ≠ 0 := by rw [hxr]; exact hr
  have h1 := (hY x (by omega)).1 hx0
  have hD := (hY x (by omega)).2.1 hx0
  have hy : Y ≤ P.π x := by
    have := hB _ (P.dom x hD)
    rw [P.invol x hD] at this
    omega
  have hπ0 : (P.π x : ZMod (gg S)) ≠ 0 := by
    intro c
    have := (hY _ hy).2.2 ((ZMod.natCast_eq_zero_iff _ _).1 c)
    exact P.notMem _ (P.dom x hD) this
  have h2 := (hY _ hy).1 hπ0
  rw [P.invol x hD, h1, hxr] at h2
  rw [h1, hxr] at hπ0
  exact ⟨hπ0, h2.symm⟩

/-- A bounded integer sequence which never decreases is eventually constant. -/
theorem eventually_const_of_mono {d : ℕ → ℤ} {B : ℤ} (hB : ∀ᶠ k in atTop, d k ≤ B)
    (hm : ∀ᶠ k in atTop, d k ≤ d (k + 1)) : ∃ c, ∀ᶠ k in atTop, d k = c := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hB.and hm)
  have mono : ∀ i j, K ≤ i → i ≤ j → d i ≤ d j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => exact ih.trans (hK j (by omega)).2
  by_contra hc
  push Not at hc
  have grow : ∀ n : ℕ, ∃ k, K ≤ k ∧ d K + n ≤ d k := by
    intro n
    induction n with
    | zero => exact ⟨K, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk, hkd⟩ := ih
      have := hc (d k)
      obtain ⟨j, hj, hkj⟩ := (this.and_eventually (eventually_ge_atTop k)).exists
      have := mono k j hk hkj
      exact ⟨j, by omega, by push_cast; omega⟩
  obtain ⟨k, hk, hkd⟩ := grow (B - d K + 1).toNat
  have h1 := (hK k hk).1
  have h2 := (hK K le_rfl).1
  rw [Int.toNat_of_nonneg (by omega)] at hkd
  omega

end SylverCoinage16
