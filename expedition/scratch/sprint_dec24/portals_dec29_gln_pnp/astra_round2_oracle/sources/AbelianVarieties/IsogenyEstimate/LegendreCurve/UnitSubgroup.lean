import Mathlib
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.AdditionFormulas
import AbelianVarieties.IsogenyEstimate.LegendreCurve.ValuationBound
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.ElementarySymmetricValuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsogenyEstimate.C.FieldTowerAndLegendreCurveLemmas
open Polynomial WeierstrassCurve.Affine


variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

theorem wt_cases (a : WithTop ℤ) : a = ⊤ ∨ ∃ n : ℤ, a = (n : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

theorem withTop_int_eq_zero_of_add_add_eq_zero {a b c : WithTop ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 := by
  rcases wt_cases a with rfl | ⟨a, rfl⟩
  · simp at h
  rcases wt_cases b with rfl | ⟨b, rfl⟩
  · simp at h
  rcases wt_cases c with rfl | ⟨c, rfl⟩
  · simp at h
  have h' : a + b + c = 0 := by exact_mod_cast h
  have ha' : 0 ≤ a := by exact_mod_cast ha
  have hb' : 0 ≤ b := by exact_mod_cast hb
  have hc' : 0 ≤ c := by exact_mod_cast hc
  constructor
  · have : a = 0 := by omega
    simp [this]
  · have : b = 0 := by omega
    simp [this]

theorem w_nat_nonneg (w : AddValuation Om (WithTop ℤ)) (n : ℕ) : 0 ≤ w (n : Om) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact AddValuation.map_le_add w ih (by simp)

theorem xCoord_neg₅ {l : Om} (P : (Leg l).toAffine.Point) : xc (-P) = xc P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem xCoord_zero₂ {l : Om} : xc (0 : (Leg l).toAffine.Point) = 0 := rfl

theorem eq_e0_of_xc_eq_zero {l : Om} (hl : l ≠ 0) (P : (Leg l).toAffine.Point) (hP : P ≠ 0)
    (hx : xc P = 0) : P = e0 l hl := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    simp only [xc] at hx
    subst hx
    have heq := h.1
    rw [equation_iff] at heq
    simp [Leg] at heq
    subst heq
    rfl

theorem neg_e0 {l : Om} (hl : l ≠ 0) : -(e0 l hl) = e0 l hl := by
  unfold e0
  rw [Point.neg_some]
  simp [negY, Leg]

theorem two_e0 {l : Om} (hl : l ≠ 0) : 2 • (e0 l hl) = 0 := by
  calc 2 • (e0 l hl) = e0 l hl + e0 l hl := two_nsmul _
    _ = e0 l hl + -(e0 l hl) := by rw [neg_e0]
    _ = 0 := add_neg_cancel _

theorem xc_e0_eq_zero {l : Om} (hl : l ≠ 0) : xc (e0 l hl) = 0 := rfl

theorem v0 (hC3 : TorsionAbscissaValuationBound) {l : Om} (hl : l ≠ 0) (hl1 : l ≠ 1) (w : AddValuation Om (WithTop ℤ))
    (hwl : 0 < w l) (n : ℕ) (hn : 0 < n) (hwn : w (n : Om) = 0)
    (T : (Leg l).toAffine.Point) (hT : n • T = 0) (hT0 : T ≠ 0) : 0 ≤ w (xc T) := by
  have h := hC3 Om (Multiplicative (WithTop ℤ)ᵒᵈ) (AddValuation.toValuation w) l hl hl1 T n hn hT hT0
  have e1 : ∀ x, AddValuation.toValuation w x = Multiplicative.ofAdd (OrderDual.toDual (w x)) :=
    fun x => rfl
  rw [e1, e1, e1, hwn] at h
  have h1 : Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℤ)) = 1 := rfl
  rw [h1, one_pow, mul_one] at h
  have h2 : Multiplicative.ofAdd (OrderDual.toDual (w l)) ≤ 1 := by
    rw [← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual]
    exact hwl.le
  rw [max_eq_left h2, ← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual] at h
  exact h

theorem wt_add_le {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) ≤ X) (h2 : (b : WithTop ℤ) ≤ Y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ X + Y := by
  rw [WithTop.coe_add]; exact add_le_add h1 h2

theorem wt_succ_le {t : ℤ} {X : WithTop ℤ} (h : (t : WithTop ℤ) < X) : ((t + 1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases wt_cases X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have : t < m := by exact_mod_cast h
    exact_mod_cast (by omega : t + 1 ≤ m)

theorem wt_one_le {X : WithTop ℤ} (h0 : 0 ≤ X) (h1 : X ≠ 0) : ((1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases wt_cases X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have a : 0 ≤ m := by exact_mod_cast h0
    have b : m ≠ 0 := fun h => h1 (by rw [h]; rfl)
    exact_mod_cast (by omega : 1 ≤ m)

theorem wt_pair_eq {t : ℤ} {X Y : WithTop ℤ} (h1 : (t : WithTop ℤ) ≤ X) (h2 : (t : WithTop ℤ) ≤ Y)
    (h : X + Y = ((2 * t : ℤ) : WithTop ℤ)) : X = t := by
  rcases wt_cases X with rfl | ⟨a, rfl⟩
  · exact absurd (h.symm.trans (top_add Y)) WithTop.coe_ne_top
  rcases wt_cases Y with rfl | ⟨b, rfl⟩
  · exact absurd (h.symm.trans (add_top _)) WithTop.coe_ne_top
  have h' : a + b = 2 * t := by exact_mod_cast h
  have h1' : t ≤ a := by exact_mod_cast h1
  have h2' : t ≤ b := by exact_mod_cast h2
  have : a = t := by omega
  rw [this]

structure Setting (l : Om) (w : AddValuation Om (WithTop ℤ)) (n : ℕ) : Prop where
  hl : l ≠ 0
  hl1 : l ≠ 1
  hC3 : TorsionAbscissaValuationBound
  hwl : 0 < w l
  hn : 0 < n
  hwn : w (n : Om) = 0
  hw2 : w (2 : Om) = 0
  he0 : n • e0 l hl = 0

section Main
variable {l : Om} {w : AddValuation Om (WithTop ℤ)} {n : ℕ}

theorem Setting.nonneg (hS : Setting l w n) {P : (Leg l).toAffine.Point} (hP : n • P = 0)
    (hP0 : P ≠ 0) : 0 ≤ w (xc P) :=
  v0 hS.hC3 hS.hl hS.hl1 w hS.hwl n hS.hn hS.hwn P hP hP0

theorem Setting.w4 (hS : Setting l w n) : w (4 : Om) = 0 := by
  have : (4 : Om) = 2 * 2 := by norm_num
  rw [this, AddValuation.map_mul, hS.hw2, add_zero]

theorem Setting.w_a2 (hS : Setting l w n) : w (a2 l) = 0 := by
  have h : w (1 + l) = 0 := by
    rw [AddValuation.map_add_eq_of_lt_left w (by rw [AddValuation.map_one]; exact hS.hwl),
      AddValuation.map_one]
  rw [a2, AddValuation.map_neg, h]

theorem w_sub_l_of_lt {x : Om} (hx : w x < w l) : w (x - l) = w x := by
  rw [sub_eq_add_neg]
  exact AddValuation.map_add_eq_of_lt_left w (by rwa [AddValuation.map_neg])

theorem Setting.ne_zero_of_fin (hS : Setting l w n) {P : (Leg l).toAffine.Point} {t : ℤ}
    (h : w (xc P) = (t : WithTop ℤ)) : P ≠ 0 := by
  rintro rfl
  rw [xCoord_zero₂, AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

theorem unit_add_ne (hS : Setting l w n) {P Q : (Leg l).toAffine.Point} (hP : n • P = 0)
    (hQ : n • Q = 0) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hwP : w (xc P) = 0) (hwQ : w (xc Q) = 0)
    (hPQ : P ≠ Q) (hPnQ : P ≠ -Q) : w (xc (P + Q)) = 0 ∧ w (xc (P - Q)) = 0 := by
  have h := (legendreSumDifferenceFormula_holds Om l hS.hl hS.hl1 P Q hP0 hQ0 hPQ hPnQ).1
  have hs : 0 ≤ w (xc P - xc Q) := AddValuation.map_le_sub w (by rw [hwP]) (by rw [hwQ])
  have hpq : w (xc P * xc Q) = 0 := by rw [AddValuation.map_mul, hwP, hwQ, add_zero]
  have hr : w (xc P * xc Q - l) = 0 := by
    rw [w_sub_l_of_lt (by rw [hpq]; exact hS.hwl), hpq]
  have h2 := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hr,
    smul_zero] at h2
  have hA : P + Q ≠ 0 := fun h0 => hPnQ (eq_neg_of_add_eq_zero_left h0)
  have hB : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  exact withTop_int_eq_zero_of_add_add_eq_zero (hS.nonneg (by rw [nsmul_add, hP, hQ, add_zero]) hA)
    (hS.nonneg (by rw [nsmul_sub, hP, hQ, sub_zero]) hB) (nsmul_nonneg hs 2) h2

theorem valuation_xc_two_nsmul_eq_zero (hS : Setting l w n) {P : (Leg l).toAffine.Point} (hP : n • P = 0) (hP0 : P ≠ 0)
    (h2P : 2 • P ≠ 0) (hwP : w (xc P) = 0) : w (xc (2 • P)) = 0 := by
  obtain ⟨hf, hx⟩ := legendreDuplicationFormula_holds Om l hS.hl hS.hl1 P hP0 h2P
  have hfe : (f l).eval (xc P) = xc P * (xc P - 1) * (xc P - l) := by simp [f]
  have h4 : (4 : Om) * (f l).eval (xc P) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hx2 : xc (2 • P) * (4 * (f l).eval (xc P)) = (xc P ^ 2 - l) ^ 2 := by
    rw [hx, div_mul_cancel₀ _ h4]
  have hpq : w (xc P ^ 2) = 0 := by rw [AddValuation.map_pow, hwP, smul_zero]
  have hr : w (xc P ^ 2 - l) = 0 := by rw [w_sub_l_of_lt (by rw [hpq]; exact hS.hwl), hpq]
  have hxl : w (xc P - l) = 0 := by rw [w_sub_l_of_lt (by rw [hwP]; exact hS.hwl), hwP]
  have hx1 : 0 ≤ w (xc P - 1) :=
    AddValuation.map_le_sub w (by rw [hwP]) (by rw [AddValuation.map_one])
  have hfn : 0 ≤ w (4 * (f l).eval (xc P)) := by
    rw [hfe, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.w4, hwP, hxl]
    simpa using hx1
  have h2 := congrArg w hx2
  rw [AddValuation.map_mul, AddValuation.map_pow, hr, smul_zero] at h2
  have h3 : w (xc (2 • P)) + w (4 * (f l).eval (xc P)) + 0 = 0 := by rw [add_zero]; exact h2
  exact (withTop_int_eq_zero_of_add_add_eq_zero (hS.nonneg (by rw [smul_comm, hP, smul_zero]) h2P) hfn le_rfl h3).1

def Uset (n : ℕ) (w : AddValuation Om (WithTop ℤ)) (P : (Leg l).toAffine.Point) : Prop :=
  n • P = 0 ∧ (P = 0 ∨ w (xc P) = 0)

theorem U_neg {P : (Leg l).toAffine.Point} (hP : Uset n w P) : Uset n w (-P) :=
  ⟨by rw [smul_neg, hP.1, neg_zero],
    hP.2.imp (fun h => by rw [h, neg_zero]) (fun h => by rw [xCoord_neg₅]; exact h)⟩

theorem U_add (hS : Setting l w n) {P Q : (Leg l).toAffine.Point} (hP : Uset n w P)
    (hQ : Uset n w Q) : Uset n w (P + Q) := by
  refine ⟨by rw [nsmul_add, hP.1, hQ.1, add_zero], ?_⟩
  by_cases hs : P + Q = 0
  · exact Or.inl hs
  right
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add]; exact hQ.2.resolve_left (by rintro rfl; exact hs (add_zero _))
  by_cases hQ0 : Q = 0
  · subst hQ0; rw [add_zero]; exact hP.2.resolve_left hP0
  have hwP := hP.2.resolve_left hP0
  have hwQ := hQ.2.resolve_left hQ0
  by_cases hPQ : P = Q
  · subst hPQ
    rw [← two_nsmul]
    exact valuation_xc_two_nsmul_eq_zero hS hP.1 hP0 (by rwa [two_nsmul]) hwP
  · exact (unit_add_ne hS hP.1 hQ.1 hP0 hQ0 hwP hwQ hPQ
      (fun h => hs (by rw [h, neg_add_cancel]))).1

def C0 (hS : Setting l w n) (C : AddSubgroup (Leg l).toAffine.Point) (hC : ∀ T ∈ C, n • T = 0) :
    AddSubgroup (Leg l).toAffine.Point where
  carrier := {T | T ∈ C ∧ (T = 0 ∨ w (xc T) = 0)}
  zero_mem' := ⟨C.zero_mem, Or.inl rfl⟩
  add_mem' := fun {a b} ha hb =>
    ⟨C.add_mem ha.1 hb.1, (U_add hS ⟨hC a ha.1, ha.2⟩ ⟨hC b hb.1, hb.2⟩).2⟩
  neg_mem' := fun {a} ha => ⟨C.neg_mem ha.1, (U_neg ⟨hC a ha.1, ha.2⟩).2⟩

theorem mem_C0 (hS : Setting l w n) (C : AddSubgroup (Leg l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) (T : (Leg l).toAffine.Point) :
    T ∈ C0 hS C hC ↔ T ∈ C ∧ (T = 0 ∨ w (xc T) = 0) := Iff.rfl

theorem shift_unit (hS : Setting l w n) {T : (Leg l).toAffine.Point} (hT : n • T = 0) (hT0 : T ≠ 0)
    (hTw : w l ≤ w (xc T)) : Uset n w (T + e0 l hS.hl) := by
  have htor : n • (T + e0 l hS.hl) = 0 := by rw [nsmul_add, hT, hS.he0, add_zero]
  refine ⟨htor, ?_⟩
  by_cases he : T = e0 l hS.hl
  · left; rw [he, ← two_nsmul, two_e0]
  right
  have hx0 : xc T ≠ 0 := fun h => he (eq_e0_of_xc_eq_zero hS.hl T hT0 h)
  have hne : T + e0 l hS.hl ≠ 0 := by
    intro h; apply he; rw [← neg_e0 hS.hl]; exact eq_neg_of_add_eq_zero_left h
  have h1 := hS.nonneg htor hne
  rw [legendreTwoTorsionTranslate_holds Om l hS.hl hS.hl1 T hT0 he] at h1 ⊢
  rw [AddValuation.map_div] at h1 ⊢
  have hxT : w (xc T) ≠ ⊤ := by rwa [ne_eq, AddValuation.top_iff]
  have hlT : w l ≠ ⊤ := by rw [ne_eq, AddValuation.top_iff]; exact hS.hl
  rcases wt_cases (w l) with h | ⟨a, ha⟩
  · exact absurd h hlT
  rcases wt_cases (w (xc T)) with h | ⟨b, hb⟩
  · exact absurd h hxT
  rw [ha, hb] at h1 hTw ⊢
  have hsub : ((a : WithTop ℤ) - (b : WithTop ℤ)) = ((a - b : ℤ) : WithTop ℤ) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]
  rw [hsub] at h1 ⊢
  have h1' : 0 ≤ a - b := by exact_mod_cast h1
  have h2' : a ≤ b := by exact_mod_cast hTw
  have : a - b = 0 := by omega
  rw [this]; rfl

theorem h_diff (hS : Setting l w n) (C : AddSubgroup (Leg l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {T T' : (Leg l).toAffine.Point} (hT : T ∈ C) (hT' : T' ∈ C)
    (hT0 : T ≠ 0) (hT'0 : T' ≠ 0) (hw : w l ≤ w (xc T)) (hw' : w l ≤ w (xc T')) :
    T - T' ∈ C0 hS C hC := by
  have hu := U_add hS (shift_unit hS (hC T hT) hT0 hw) (U_neg (shift_unit hS (hC T' hT') hT'0 hw'))
  have he : T + e0 l hS.hl + -(T' + e0 l hS.hl) = T - T' := by abel
  rw [he] at hu
  exact ⟨C.sub_mem hT hT', hu.2⟩

theorem mid_pair (hS : Setting l w n) (C : AddSubgroup (Leg l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {S T : (Leg l).toAffine.Point} (hSC : S ∈ C) (hTC : T ∈ C) (t : ℤ)
    (ht0 : 0 < t) (htl : (t : WithTop ℤ) < w l) (hwS : w (xc S) = t) (hwT : w (xc T) = t) :
    S - T ∈ C0 hS C hC ∨ S + T ∈ C0 hS C hC := by
  by_cases h1 : S = T
  · left; rw [h1, sub_self]; exact (C0 hS C hC).zero_mem
  by_cases h2 : S = -T
  · right; rw [h2, neg_add_cancel]; exact (C0 hS C hC).zero_mem
  have hS0 : S ≠ 0 := hS.ne_zero_of_fin hwS
  have hT0 : T ≠ 0 := hS.ne_zero_of_fin hwT
  have h := (legendreSumDifferenceFormula_holds Om l hS.hl hS.hl1 S T hS0 hT0 h1 h2).2
  have hb : w (4 * a2 l * xc S * xc T) = ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.w4, hS.w_a2, hwS, hwT,
      zero_add, zero_add, ← WithTop.coe_add]
    congr 1; ring
  have e1 : (t : WithTop ℤ) ≤ w (xc S + xc T) := AddValuation.map_le_add w hwS.ge hwT.ge
  have e2 : ((t + 1 : ℤ) : WithTop ℤ) ≤ w (xc S * xc T + l) := by
    apply AddValuation.map_le_add w
    · rw [AddValuation.map_mul, hwS, hwT, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · exact wt_succ_le htl
  have ha : ((2 * t + 1 : ℤ) : WithTop ℤ) ≤ w (2 * (xc S + xc T) * (xc S * xc T + l)) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, hS.hw2, zero_add]
    calc ((2 * t + 1 : ℤ) : WithTop ℤ) = ((t + (t + 1) : ℤ) : WithTop ℤ) := by congr 1; ring
      _ ≤ _ := wt_add_le e1 e2
  have hR : w (2 * (xc S + xc T) * (xc S * xc T + l) + 4 * a2 l * xc S * xc T) =
      ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_add_eq_of_lt_right w (by
      rw [hb]; exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * t < 2 * t + 1)) ha), hb]
  rw [← h, AddValuation.map_mul, AddValuation.map_pow] at hR
  have hs : (t : WithTop ℤ) ≤ w (xc S - xc T) := AddValuation.map_le_sub w hwS.ge hwT.ge
  have hA : S + T ≠ 0 := fun h0 => h2 (eq_neg_of_add_eq_zero_left h0)
  have hB : S - T ≠ 0 := sub_ne_zero.mpr h1
  by_contra hcon
  rw [not_or] at hcon
  have hp : ((1 : ℤ) : WithTop ℤ) ≤ w (xc (S + T)) :=
    wt_one_le (hS.nonneg (by rw [nsmul_add, hC S hSC, hC T hTC, add_zero]) hA)
      (fun h0 => hcon.2 ⟨C.add_mem hSC hTC, Or.inr h0⟩)
  have hm : ((1 : ℤ) : WithTop ℤ) ≤ w (xc (S - T)) :=
    wt_one_le (hS.nonneg (by rw [nsmul_sub, hC S hSC, hC T hTC, sub_zero]) hB)
      (fun h0 => hcon.1 ⟨C.sub_mem hSC hTC, Or.inr h0⟩)
  have hsum : ((1 : ℤ) : WithTop ℤ) ≤ w (xc (S + T) + xc (S - T)) := AddValuation.map_le_add w hp hm
  have h2s : ((t + t : ℤ) : WithTop ℤ) ≤ 2 • w (xc S - xc T) := by
    rw [two_nsmul]; exact wt_add_le hs hs
  have := wt_add_le hsum h2s
  rw [hR] at this
  have : 1 + (t + t) ≤ 2 * t := by exact_mod_cast this
  omega

theorem coset_pair (hS : Setting l w n) {T1 S : (Leg l).toAffine.Point} (hS0 : S ≠ 0)
    (hwS : w (xc S) = 0) (t1 : ℤ) (ht0 : 0 < t1) (htl : (t1 : WithTop ℤ) < w l)
    (hwT : w (xc T1) = t1) :
    w (xc (T1 + S)) + w (xc (T1 - S)) = ((2 * t1 : ℤ) : WithTop ℤ) := by
  have hT0 : T1 ≠ 0 := hS.ne_zero_of_fin hwT
  have hne : t1 ≠ 0 := by omega
  have h1 : T1 ≠ S := by
    rintro rfl; rw [hwS] at hwT; exact hne (by exact_mod_cast hwT.symm)
  have h2 : T1 ≠ -S := by
    rintro rfl; rw [xCoord_neg₅, hwS] at hwT; exact hne (by exact_mod_cast hwT.symm)
  have h := (legendreSumDifferenceFormula_holds Om l hS.hl hS.hl1 T1 S hT0 hS0 h1 h2).1
  have hd : w (xc T1 - xc S) = 0 := by
    rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_right w (by
      rw [AddValuation.map_neg, hwS, hwT]; exact_mod_cast ht0), AddValuation.map_neg, hwS]
  have hp : w (xc T1 * xc S) = t1 := by rw [AddValuation.map_mul, hwT, hwS, add_zero]
  have hr : w (xc T1 * xc S - l) = t1 := by rw [w_sub_l_of_lt (by rw [hp]; exact htl), hp]
  have h2' := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hd, hr,
    smul_zero, add_zero] at h2'
  rw [h2', two_nsmul, ← WithTop.coe_add]; congr 1; ring

theorem coset_const (hS : Setting l w n) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) {T : (Leg l).toAffine.Point} (hTC : T ∈ C) (t : ℤ) (ht0 : 0 < t)
    (htl : (t : WithTop ℤ) < w l) (hwT : w (xc T) = t) {S' : (Leg l).toAffine.Point}
    (hS' : S' ∈ C0 hS C hC) : w (xc (T + S')) = t := by
  have hfin : (C0 hS C hC : Set (Leg l).toAffine.Point).Finite :=
    (Set.toFinite (C : Set (Leg l).toAffine.Point)).subset (fun x hx => hx.1)
  obtain ⟨S1, hS1, hmin⟩ := Set.exists_min_image _ (fun S => w (xc (T + S))) hfin
    ⟨0, (C0 hS C hC).zero_mem⟩
  have hT1C : T + S1 ∈ C := C.add_mem hTC hS1.1
  have hle : w (xc (T + S1)) ≤ t := by
    have := hmin 0 (C0 hS C hC).zero_mem; rwa [add_zero, hwT] at this
  have hT1n : T + S1 ∉ C0 hS C hC := by
    intro h
    have h' : T ∈ C0 hS C hC := by
      have := (C0 hS C hC).sub_mem h hS1; rwa [add_sub_cancel_right] at this
    rcases h'.2 with h0 | h0
    · exact hS.ne_zero_of_fin hwT h0
    · rw [hwT] at h0; exact (by omega : t ≠ 0) (by exact_mod_cast h0)
  have hT10 : T + S1 ≠ 0 := fun h => hT1n (h ▸ (C0 hS C hC).zero_mem)
  have hnn : 0 ≤ w (xc (T + S1)) := hS.nonneg (hC _ hT1C) hT10
  have hne : w (xc (T + S1)) ≠ 0 := fun h => hT1n ⟨hT1C, Or.inr h⟩
  rcases wt_cases (w (xc (T + S1))) with h | ⟨t1, ht1⟩
  · rw [h] at hle; exact absurd hle (by simp)
  rw [ht1] at hle hnn hne
  have ht1le : t1 ≤ t := by exact_mod_cast hle
  have ht1pos : 0 < t1 := by
    have a : 0 ≤ t1 := by exact_mod_cast hnn
    have b : t1 ≠ 0 := fun h => hne (by rw [h]; rfl)
    omega
  have ht1l : (t1 : WithTop ℤ) < w l := lt_of_le_of_lt hle htl
  have key : ∀ S ∈ C0 hS C hC, w (xc (T + S1 + S)) = t1 := by
    intro S hSm
    by_cases hS0 : S = 0
    · rw [hS0, add_zero, ht1]
    have hp := coset_pair hS hS0 (hSm.2.resolve_left hS0) t1 ht1pos ht1l ht1
    have a1 : w (xc (T + S1)) ≤ w (xc (T + S1 + S)) := by
      have := hmin (S1 + S) ((C0 hS C hC).add_mem hS1 hSm); rwa [← add_assoc] at this
    have a2 : w (xc (T + S1)) ≤ w (xc (T + S1 - S)) := by
      have := hmin (S1 - S) ((C0 hS C hC).sub_mem hS1 hSm); rwa [← add_sub_assoc] at this
    rw [ht1] at a1 a2
    exact wt_pair_eq a1 a2 hp
  have hTt : w (xc T) = t1 := by
    have := key (-S1) ((C0 hS C hC).neg_mem hS1); rwa [add_neg_cancel_right] at this
  have := key (S' - S1) ((C0 hS C hC).sub_mem hS' hS1)
  rw [show T + S1 + (S' - S1) = T + S' by abel] at this
  rw [this]; rw [hwT] at hTt; exact hTt.symm

end Main

section Count
variable {l : Om} {w : AddValuation Om (WithTop ℤ)}

def val (w : AddValuation Om (WithTop ℤ)) (T : (Leg l).toAffine.Point) : ℤ := WithTop.untopD 0 (w (xc T))

theorem wt_untop {X : WithTop ℤ} (h : X ≠ ⊤) : ((WithTop.untopD 0 X : ℤ) : WithTop ℤ) = X := by
  rcases wt_cases X with rfl | ⟨m, rfl⟩
  · exact absurd rfl h
  · rw [WithTop.untopD_coe]

theorem wt_le_pred_iff (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X ≤ ((t - 1 : ℤ) : WithTop ℤ) := by
  rcases wt_cases X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

theorem wt_eq_iff (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ ¬ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X = (t : WithTop ℤ) := by
  rcases wt_cases X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_eq_coe]; omega

theorem level_diff (Cs : Finset (Leg l).toAffine.Point) (t : ℤ) :
    ∑ T ∈ Cs.filter (fun T => w (xc T) ≤ (t : WithTop ℤ)), val w T =
      ∑ T ∈ Cs.filter (fun T => w (xc T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), val w T +
        ((Cs.filter (fun T => w (xc T) = (t : WithTop ℤ))).card : ℤ) * t := by
  rw [← Finset.sum_filter_add_sum_filter_not (Cs.filter (fun T => w (xc T) ≤ (t : WithTop ℤ)))
    (fun T => w (xc T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), Finset.filter_filter, Finset.filter_filter]
  rw [Finset.filter_congr (fun T _ => wt_le_pred_iff (w (xc T)) t),
    Finset.filter_congr (fun T _ => wt_eq_iff (w (xc T)) t)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => t), Finset.sum_const, nsmul_eq_mul]
  intro T hT
  rw [val, (Finset.mem_filter.1 hT).2, WithTop.untopD_coe]

theorem esymm_in (K0 : Subfield Om) (s : Multiset Om)
    (h : ∀ i, ((s.map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (m : ℕ)
    (hm : m ≤ Multiset.card s) : s.esymm m ∈ K0 := by
  have h1 := Multiset.prod_X_sub_C_coeff s (k := Multiset.card s - m) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hm] at h1
  have h2 : s.esymm m = (-1) ^ m *
      ((s.map fun x => X - Polynomial.C x).prod).coeff (Multiset.card s - m) := by
    rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [h2]
  exact K0.mul_mem (K0.pow_mem (K0.neg_mem K0.one_mem) _) (h _)

theorem Dn_eq (C : AddSubgroup (Leg l).toAffine.Point) (Cs : Finset (Leg l).toAffine.Point)
    (hCs : (Cs : Set (Leg l).toAffine.Point) = Cstar l C) :
    KernelXPolynomial l C = ((Cs.val.map xc).map fun x => X - Polynomial.C x).prod := by
  rw [KernelXPolynomial, ← hCs, finprod_mem_coe_finset, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

theorem sum_dvd (K0 : Subfield Om) (e : ℕ)
    (hK : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (Cs : Finset (Leg l).toAffine.Point)
    (hcoef : ∀ i, (((Cs.val.map xc).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (u : ℤ) :
    (e : ℤ) ∣ ∑ T ∈ Cs.filter (fun T => w (xc T) ≤ (u : WithTop ℤ)), val w T := by
  have key : ∀ m, m ≤ Multiset.card (Cs.val.map xc) → ∀ z : ℤ,
      w ((Cs.val.map xc).esymm m) = (z : WithTop ℤ) → (e : ℤ) ∣ z := by
    intro m hm z hz
    have hin := esymm_in K0 _ hcoef m hm
    have hne : (Cs.val.map xc).esymm m ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at hz; exact WithTop.top_ne_coe hz
    obtain ⟨k, hk⟩ := hK _ hin hne
    rw [hk] at hz
    exact ⟨k, (WithTop.coe_eq_coe.1 hz).symm⟩
  have hG := IsogenyEstimate.G.elementary_symmetric_valuation Om w (Cs.val.map xc) (u : WithTop ℤ)
  refine key _ (Multiset.card_le_card (Multiset.filter_le _ _)) _ (hG.trans ?_)
  rw [Multiset.filter_map, Multiset.map_map,
    Multiset.filter_congr (p := (fun x => w x ≤ (u : WithTop ℤ)) ∘ xc)
      (q := fun T => w (xc T) ≤ (u : WithTop ℤ)) (fun _ _ => Iff.rfl)]
  rw [WithTop.coe_sum, Finset.sum_eq_multiset_sum, Finset.filter_val]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro T hT
  have h2 := (Multiset.mem_filter.1 hT).2
  simp only [Function.comp, val]
  exact (wt_untop (ne_top_of_le_ne_top WithTop.coe_ne_top h2)).symm

end Count

section Levels
variable {l : Om} {w : AddValuation Om (WithTop ℤ)} {n : ℕ}

theorem level_card (hS : Setting l w n) (C : AddSubgroup (Leg l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) (Cs : Finset (Leg l).toAffine.Point)
    (hCs : ∀ T, T ∈ Cs ↔ T ∈ C ∧ T ≠ 0) (C0F : Finset (Leg l).toAffine.Point)
    (hC0F : ∀ T, T ∈ C0F ↔ T ∈ C0 hS C hC) {T0 : (Leg l).toAffine.Point} (hT0 : T0 ∈ C) (t : ℤ)
    (ht0 : 0 < t) (htl : (t : WithTop ℤ) < w l) (hwT0 : w (xc T0) = t) :
    (Cs.filter (fun T => w (xc T) = (t : WithTop ℤ))).card = C0F.card ∨
      (Cs.filter (fun T => w (xc T) = (t : WithTop ℤ))).card = 2 * C0F.card := by
  classical
  have hcA : (C0F.image (fun S => T0 + S)).card = C0F.card :=
    Finset.card_image_of_injective _ (add_right_injective T0)
  have hcB : (C0F.image (fun S => -T0 + S)).card = C0F.card :=
    Finset.card_image_of_injective _ (add_right_injective (-T0))
  have hwn : w (xc (-T0)) = t := by rw [xCoord_neg₅]; exact hwT0
  have hL : Cs.filter (fun T => w (xc T) = (t : WithTop ℤ)) =
      C0F.image (fun S => T0 + S) ∪ C0F.image (fun S => -T0 + S) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, hCs, hC0F]
    constructor
    · rintro ⟨⟨hTC, _⟩, hwT⟩
      rcases mid_pair hS C hC hTC hT0 t ht0 htl hwT hwT0 with h | h
      · left; exact ⟨T - T0, h, by abel⟩
      · right; exact ⟨T + T0, h, by abel⟩
    · rintro (⟨S, hS', rfl⟩ | ⟨S, hS', rfl⟩)
      · have hw := coset_const hS C hC hT0 t ht0 htl hwT0 hS'
        exact ⟨⟨C.add_mem hT0 hS'.1, hS.ne_zero_of_fin hw⟩, hw⟩
      · have hw := coset_const hS C hC (C.neg_mem hT0) t ht0 htl hwn hS'
        exact ⟨⟨C.add_mem (C.neg_mem hT0) hS'.1, hS.ne_zero_of_fin hw⟩, hw⟩
  rw [hL]
  by_cases hm : -T0 - T0 ∈ C0 hS C hC
  · left
    have hsub : C0F.image (fun S => -T0 + S) ⊆ C0F.image (fun S => T0 + S) := by
      intro T hT
      simp only [Finset.mem_image, hC0F] at hT ⊢
      obtain ⟨S, hS', rfl⟩ := hT
      exact ⟨-T0 - T0 + S, (C0 hS C hC).add_mem hm hS', by abel⟩
    rw [Finset.union_eq_left.2 hsub, hcA]
  · right
    have hd : Disjoint (C0F.image (fun S => T0 + S)) (C0F.image (fun S => -T0 + S)) := by
      rw [Finset.disjoint_left]
      intro T hTA hTB
      simp only [Finset.mem_image, hC0F] at hTA hTB
      obtain ⟨S, hS', rfl⟩ := hTA
      obtain ⟨S', hS'', h⟩ := hTB
      apply hm
      have he : -T0 - T0 = S - S' := by
        rw [show -T0 - T0 = (-T0 + S') - S' - T0 by abel, h]; abel
      rw [he]; exact (C0 hS C hC).sub_mem hS' hS''
    rw [Finset.card_union_of_disjoint hd, hcA, hcB]; ring

theorem levels_card (L : Finset ℤ) (a W e : ℤ) (ha : 0 < a) (he : 0 < e) (hW : 0 < W)
    (heW : e ∣ W) (hL : ∀ t ∈ L, 0 < t ∧ t < W ∧ e ∣ 2 * a * t) :
    (L.card : ℤ) * e + e ≤ 2 * a * W := by
  obtain ⟨K, hK⟩ : e ∣ 2 * a * W := Dvd.dvd.mul_left heW _
  have hKpos : 0 < K := by
    by_contra h; rw [not_lt] at h
    have : e * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le h
    have : 0 < 2 * a * W := by positivity
    linarith
  have hinj : Set.InjOn (fun t => 2 * a * t / e) (L : Set ℤ) := by
    intro t ht t' ht' h
    obtain ⟨k, hk⟩ := (hL t ht).2.2
    obtain ⟨k', hk'⟩ := (hL t' ht').2.2
    simp only at h
    rw [hk, hk', Int.mul_ediv_cancel_left _ he.ne', Int.mul_ediv_cancel_left _ he.ne'] at h
    have h2 : 2 * a * t = 2 * a * t' := by rw [hk, hk', h]
    have h2a : 2 * a ≠ 0 := by positivity
    exact mul_left_cancel₀ h2a h2
  have hmaps : ∀ t ∈ L, 2 * a * t / e ∈ Finset.Ioo 0 K := by
    intro t ht
    obtain ⟨h0, hWt, k, hk⟩ := hL t ht
    rw [hk, Int.mul_ediv_cancel_left _ he.ne', Finset.mem_Ioo]
    have h1 : 0 < 2 * a * t := by positivity
    have h2 : 2 * a * t < 2 * a * W := by
      have : 0 < 2 * a := by positivity
      exact mul_lt_mul_of_pos_left hWt this
    constructor
    · by_contra hk0; rw [not_lt] at hk0
      have : e * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le hk0
      linarith
    · by_contra hk0; rw [not_lt] at hk0
      have : e * K ≤ e * k := mul_le_mul_of_nonneg_left hk0 he.le
      linarith
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Ioo, sub_zero] at hc
  have hc' : (L.card : ℤ) ≤ K - 1 := by
    have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ K - 1)
    omega
  have : (L.card : ℤ) * e ≤ (K - 1) * e := mul_le_mul_of_nonneg_right hc' he.le
  nlinarith

end Levels

theorem final_arith (N Z M H a L e W : ℤ) (hc : N ≤ Z + M + H + 1) (hZ : Z + 1 ≤ a) (hH : H ≤ a)
    (hM : M ≤ 2 * a * L) (hlev : L * e + e ≤ 2 * a * W) (he : 0 ≤ e) (ha : 0 ≤ a) :
    N * e ≤ 4 * W * a ^ 2 := by
  have h1 : N ≤ 2 * a + 2 * a * L := by linarith
  have a1 := mul_le_mul_of_nonneg_right h1 he
  have a2 := mul_le_mul_of_nonneg_left hlev (by linarith : (0 : ℤ) ≤ 2 * a)
  nlinarith

section Final

theorem C5_of (hC3 : TorsionAbscissaValuationBound) : C5 := by
  intro Om _ _ _ w l hl hl1 C _ K0 e wl h2N hwl hwl0 hlK hcoef hK
  classical
  have hNT : ∀ T ∈ C, ord l C • T = 0 := by
    intro T hT
    have h := card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩)
    have h2 : ((Nat.card C • (⟨T, hT⟩ : C) : C) : (Leg l).toAffine.Point) =
        ((0 : C) : (Leg l).toAffine.Point) := by rw [h]
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h2
    exact h2
  have hC : ∀ T ∈ C, (2 * ord l C) • T = 0 := by
    intro T hT; rw [mul_smul, hNT T hT, smul_zero]
  have hNpos : 0 < ord l C := Nat.card_pos
  have h2nn : 0 ≤ w (2 : Om) := by
    have := w_nat_nonneg w 2; simpa using this
  have hsplit := h2N
  rw [AddValuation.map_mul] at hsplit
  have hw2 : w (2 : Om) = 0 :=
    (withTop_int_eq_zero_of_add_add_eq_zero h2nn (w_nat_nonneg w _) le_rfl (by rw [add_zero]; exact hsplit)).1
  have hwlpos : 0 < w l := by rw [hwl]; exact_mod_cast hwl0
  have hS : Setting l w (2 * ord l C) :=
    { hl := hl, hl1 := hl1, hC3 := hC3, hwl := hwlpos, hn := by omega,
      hwn := by push_cast; exact h2N, hw2 := hw2,
      he0 := by rw [mul_comm, mul_smul, two_e0, smul_zero] }
  obtain ⟨k, hk⟩ := hK l hlK hl
  rw [hwl] at hk
  have hwlk : (wl : ℤ) = e * k := WithTop.coe_eq_coe.1 hk
  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at hwlk; simp at hwlk; omega
    · exact h
  have hedvd : (e : ℤ) ∣ (wl : ℤ) := ⟨k, hwlk⟩
  have hfin : (C : Set (Leg l).toAffine.Point).Finite := Set.toFinite _
  have hfin0 : (C0 hS C hC : Set (Leg l).toAffine.Point).Finite := hfin.subset (fun x hx => hx.1)
  set Cs := hfin.toFinset.erase 0 with hCsdef
  have hCs : ∀ T, T ∈ Cs ↔ T ∈ C ∧ T ≠ 0 := by
    intro T; rw [hCsdef, Finset.mem_erase, Set.Finite.mem_toFinset]; exact and_comm
  have hCsset : (Cs : Set (Leg l).toAffine.Point) = Cstar l C := by
    ext T; rw [Finset.mem_coe, hCs]; rfl
  set C0F := hfin0.toFinset with hC0Fdef
  have hC0F : ∀ T, T ∈ C0F ↔ T ∈ C0 hS C hC := fun T => Set.Finite.mem_toFinset _
  have hN : ord l C = Cs.card + 1 := by
    rw [hCsdef, Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).2 C.zero_mem), ord,
      ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  have hα : Nat.card (C0 hS C hC) = C0F.card := by
    rw [hC0Fdef, ← Set.ncard_eq_toFinset_card _ hfin0, ← Nat.card_coe_set_eq]
    rfl
  have hαpos : 0 < C0F.card := Finset.card_pos.2 ⟨0, (hC0F 0).2 (C0 hS C hC).zero_mem⟩
  have hcoef' : ∀ i, (((Cs.val.map xc).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0 := by
    intro i; rw [← Dn_eq C Cs hCsset]; exact hcoef i

  have hnn : ∀ T ∈ Cs, 0 ≤ w (xc T) := fun T hT =>
    hS.nonneg (hC T ((hCs T).1 hT).1) ((hCs T).1 hT).2
  set Z := Cs.filter (fun T => w (xc T) = 0) with hZdef
  set Mid := Cs.filter (fun T => 0 < w (xc T) ∧ w (xc T) < w l) with hMiddef
  set Hs := Cs.filter (fun T => w l ≤ w (xc T)) with hHsdef
  have hcover : Cs.card ≤ Z.card + Mid.card + Hs.card := by
    have hsub : Cs ⊆ Z ∪ Mid ∪ Hs := by
      intro T hT
      simp only [hZdef, hMiddef, hHsdef, Finset.mem_union, Finset.mem_filter]
      rcases (hnn T hT).lt_or_eq with h | h
      · rcases lt_or_ge (w (xc T)) (w l) with h' | h'
        · exact Or.inl (Or.inr ⟨hT, h, h'⟩)
        · exact Or.inr ⟨hT, h'⟩
      · exact Or.inl (Or.inl ⟨hT, h.symm⟩)
    calc Cs.card ≤ (Z ∪ Mid ∪ Hs).card := Finset.card_le_card hsub
      _ ≤ (Z ∪ Mid).card + Hs.card := Finset.card_union_le _ _
      _ ≤ Z.card + Mid.card + Hs.card := by have := Finset.card_union_le Z Mid; omega
  have hZ : Z.card + 1 ≤ C0F.card := by
    have hsub : Z ⊆ C0F.erase 0 := by
      intro T hT
      rw [hZdef, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_erase, hC0F]
      exact ⟨hT.1.2, hT.1.1, Or.inr hT.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((hC0F 0).2 (C0 hS C hC).zero_mem)] at this
    omega
  have hH : Hs.card ≤ C0F.card := by
    rcases Hs.eq_empty_or_nonempty with h | ⟨T1, hT1⟩
    · rw [h, Finset.card_empty]; exact Nat.zero_le _
    rw [hHsdef, Finset.mem_filter, hCs] at hT1
    have hsub : Hs ⊆ C0F.image (fun S => T1 + S) := by
      intro T hT
      rw [hHsdef, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_image]
      exact ⟨T - T1, (hC0F _).2 (h_diff hS C hC hT.1.1 hT1.1.1 hT.1.2 hT1.1.2 hT.2 hT1.2),
        by abel⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hlevel : ∀ T0 ∈ Mid, 0 < val w T0 ∧ ((val w T0 : ℤ) : WithTop ℤ) < w l ∧
      w (xc T0) = ((val w T0 : ℤ) : WithTop ℤ) ∧ T0 ∈ C := by
    intro T0 hT0
    rw [hMiddef, Finset.mem_filter, hCs] at hT0
    obtain ⟨⟨hTC, _⟩, h0, hl'⟩ := hT0
    have hne : w (xc T0) ≠ ⊤ := ne_top_of_lt hl'
    have heq : w (xc T0) = ((val w T0 : ℤ) : WithTop ℤ) := (wt_untop hne).symm
    refine ⟨?_, by rw [← heq]; exact hl', heq, hTC⟩
    rw [heq] at h0; exact_mod_cast h0
  have hcardL : ∀ T0 ∈ Mid,
      (Cs.filter (fun T => w (xc T) = ((val w T0 : ℤ) : WithTop ℤ))).card = C0F.card ∨
        (Cs.filter (fun T => w (xc T) = ((val w T0 : ℤ) : WithTop ℤ))).card = 2 * C0F.card := by
    intro T0 hT0
    obtain ⟨h0, hl', heq, hTC⟩ := hlevel T0 hT0
    exact level_card hS C hC Cs hCs C0F hC0F hTC _ h0 hl' heq
  have hMid : Mid.card ≤ (2 * C0F.card) * (Mid.image (val w)).card := by
    apply Finset.card_le_mul_card_image
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨T0, hT0, rfl⟩ := ht
    have hsub : Mid.filter (fun T => val w T = val w T0) ⊆
        Cs.filter (fun T => w (xc T) = ((val w T0 : ℤ) : WithTop ℤ)) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨-, -, heq, -⟩ := hlevel T hT.1
      have hTM := hT.1
      rw [hMiddef, Finset.mem_filter] at hTM
      rw [Finset.mem_filter]
      exact ⟨hTM.1, by rw [heq, hT.2]⟩
    have := Finset.card_le_card hsub
    rcases hcardL T0 hT0 with h | h <;> omega
  have hdvd : ∀ t ∈ Mid.image (val w),
      0 < t ∧ t < (wl : ℤ) ∧ (e : ℤ) ∣ 2 * (C0F.card : ℤ) * t := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨T0, hT0, rfl⟩ := ht
    obtain ⟨h0, hl', heq, hTC⟩ := hlevel T0 hT0
    refine ⟨h0, ?_, ?_⟩
    · rw [hwl] at hl'; exact_mod_cast hl'
    · have hd := level_diff (w := w) Cs (val w T0)
      have d1 := sum_dvd K0 e hK Cs hcoef' (val w T0)
      have d2 := sum_dvd K0 e hK Cs hcoef' (val w T0 - 1)
      have d3 : (e : ℤ) ∣
          ((Cs.filter (fun T => w (xc T) = ((val w T0 : ℤ) : WithTop ℤ))).card : ℤ) * val w T0 := by
        have := dvd_sub d1 d2
        rwa [hd, add_sub_cancel_left] at this
      rcases hcardL T0 hT0 with h | h
      · rw [h] at d3
        have : 2 * (C0F.card : ℤ) * val w T0 = 2 * ((C0F.card : ℤ) * val w T0) := by ring
        rw [this]; exact Dvd.dvd.mul_left d3 2
      · rw [h] at d3; push_cast at d3; exact d3
  have hlev := levels_card (Mid.image (val w)) (C0F.card : ℤ) (wl : ℤ) (e : ℤ)
    (by exact_mod_cast hαpos) (by exact_mod_cast hepos) (by exact_mod_cast hwl0) hedvd hdvd
  refine ⟨C0 hS C hC, fun T => Iff.rfl, ?_, ?_⟩
  · intro h
    rcases h.2 with h0 | h0
    · exact absurd h0 (by simp [e0])
    · rw [xc_e0_eq_zero, AddValuation.map_zero] at h0; exact absurd h0 (by simp)
  · rw [hα]
    have hM' : (Mid.card : ℤ) ≤ 2 * (C0F.card : ℤ) * (Mid.image (val w)).card := by
      exact_mod_cast hMid
    have hc' : ((ord l C : ℕ) : ℤ) ≤ Z.card + Mid.card + Hs.card + 1 := by
      rw [hN]; exact_mod_cast Nat.add_le_add_right hcover 1
    have hZ' : (Z.card : ℤ) + 1 ≤ C0F.card := by exact_mod_cast hZ
    have hH' : (Hs.card : ℤ) ≤ C0F.card := by exact_mod_cast hH
    have hfin' := final_arith _ _ _ _ _ _ _ _ hc' hZ' hH' hM' hlev (Nat.cast_nonneg e)
      (Nat.cast_nonneg C0F.card)
    exact_mod_cast hfin'

end Final

end IsogenyEstimate.C.FieldTowerAndLegendreCurveLemmas

namespace IsogenyEstimate.C

theorem C5_holds : IsogenyEstimate.C.C5 := FieldTowerAndLegendreCurveLemmas.C5_of torsionAbscissaValuationBound_holds

end IsogenyEstimate.C
