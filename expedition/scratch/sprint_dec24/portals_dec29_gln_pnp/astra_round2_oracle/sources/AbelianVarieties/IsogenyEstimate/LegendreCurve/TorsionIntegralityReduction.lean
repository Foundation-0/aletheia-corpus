import Mathlib
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.C.TorsionIntegralityAndRelations
open Polynomial WeierstrassCurve.Affine

section Val

variable {Om : Type} [Field Om] (O : ValuationSubring Om)

theorem natCast_le (n : ℕ) : O.valuation (n : Om) ≤ 1 := by
  simpa using O.valuation_le_one (n : O)

theorem le_of_sq_le {a : O.ValueGroup} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
  by_contra h'
  have : 1 < a ^ 2 := one_lt_pow' (not_le.mp h') two_ne_zero
  exact absurd h (not_le.mpr this)

theorem lt_of_sq_lt {a : O.ValueGroup} (h : a ^ 2 < 1) : a < 1 := by
  by_contra h'
  have : 1 ≤ a ^ 2 := one_le_pow_of_one_le' (not_lt.mp h') 2
  exact absurd h (not_lt.mpr this)

theorem eq_of_sq_eq {a : O.ValueGroup} (h : a ^ 2 = 1) (h1 : a ≤ 1) : a = 1 := by
  rcases h1.lt_or_eq with h1 | h1
  · have : a ^ 2 < 1 := pow_lt_one' h1 two_ne_zero
    exact absurd h this.ne
  · exact h1

theorem mul_lt {a b : Om} (ha : O.valuation a < 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le ha hb

theorem lt_mul {a b : Om} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [mul_comm]; exact mul_lt O hb ha

theorem mul_le {a b : Om} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem pow_le {a : Om} (ha : O.valuation a ≤ 1) (k : ℕ) : O.valuation (a ^ k) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' ha k

theorem sub_lt {a b : Om} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)

theorem sub_le {a b : Om} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a - b) ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le ha hb)

theorem add_le {a b : Om} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a + b) ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le ha hb)

theorem right_eq_one {a b : O.ValueGroup} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  rcases hb.lt_or_eq with hb | hb
  · have := mul_lt_one_of_lt_of_le hb ha
    rw [mul_comm] at this
    exact absurd h this.ne
  · exact hb

theorem two_n_units {n : ℕ} (h : O.valuation (2 * (n : Om)) = 1) :
    O.valuation (2 : Om) = 1 ∧ O.valuation (n : Om) = 1 := by
  have h2 : O.valuation (2 : Om) ≤ 1 := by simpa using natCast_le O 2
  rw [map_mul] at h
  refine ⟨right_eq_one O (natCast_le O n) h2 ?_, right_eq_one O h2 (natCast_le O n) h⟩
  rw [mul_comm]; exact h

end Val

section Poly

variable {Om : Type} [Field Om]

theorem f_eval (l x : Om) : (f l).eval x = x ^ 3 + a2 l * x ^ 2 + l * x := by
  simp only [f, a2, eval_mul, eval_sub, eval_X, eval_C, eval_one]; ring

variable (O : ValuationSubring Om)

theorem a2_le {l : Om} (hl : O.valuation l = 1) : O.valuation (a2 l) ≤ 1 := by
  simp only [a2]; rw [Valuation.map_neg]; exact add_le O (by simp) hl.le

theorem f_le {l x : Om} (hl : O.valuation l = 1) (hx : O.valuation x ≤ 1) :
    O.valuation ((f l).eval x) ≤ 1 := by
  rw [f_eval]
  exact add_le O (add_le O (pow_le O hx 3) (mul_le O (a2_le O hl) (pow_le O hx 2)))
    (mul_le O hl.le hx)

theorem f_unit {l x : Om} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hx : O.valuation x ≤ 1) (h : O.valuation ((x ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval x)) :
    O.valuation ((f l).eval x) = 1 := by
  have hf := f_le O hl hx
  by_contra hne
  have hlt := lt_of_le_of_ne hf hne
  have hq : O.valuation (x ^ 2 - l) < 1 := by
    apply lt_of_sq_lt O
    rw [← map_pow]; exact lt_of_le_of_lt h hlt
  have h1 : O.valuation (1 : Om) ≤ 1 := by simp
  have hfe : (f l).eval x = x * (x - 1) * (x - l) := by
    simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one]
  rw [hfe, map_mul, map_mul] at hne
  by_cases hx0 : O.valuation x = 1
  · by_cases hx1 : O.valuation (x - 1) = 1
    · have hxl : O.valuation (x - l) < 1 :=
        lt_of_le_of_ne (sub_le O hx hl.le) (fun e => hne (by rw [hx0, hx1, e, one_mul, one_mul]))
      have e : l * (1 - l) = (x - l) * (x + l) - (x ^ 2 - l) := by ring
      have : O.valuation (l * (1 - l)) < 1 := by
        rw [e]; exact sub_lt O (mul_lt O hxl (add_le O hx hl.le)) hq
      rw [map_mul, hl, h1l, one_mul] at this
      exact lt_irrefl _ this
    · have hx1' : O.valuation (x - 1) < 1 := lt_of_le_of_ne (sub_le O hx h1) hx1
      have e : 1 - l = (x ^ 2 - l) - (x - 1) * (x + 1) := by ring
      have : O.valuation (1 - l) < 1 := by
        rw [e]; exact sub_lt O hq (mul_lt O hx1' (add_le O hx h1))
      rw [h1l] at this
      exact lt_irrefl _ this
  · have hx0' : O.valuation x < 1 := lt_of_le_of_ne hx hx0
    have e : l = x * x - (x ^ 2 - l) := by ring
    have : O.valuation l < 1 := by
      rw [e]; exact sub_lt O (mul_lt O hx0' hx) hq
    rw [hl] at this
    exact lt_irrefl _ this

theorem fp_unit {l x : Om} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hf : (f l).eval x = 0) : O.valuation (3 * x ^ 2 + 2 * a2 l * x + l) = 1 := by
  simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_eq_zero, sub_eq_zero] at hf
  rcases hf with (h | h) | h <;> rw [h]
  · simpa using hl
  · have e : 3 * (1 : Om) ^ 2 + 2 * a2 l * 1 + l = 1 - l := by simp only [a2]; ring
    rw [e]; exact h1l
  · have e : 3 * l ^ 2 + 2 * a2 l * l + l = -(l * (1 - l)) := by simp only [a2]; ring
    rw [e, Valuation.map_neg, map_mul, hl, h1l, one_mul]

end Poly

section Curve

variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

omit [CharZero Om] [DecidableEq Om] in
theorem yc_sq_eq_eval_xc (l : Om) (T : (Leg l).toAffine.Point) (hT : T ≠ 0) :
    V.yc T ^ 2 = (f l).eval (xc T) := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have he := h.1
    rw [equation_iff] at he
    simp only [V.yc, xc, f_eval]
    simp only [Leg] at he
    linear_combination he

theorem yc_eq_zero_of_two_nsmul_eq_zero {l : Om} (T : (Leg l).toAffine.Point) (h2 : 2 • T = 0) : V.yc T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    have hneg : Point.some x y h = -Point.some x y h := by
      rw [two_smul] at h2; exact eq_neg_of_add_eq_zero_left h2
    rw [Point.neg_some] at hneg
    obtain ⟨-, hy⟩ := Point.some.inj hneg
    simp only [V.yc]
    have hy' : y = -y := by simpa [negY, Leg] using hy
    have h2y : (2 : Om) * y = 0 := by linear_combination hy'
    exact (mul_eq_zero.mp h2y).resolve_left two_ne_zero

omit [CharZero Om] [DecidableEq Om] in
theorem eq_or_eq_neg_of_xc_eq₂ {l : Om} (S T : (Leg l).toAffine.Point) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : xc S = xc T) : S = T ∨ S = -T := by
  cases S with
  | zero => exact absurd rfl hS
  | some x y hs =>
    cases T with
    | zero => exact absurd rfl hT
    | some x' y' ht =>
      simp only [xc] at h
      rcases Y_eq_of_X_eq hs.1 ht.1 h with hy | hy
      · left; subst h; subst hy; rfl
      · right; rw [Point.neg_some]; subst h; simp only [Point.some.injEq, true_and]; exact hy

end Curve

theorem torsionCoordinatesIntegral_of_valuationBound (h3 : TorsionAbscissaValuationBound) : TorsionCoordinatesIntegral := by
  intro Om _ _ _ O l n hn h2n hl h1l T hnT hT
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  have hl1 : l ≠ 1 := by rintro rfl; simp at h1l
  have hvn := (two_n_units O h2n).2
  have hx := h3 Om O.ValueGroup O.valuation l hl0 hl1 T n hn hnT hT
  rw [hvn, one_pow, mul_one, hl, max_self] at hx
  refine ⟨hx, le_of_sq_le O ?_⟩
  rw [← map_pow, yc_sq_eq_eval_xc l T hT]
  exact f_le O hl hx

theorem c4y_of (h3 : TorsionAbscissaValuationBound) (hd : LegendreDuplicationFormula) : C4y := by
  intro Om _ _ _ O l n hn h2n hl h1l T hnT hT h2T
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  have hl1 : l ≠ 1 := by rintro rfl; simp at h1l
  have hv2 := (two_n_units O h2n).1
  have hint := torsionCoordinatesIntegral_of_valuationBound h3 Om O l n hn h2n hl h1l
  have hxT := (hint T hnT hT).1
  have h2 := (hint (2 • T) (by rw [smul_comm, hnT, smul_zero]) h2T).1
  obtain ⟨hf0, hx2⟩ := hd Om l hl0 hl1 T hT h2T
  have h4f : (4 : Om) * (f l).eval (xc T) ≠ 0 := mul_ne_zero (by norm_num) hf0
  have h4 : O.valuation (4 : Om) = 1 := by
    have e : (4 : Om) = 2 * 2 := by norm_num
    rw [e, map_mul, hv2, one_mul]
  have key : O.valuation ((xc T ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval (xc T)) := by
    have e : (xc T ^ 2 - l) ^ 2 = xc (2 • T) * (4 * (f l).eval (xc T)) := by
      rw [hx2]; exact (div_mul_cancel₀ _ h4f).symm
    rw [e, map_mul, map_mul, h4, one_mul]
    exact mul_le_of_le_one_left' h2
  have hfu := f_unit O hl h1l hxT key
  rw [← yc_sq_eq_eval_xc l T hT, map_pow] at hfu
  exact eq_of_sq_eq O hfu (hint T hnT hT).2

theorem c4diff_of (h3 : TorsionAbscissaValuationBound) (hd : LegendreDuplicationFormula) (hs : LegendreSumDifferenceFormula) : C4diff := by
  intro Om _ _ _ O l n hn h2n hl h1l S T hnS hnT hS hT hST hSnT
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  have hl1 : l ≠ 1 := by rintro rfl; simp at h1l
  have hv2 := (two_n_units O h2n).1
  have hint := torsionCoordinatesIntegral_of_valuationBound h3 Om O l n hn h2n hl h1l
  have hxS := (hint S hnS hS).1
  have hxT := (hint T hnT hT).1
  have hp : S + T ≠ 0 := fun h => hSnT (eq_neg_of_add_eq_zero_left h)
  have hm : S - T ≠ 0 := fun h => hST (sub_eq_zero.mp h)
  have hxp := (hint (S + T) (by rw [smul_add, hnS, hnT, add_zero]) hp).1
  have hxm := (hint (S - T) (by rw [smul_sub, hnS, hnT, sub_zero]) hm).1
  obtain ⟨-, hsum⟩ := hs Om l hl0 hl1 S T hS hT hST hSnT
  have iden : (xc (S + T) + xc (S - T)) * (xc S - xc T) ^ 2 =
      4 * (f l).eval (xc T) + (xc S - xc T) *
        (2 * (3 * xc T ^ 2 + 2 * a2 l * xc T + l) + 2 * xc T * (xc S - xc T)) := by
    rw [hsum, f_eval]; ring
  have hsle : O.valuation (xc S - xc T) ≤ 1 := sub_le O hxS hxT
  have hpm : O.valuation (xc (S + T) + xc (S - T)) ≤ 1 := add_le O hxp hxm
  have h1 : O.valuation (1 : Om) ≤ 1 := by simp
  have hfpl : O.valuation (3 * xc T ^ 2 + 2 * a2 l * xc T + l) ≤ 1 :=
    add_le O (add_le O (mul_le O (by simpa using natCast_le O 3) (pow_le O hxT 2))
      (mul_le O (mul_le O hv2.le (a2_le O hl)) hxT)) hl.le
  have hgle : O.valuation (2 * (3 * xc T ^ 2 + 2 * a2 l * xc T + l) + 2 * xc T * (xc S - xc T)) ≤ 1 :=
    add_le O (mul_le O hv2.le hfpl) (mul_le O (mul_le O hv2.le hxT) hsle)
  by_contra hne
  have hslt : O.valuation (xc S - xc T) < 1 := lt_of_le_of_ne hsle hne
  by_cases h2T : 2 • T = 0
  · have hf0 : (f l).eval (xc T) = 0 := by
      rw [← yc_sq_eq_eval_xc l T hT, yc_eq_zero_of_two_nsmul_eq_zero T h2T]; ring
    have hs0 : xc S - xc T ≠ 0 := fun h => by
      rcases eq_or_eq_neg_of_xc_eq₂ S T hS hT (sub_eq_zero.mp h) with h | h
      exacts [hST h, hSnT h]
    have e2 : (xc (S + T) + xc (S - T)) * (xc S - xc T) =
        2 * (3 * xc T ^ 2 + 2 * a2 l * xc T + l) + 2 * xc T * (xc S - xc T) := by
      have := iden
      rw [hf0, mul_zero, zero_add] at this
      apply mul_left_cancel₀ hs0
      linear_combination this
    have e3 : 2 * (3 * xc T ^ 2 + 2 * a2 l * xc T + l) =
        (xc (S + T) + xc (S - T)) * (xc S - xc T) - 2 * xc T * (xc S - xc T) := by
      rw [e2]; ring
    have hlt : O.valuation (2 * (3 * xc T ^ 2 + 2 * a2 l * xc T + l)) < 1 := by
      rw [e3]
      exact sub_lt O (lt_mul O hpm hslt) (lt_mul O (mul_le O hv2.le hxT) hslt)
    rw [map_mul, hv2, one_mul, fp_unit O hl h1l hf0] at hlt
    exact lt_irrefl _ hlt
  · have hfu : O.valuation ((f l).eval (xc T)) = 1 := by
      rw [← yc_sq_eq_eval_xc l T hT, map_pow, c4y_of h3 hd Om O l n hn h2n hl h1l T hnT hT h2T, one_pow]
    have h4 : O.valuation (4 : Om) = 1 := by
      have e : (4 : Om) = 2 * 2 := by norm_num
      rw [e, map_mul, hv2, one_mul]
    have e4 : 4 * (f l).eval (xc T) = (xc (S + T) + xc (S - T)) * (xc S - xc T) ^ 2 -
        (xc S - xc T) *
          (2 * (3 * xc T ^ 2 + 2 * a2 l * xc T + l) + 2 * xc T * (xc S - xc T)) := by
      rw [iden]; ring
    have hlt : O.valuation (4 * (f l).eval (xc T)) < 1 := by
      rw [e4]
      refine sub_lt O (lt_mul O hpm ?_) (mul_lt O hslt hgle)
      rw [map_pow]; exact pow_lt_one' hslt two_ne_zero
    rw [map_mul, h4, hfu, one_mul] at hlt
    exact lt_irrefl _ hlt

end IsogenyEstimate.C.TorsionIntegralityAndRelations
