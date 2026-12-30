import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.C.LegendreAdditionFormulas

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {Om : Type} [Field Om] [DecidableEq Om]

theorem eqn (l : Om) {x y : Om} (h : (Leg l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + a2 l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [Leg] at e
  linear_combination e

theorem negY_leg (l x y : Om) : (Leg l).toAffine.negY x y = -y := by
  simp [negY, Leg]

theorem eval_legendreCubic_expanded (l x : Om) : (f l).eval x = x ^ 3 + a2 l * x ^ 2 + l * x := by
  simp [f, a2]
  ring

theorem xc_neg_legendre (l : Om) (T : (Leg l).toAffine.Point) : xc (-T) = xc T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem xc_zero_legendre (l : Om) : xc (0 : (Leg l).toAffine.Point) = 0 := rfl

theorem pair (l xS yS xT yT : Om) (hS : (Leg l).toAffine.Nonsingular xS yS)
    (hT : (Leg l).toAffine.Nonsingular xT yT) (hx : xS ≠ xT) :
    xc (Point.some xS yS hS + Point.some xT yT hT) * (xS - xT) ^ 2 =
      (yS - yT) ^ 2 - (a2 l + xS + xT) * (xS - xT) ^ 2 := by
  rw [Point.add_some (fun h => hx h.1)]
  have hs : xS - xT ≠ 0 := sub_ne_zero.mpr hx
  simp only [xc, addX, slope_of_X_ne hx]
  simp only [Leg]
  field_simp
  ring

theorem quad (c u v : Om) : Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
    Polynomial.C c * X ^ 2 - Polynomial.C (c * (u + v)) * X + Polynomial.C (c * u * v) := by
  simp only [map_add, map_mul]
  ring

end

end IsogenyEstimate.C.LegendreAdditionFormulas

namespace IsogenyEstimate.C.LegendreAdditionFormulas

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {Om : Type} [Field Om] [DecidableEq Om]

theorem pair_sub (l xS yS xT yT : Om) (hS : (Leg l).toAffine.Nonsingular xS yS)
    (hT : (Leg l).toAffine.Nonsingular xT yT) (hx : xS ≠ xT) :
    xc (Point.some xS yS hS - Point.some xT yT hT) * (xS - xT) ^ 2 =
      (yS + yT) ^ 2 - (a2 l + xS + xT) * (xS - xT) ^ 2 := by
  rw [sub_eq_add_neg, Point.neg_some, pair l xS yS xT _ hS _ hx, negY_leg]
  ring

theorem xne (l : Om) (S T : (Leg l).toAffine.Point) (hS0 : S ≠ 0) (hT0 : T ≠ 0) (h1 : S ≠ T)
    (h2 : S ≠ -T) : xc S ≠ xc T := by
  rcases S with _ | ⟨xS, yS, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨xT, yT, hT⟩
  · exact absurd rfl hT0
  intro hx
  rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
  · exact h1 h
  · exact h2 h

theorem sumProd (l : Om) (S T : (Leg l).toAffine.Point) (hS0 : S ≠ 0) (hT0 : T ≠ 0)
    (hx : xc S ≠ xc T) :
    xc (S + T) * xc (S - T) * (xc S - xc T) ^ 2 = (xc S * xc T - l) ^ 2 ∧
      (xc (S + T) + xc (S - T)) * (xc S - xc T) ^ 2 =
        2 * (xc S + xc T) * (xc S * xc T + l) + 4 * a2 l * xc S * xc T := by
  rcases S with _ | ⟨xS, yS, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨xT, yT, hT⟩
  · exact absurd rfl hT0
  have hx' : xS ≠ xT := hx
  have hP := pair l xS yS xT yT hS hT hx'
  have hM := pair_sub l xS yS xT yT hS hT hx'
  have eS := eqn l hS
  have eT := eqn l hT
  have hs2 : (xS - xT) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx')
  show _ * _ * (xS - xT) ^ 2 = (xS * xT - l) ^ 2 ∧ (_ + _) * (xS - xT) ^ 2 =
    2 * (xS + xT) * (xS * xT + l) + 4 * a2 l * xS * xT
  constructor
  · apply mul_right_cancel₀ hs2
    linear_combination (xc (Point.some xS yS hS - Point.some xT yT hT) * (xS - xT) ^ 2) * hP +
      ((yS - yT) ^ 2 - (a2 l + xS + xT) * (xS - xT) ^ 2) * hM +
      ((yS ^ 2 - yT ^ 2 + (xS ^ 3 + a2 l * xS ^ 2 + l * xS) - (xT ^ 3 + a2 l * xT ^ 2 + l * xT)) -
        2 * (a2 l + xS + xT) * (xS - xT) ^ 2) * eS +
      (-(yS ^ 2 - yT ^ 2 + (xS ^ 3 + a2 l * xS ^ 2 + l * xS) - (xT ^ 3 + a2 l * xT ^ 2 + l * xT)) -
        2 * (a2 l + xS + xT) * (xS - xT) ^ 2) * eT
  · linear_combination hP + hM + 2 * eS + 2 * eT

theorem legendre_xc_double (l : Om) (T : (Leg l).toAffine.Point) (hT0 : T ≠ 0) (h2 : T + T ≠ 0) :
    (f l).eval (xc T) ≠ 0 ∧ 4 * (f l).eval (xc T) ≠ 0 ∧
      xc (T + T) = (xc T ^ 2 - l) ^ 2 / (4 * (f l).eval (xc T)) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hT0
  have hy : y ≠ (Leg l).toAffine.negY x y := fun hy => h2 (Point.add_of_Y_eq rfl hy)
  have hneg := negY_leg l x y
  have hD : y - -y ≠ 0 := by rw [← hneg]; exact sub_ne_zero.mpr hy
  have e := eqn l h
  have h4 : 4 * (f l).eval x = (y - -y) ^ 2 := by rw [eval_legendreCubic_expanded]; linear_combination (-4) * e
  have h4f : 4 * (f l).eval x ≠ 0 := by rw [h4]; exact pow_ne_zero 2 hD
  refine ⟨fun h0 => h4f (by change (f l).eval x = 0 at h0; rw [h0, mul_zero]), h4f, ?_⟩
  rw [Point.add_some (fun h' => hy h'.2)]
  show addX _ x x _ = (x ^ 2 - l) ^ 2 / (4 * (f l).eval x)
  set L := (Leg l).toAffine.slope x x y y with hLdef
  have hL : L * (y - -y) = 3 * x ^ 2 + 2 * a2 l * x + l := by
    rw [hLdef, slope_of_Y_ne rfl hy, hneg, div_mul_cancel₀ _ hD]
    simp [Leg]
  rw [eq_div_iff h4f, eval_legendreCubic_expanded]
  simp only [addX, Leg]
  linear_combination (L * (y - -y) + (3 * x ^ 2 + 2 * a2 l * x + l)) * hL - 4 * L ^ 2 * e

theorem e0x (l : Om) (hl : l ≠ 0) (T : (Leg l).toAffine.Point) (hT0 : T ≠ 0)
    (hTe : T ≠ e0 l hl) : xc (T + e0 l hl) = l / xc T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl hT0
  have e := eqn l h
  have hx : x ≠ 0 := by
    intro hx0
    apply hTe
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [e, hx0]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [e0, Point.some.injEq]
    exact ⟨hx0, hy0⟩
  show xc (Point.some x y h + Point.some 0 0 _) = l / x
  rw [Point.add_some (fun h' => hx h'.1)]
  show addX _ x 0 _ = l / x
  set L := (Leg l).toAffine.slope x 0 y 0 with hLdef
  have hx' : x - 0 ≠ 0 := by rw [sub_zero]; exact hx
  have hL : L * (x - 0) = y - 0 := by rw [hLdef, slope_of_X_ne hx, div_mul_cancel₀ _ hx']
  rw [eq_div_iff hx]
  simp only [addX, Leg]
  apply mul_left_cancel₀ hx
  linear_combination (L * (x - 0) + (y - 0)) * hL + e

theorem b_diag (l x : Om) :
    2 * (x + x) * (x * x + l) + 4 * a2 l * x * x = 4 * (f l).eval x := by
  rw [eval_legendreCubic_expanded]; ring

theorem polyEq (c b s2 u v : Om) (h1 : c * (u + v) = b) (h2 : c * u * v = s2) :
    Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
      Polynomial.C c * X ^ 2 - Polynomial.C b * X + Polynomial.C s2 := by
  rw [quad, h1, h2]

theorem inv_xc_add_self_formula [CharZero Om] (l : Om) (T : (Leg l).toAffine.Point) (hT0 : T ≠ 0)
    (hc : xc T * xc T ≠ l) :
    (T + T ≠ 0 → xc (T + T) ≠ 0) ∧
      (xc T * xc T - l) ^ 2 * (xc (T + T))⁻¹ = 4 * (f l).eval (xc T) := by
  have hc2 : (xc T ^ 2 - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by rw [sq]; exact hc))
  by_cases h2 : T + T = 0
  · refine ⟨fun h => absurd h2 h, ?_⟩
    rw [h2, xc_zero_legendre, inv_zero, mul_zero]
    rcases T with _ | ⟨x, y, h⟩
    · exact absurd rfl hT0
    have hy : y = (Leg l).toAffine.negY x y := by
      by_contra hy
      rw [Point.add_some (fun h' => hy h'.2)] at h2
      exact Point.some_ne_zero _ h2
    rw [negY_leg] at hy
    have hy0 : y = 0 := by
      have : (2 : Om) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have e := eqn l h
    show 0 = 4 * (f l).eval x
    rw [eval_legendreCubic_expanded]
    rw [hy0] at e
    linear_combination 4 * e
  · obtain ⟨hf, h4f, hx2⟩ := legendre_xc_double l T hT0 h2
    have hne : xc (T + T) ≠ 0 := by rw [hx2]; exact div_ne_zero hc2 h4f
    refine ⟨fun _ => hne, ?_⟩
    rw [hx2, inv_div, show (xc T * xc T - l) ^ 2 = (xc T ^ 2 - l) ^ 2 by ring,
      mul_div_cancel₀ _ hc2]

end

end IsogenyEstimate.C.LegendreAdditionFormulas

namespace IsogenyEstimate.C

open Polynomial WeierstrassCurve.Affine

theorem legendreSumDifferenceFormula_holds : LegendreSumDifferenceFormula := by
  intro Om _ _ _ l _ _ S T hS0 hT0 h1 h2
  exact LegendreAdditionFormulas.sumProd l S T hS0 hT0 (LegendreAdditionFormulas.xne l S T hS0 hT0 h1 h2)

theorem legendreAbscissaIdentity_holds : LegendreAbscissaIdentity := by
  intro Om _ l xS xT
  simp [f, a2]
  ring

theorem legendreDuplicationFormula_holds : LegendreDuplicationFormula := by
  intro Om _ _ _ l _ _ T hT0 h2
  rw [two_nsmul] at h2 ⊢
  obtain ⟨hf, _, hx⟩ := LegendreAdditionFormulas.legendre_xc_double l T hT0 h2
  exact ⟨hf, hx⟩

theorem legendreTwoTorsionTranslate_holds : LegendreTwoTorsionTranslate := by
  intro Om _ _ _ l hl _ T hT0 hTe
  exact LegendreAdditionFormulas.e0x l hl T hT0 hTe

theorem legendreHomogeneousAdditionFormula_holds : LegendreHomogeneousAdditionFormula := by
  intro Om _ _ _ l _ _ S T hS0 hT0 hc
  by_cases hx : xc S = xc T
  · rcases S with _ | ⟨xS, yS, hS⟩
    · exact absurd rfl hS0
    rcases T with _ | ⟨xT, yT, hT⟩
    · exact absurd rfl hT0
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
    · rw [h] at hc ⊢
      obtain ⟨hne, hmul⟩ := LegendreAdditionFormulas.inv_xc_add_self_formula l _ hT0 hc
      rw [sub_self, LegendreAdditionFormulas.xc_zero_legendre, inv_zero]
      refine ⟨hne, fun h' => absurd rfl h', LegendreAdditionFormulas.polyEq _ _ _ _ _ ?_ ?_⟩
      · rw [add_zero, hmul, LegendreAdditionFormulas.b_diag]
      · rw [mul_zero, sub_self]; ring
    · rw [h] at hc ⊢
      rw [LegendreAdditionFormulas.xc_neg_legendre] at hc
      obtain ⟨hne, hmul⟩ := LegendreAdditionFormulas.inv_xc_add_self_formula l _ hT0 hc
      rw [neg_add_cancel, show -Point.some xT yT hT - Point.some xT yT hT =
        -(Point.some xT yT hT + Point.some xT yT hT) by abel]
      simp only [LegendreAdditionFormulas.xc_neg_legendre, LegendreAdditionFormulas.xc_zero_legendre, inv_zero]
      refine ⟨fun h' => absurd rfl h', fun h' => hne (fun h2 => h' (by rw [h2, neg_zero])),
        LegendreAdditionFormulas.polyEq _ _ _ _ _ ?_ ?_⟩
      · rw [zero_add, hmul, LegendreAdditionFormulas.b_diag]
      · rw [mul_zero, sub_self]; ring
  · obtain ⟨hp, hs⟩ := LegendreAdditionFormulas.sumProd l S T hS0 hT0 hx
    have hc0 : (xc S * xc T - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
    have hs0 : (xc S - xc T) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    have hP : xc (S + T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    have hM : xc (S - T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    refine ⟨fun _ => hP, fun _ => hM, LegendreAdditionFormulas.polyEq _ _ _ _ _ ?_ ?_⟩
    · rw [← hp, ← hs]; field_simp; ring
    · rw [← hp]; field_simp

end IsogenyEstimate.C
