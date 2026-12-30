import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.AdditionFormulas
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Recursion

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace IsogenyEstimate.C.TorsionBoundAndJInvariantImage

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {Om : Type} [Field Om] [DecidableEq Om]
variable {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]

theorem valuation_natCast_le_one₉ (v : Valuation Om Γ₀) (n : ℕ) : v (n : Om) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ]; exact v.map_add_le ih (le_of_eq v.map_one)

theorem step_val (v : Valuation Om Γ₀) (e w r : Om) (η : Γ₀) (hη : η < 1) (he : v e ≤ η)
    (hw : v w ≤ η) (hr : v r ≤ 1) : v (abscissaRatioStep e w r - 2 * (1 + r)) ≤ η := by
  have her' : v (e * r) ≤ η := by
    rw [v.map_mul]
    calc v e * v r ≤ η * 1 := mul_le_mul' he hr
      _ = η := mul_one η
  have her : v (e * r) < 1 := lt_of_le_of_lt her' hη
  have h1 : v (1 - e * r) = 1 := v.map_one_sub_of_lt her
  have hne : 1 - e * r ≠ 0 := by
    intro h; rw [h, v.map_zero] at h1; exact zero_ne_one h1
  have eq : abscissaRatioStep e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold abscissaRatioStep; field_simp; ring
  rw [eq, map_div₀, map_pow, h1, one_pow, div_one]
  have h1r : v (1 + r) ≤ 1 := v.map_add_le (le_of_eq v.map_one) hr
  have h2 : v (2 : Om) ≤ 1 := by exact_mod_cast valuation_natCast_le_one₉ v 2
  have h3 : v (3 : Om) ≤ 1 := by exact_mod_cast valuation_natCast_le_one₉ v 3
  have h4 : v (4 : Om) ≤ 1 := by exact_mod_cast valuation_natCast_le_one₉ v 4
  have hq : v (3 * (e * r) - (e * r) ^ 2) ≤ η := by
    apply v.map_sub_le
    · rw [v.map_mul]
      calc v 3 * v (e * r) ≤ 1 * η := mul_le_mul' h3 her'
        _ = η := one_mul η
    · rw [map_pow, sq]
      calc v (e * r) * v (e * r) ≤ 1 * η := mul_le_mul' her.le her'
        _ = η := one_mul η
  apply v.map_add_le
  · rw [v.map_mul, v.map_mul]
    calc v 2 * v (1 + r) * v (3 * (e * r) - (e * r) ^ 2) ≤ 1 * 1 * η :=
          mul_le_mul' (mul_le_mul' h2 h1r) hq
      _ = η := by rw [one_mul, one_mul]
  · rw [v.map_mul, v.map_mul]
    calc v 4 * v w * v r ≤ 1 * η * 1 := mul_le_mul' (mul_le_mul' h4 hw) hr
      _ = η := by rw [one_mul, mul_one]

theorem val_main [CharZero Om] (v : Valuation Om Γ₀) (l : Om) (hl : l ≠ 0) (hl1 : l ≠ 1)
    (T : (Leg l).toAffine.Point) (hT : T ≠ 0) (hxT : xc T ≠ 0) (η : Γ₀) (hη : η < 1)
    (he : v (l * (xc T)⁻¹ ^ 2) ≤ η) (hw : v (a2 l * (xc T)⁻¹) ≤ η) (i : ℕ) :
    (v (rho T i - (i : Om) ^ 2) ≤ η ∧ (i • T ≠ 0 → xc (i • T) ≠ 0)) ∧
      (v (rho T (i + 1) - ((i + 1 : ℕ) : Om) ^ 2) ≤ η ∧
        ((i + 1) • T ≠ 0 → xc ((i + 1) • T) ≠ 0)) := by
  have h2 : v (2 : Om) ≤ 1 := by exact_mod_cast valuation_natCast_le_one₉ v 2
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using hxT⟩⟩
    · rw [rho_zero]; simp
    · rw [zero_add, rho_one T hxT]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨hk1, nk1⟩⟩ := ih
    refine ⟨⟨hk1, nk1⟩, ?_⟩
    have hr1 : v (rho T (k + 1)) ≤ 1 := by
      have : rho T (k + 1) = (rho T (k + 1) - ((k + 1 : ℕ) : Om) ^ 2) + ((k + 1 : ℕ) : Om) ^ 2 := by
        ring
      rw [this]
      exact v.map_add_le (hk1.trans hη.le) (by rw [map_pow]; exact pow_le_one' (valuation_natCast_le_one₉ v _) 2)
    have hne : xc ((k + 1) • T) * xc T ≠ l := by
      intro h
      by_cases hx : xc ((k + 1) • T) = 0
      · rw [hx, zero_mul] at h; exact hl h.symm
      · have h1 : l * (xc T)⁻¹ ^ 2 * rho T (k + 1) = 1 := by
          unfold rho
          have e : l * (xc T)⁻¹ ^ 2 * (xc T * (xc ((k + 1) • T))⁻¹) =
              l / (xc ((k + 1) • T) * xc T) := by
            field_simp
            try ring
          rw [e, div_eq_one_iff_eq (mul_ne_zero hx hxT)]
          exact h.symm
        have hlt : v (l * (xc T)⁻¹ ^ 2 * rho T (k + 1)) < 1 := by
          rw [v.map_mul]
          calc _ ≤ η * 1 := mul_le_mul' he hr1
            _ < 1 := by rwa [mul_one]
        rw [h1, v.map_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := rec_S l hl hl1 ((k + 1) • T) T hT hxT nk1 hne
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have e0' : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have hrec' : rho T (k + 1 + 1) + rho T k =
        abscissaRatioStep (l * (xc T)⁻¹ ^ 2) (a2 l * (xc T)⁻¹) (rho T (k + 1)) := by
      unfold rho; rw [e2, e0']; exact hrec
    refine ⟨?_, by rw [e2]; exact nz⟩
    have hE := step_val v _ _ _ η hη he hw hr1
    have key : rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : Om) ^ 2 =
        (abscissaRatioStep (l * (xc T)⁻¹ ^ 2) (a2 l * (xc T)⁻¹) (rho T (k + 1)) - 2 * (1 + rho T (k + 1))) +
          (2 * (rho T (k + 1) - ((k + 1 : ℕ) : Om) ^ 2) - (rho T k - (k : Om) ^ 2)) := by
      rw [← hrec']; push_cast; ring
    rw [key]
    apply v.map_add_le hE
    apply v.map_sub_le _ hk
    rw [v.map_mul]
    calc v 2 * _ ≤ 1 * η := mul_le_mul' h2 hk1
      _ = η := one_mul η

end

end IsogenyEstimate.C.TorsionBoundAndJInvariantImage

namespace IsogenyEstimate.C

open WeierstrassCurve.Affine

theorem torsionAbscissaValuationBound_holds : TorsionAbscissaValuationBound := by
  intro Om _ _ _ Γ₀ _ v l hl hl1 T n hn hnT hT
  by_cases hxT : xc T = 0
  · rw [hxT, v.map_zero, zero_mul]; exact zero_le'
  have hvx : v (xc T) ≠ 0 := (Valuation.ne_zero_iff v).mpr hxT
  have hinv : v (xc T)⁻¹ = (v (xc T))⁻¹ := map_inv₀ v _
  have hm1 : (1 : Γ₀) ≤ max 1 (v l) := le_max_left _ _
  by_cases hη : max 1 (v l) * v (xc T)⁻¹ < 1
  · have hu : v (xc T)⁻¹ ≤ max 1 (v l) * v (xc T)⁻¹ := le_mul_of_one_le_left' hm1
    have hu1 : v (xc T)⁻¹ ≤ 1 := hu.trans hη.le
    have he : v (l * (xc T)⁻¹ ^ 2) ≤ max 1 (v l) * v (xc T)⁻¹ := by
      rw [v.map_mul, map_pow, sq, ← mul_assoc]
      calc v l * v (xc T)⁻¹ * v (xc T)⁻¹ ≤ max 1 (v l) * v (xc T)⁻¹ * 1 :=
            mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl) hu1
        _ = _ := mul_one _
    have hw : v (a2 l * (xc T)⁻¹) ≤ max 1 (v l) * v (xc T)⁻¹ := by
      rw [v.map_mul]
      apply mul_le_mul' _ le_rfl
      rw [a2, v.map_neg]
      exact v.map_add _ _ |>.trans (by rw [v.map_one])
    obtain ⟨⟨h, -⟩, -⟩ := TorsionBoundAndJInvariantImage.val_main v l hl hl1 T hT hxT _ hη he hw n
    rw [TorsionBoundAndJInvariantImage.rho_of_eq_zero T n hnT, zero_sub, v.map_neg, map_pow] at h
    calc v (xc T) * v (n : Om) ^ 2 ≤ v (xc T) * (max 1 (v l) * v (xc T)⁻¹) := mul_le_mul' le_rfl h
      _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
  · push Not at hη
    have hx : v (xc T) ≤ max 1 (v l) := by
      calc v (xc T) = v (xc T) * 1 := (mul_one _).symm
        _ ≤ v (xc T) * (max 1 (v l) * v (xc T)⁻¹) := mul_le_mul' le_rfl hη
        _ = max 1 (v l) := by rw [hinv, mul_comm (max 1 (v l)), ← mul_assoc, mul_inv_cancel₀ hvx, one_mul]
    calc v (xc T) * v (n : Om) ^ 2 ≤ max 1 (v l) * 1 :=
          mul_le_mul' hx (pow_le_one' (TorsionBoundAndJInvariantImage.valuation_natCast_le_one₉ v n) 2)
      _ = max 1 (v l) := mul_one _

end IsogenyEstimate.C
