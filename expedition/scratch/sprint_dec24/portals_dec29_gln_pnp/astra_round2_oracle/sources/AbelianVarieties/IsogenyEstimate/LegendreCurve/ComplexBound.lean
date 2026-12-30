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

theorem normsq (j : ℕ) : ‖((j : ℂ)) ^ 2‖ = (j : ℝ) ^ 2 := by
  rw [norm_pow, Complex.norm_natCast]

theorem norm_abscissaRatioStep_sub_le (e w r : ℂ) (t R : ℝ) (hR : 2 ≤ R) (ht : 0 ≤ t) (hr : ‖r‖ ≤ R)
    (he : ‖e‖ ≤ t ^ 2) (hw : ‖w‖ ≤ 2 * t) (htR : 15 * (t * R) ≤ 2) :
    ‖abscissaRatioStep e w r - 2 * (1 + r)‖ ≤ 15 * R * t := by
  have hR0 : 0 ≤ R := by linarith
  have htR0 : 0 ≤ t * R := mul_nonneg ht hR0
  have hq : ‖e * r‖ ≤ t ^ 2 * R := by
    rw [norm_mul]; exact mul_le_mul he hr (norm_nonneg _) (by positivity)
  have ht1 : t ≤ 1 / 15 := by nlinarith
  have hq2 : t ^ 2 * R ≤ 2 / 225 := by nlinarith
  have hq' : ‖e * r‖ ≤ 2 / 225 := hq.trans hq2
  have h1q : (9 / 10 : ℝ) ≤ ‖1 - e * r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (e * r)
    rw [norm_one] at this; linarith
  have hne : 1 - e * r ≠ 0 := by
    intro h; rw [h, norm_zero] at h1q; norm_num at h1q
  have eq : abscissaRatioStep e w r - 2 * (1 + r) =
      (2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r) / (1 - e * r) ^ 2 := by
    unfold abscissaRatioStep; field_simp; ring
  have hqq : ‖3 * (e * r) - (e * r) ^ 2‖ ≤ 4 * (t ^ 2 * R) := by
    calc ‖3 * (e * r) - (e * r) ^ 2‖ ≤ ‖3 * (e * r)‖ + ‖(e * r) ^ 2‖ := norm_sub_le _ _
      _ = 3 * ‖e * r‖ + ‖e * r‖ ^ 2 := by rw [norm_mul, norm_pow]; norm_num
      _ ≤ 4 * (t ^ 2 * R) := by nlinarith [norm_nonneg (e * r)]
  have h1r : ‖1 + r‖ ≤ 1 + R := by
    calc ‖1 + r‖ ≤ ‖(1 : ℂ)‖ + ‖r‖ := norm_add_le _ _
      _ ≤ 1 + R := by rw [norm_one]; linarith
  have hN1 : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ ≤ 2 * (1 + R) * (4 * (t ^ 2 * R)) := by
    rw [norm_mul, norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left h1r (by norm_num)) hqq (norm_nonneg _)
      (by positivity)
  have hN2 : ‖4 * w * r‖ ≤ 4 * (2 * t) * R := by
    rw [norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    apply mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hr (norm_nonneg _)
      (by positivity)
  have hsmall : 2 * (1 + R) * (4 * (t ^ 2 * R)) ≤ 8 / 5 * (t * R) := by
    have h1 : t * (1 + R) ≤ 1 / 5 := by nlinarith
    nlinarith
  have hN : ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2) + 4 * w * r‖ ≤ 48 / 5 * (t * R) := by
    calc _ ≤ ‖2 * (1 + r) * (3 * (e * r) - (e * r) ^ 2)‖ + ‖4 * w * r‖ := norm_add_le _ _
      _ ≤ 48 / 5 * (t * R) := by linarith
  rw [eq, norm_div, norm_pow]
  have hd : (81 / 100 : ℝ) ≤ ‖1 - e * r‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem norm_rho_sub_sq_increment_le (l : ℂ) (hl : l ≠ 0) (hl1 : l ≠ 1) (T : (Leg l).toAffine.Point) (hT : T ≠ 0)
    (hxT : xc T ≠ 0) (n : ℕ) (η : ℝ) (hη0 : 0 ≤ η) (hK : 30 * (n : ℝ) ^ 2 * η ≤ 2)
    (he : ‖l * (xc T)⁻¹ ^ 2‖ ≤ η ^ 2) (hw : ‖a2 l * (xc T)⁻¹‖ ≤ 2 * η) (i : ℕ)
    (hi : i + 1 ≤ n) :
    (2 * ‖rho T i - (i : ℂ) ^ 2‖ ≤ (i : ℝ) * ((i : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        (i • T ≠ 0 → xc (i • T) ≠ 0)) ∧
      (2 * ‖rho T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2‖ ≤
          ((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) - 1) * (30 * (n : ℝ) ^ 2 * η) ∧
        ((i + 1) • T ≠ 0 → xc ((i + 1) • T) ≠ 0)) ∧
      ‖(rho T (i + 1) - ((i + 1 : ℕ) : ℂ) ^ 2) - (rho T i - (i : ℂ) ^ 2)‖ ≤
        (i : ℝ) * (30 * (n : ℝ) ^ 2 * η) := by
  induction i with
  | zero =>
    refine ⟨⟨?_, fun h => absurd (zero_nsmul T) h⟩, ⟨?_, fun _ => by simpa using hxT⟩, ?_⟩
    · rw [rho_zero]; simp
    · rw [zero_add, rho_one T hxT]; simp
    · rw [zero_add, rho_one T hxT, rho_zero]; simp
  | succ k ih =>
    obtain ⟨⟨hk, -⟩, ⟨hk1, nk1⟩, hd⟩ := ih (by omega)
    have hn1 : ((k + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have c1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have c2 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [c2] at hn1
    rw [c1] at hk1
    have hK0 : 0 ≤ 30 * (n : ℝ) ^ 2 * η := by positivity
    have hR : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hrn : ‖rho T (k + 1)‖ ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 : ‖rho T (k + 1)‖ ≤
          ‖rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ + ‖((k + 1 : ℕ) : ℂ) ^ 2‖ := by
        calc ‖rho T (k + 1)‖ = ‖(rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) + ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
              rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      rw [normsq, c1] at h1
      nlinarith [norm_nonneg (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)]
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
        have hlt : ‖l * (xc T)⁻¹ ^ 2 * rho T (k + 1)‖ < 1 := by
          rw [norm_mul]
          calc _ ≤ η ^ 2 * (2 * (n : ℝ) ^ 2) := mul_le_mul he hrn (norm_nonneg _) (by positivity)
            _ < 1 := by nlinarith
        rw [h1, norm_one] at hlt
        exact lt_irrefl _ hlt
    obtain ⟨nz, hrec⟩ := rec_S l hl hl1 ((k + 1) • T) T hT hxT nk1 hne
    have e2 : (k + 1 + 1) • T = (k + 1) • T + T := succ_nsmul T (k + 1)
    have e0' : k • T = (k + 1) • T - T := by rw [succ_nsmul, add_sub_cancel_right]
    have hrec' : rho T (k + 1 + 1) + rho T k =
        abscissaRatioStep (l * (xc T)⁻¹ ^ 2) (a2 l * (xc T)⁻¹) (rho T (k + 1)) := by
      unfold rho; rw [e2, e0']; exact hrec
    have hE := norm_abscissaRatioStep_sub_le (l * (xc T)⁻¹ ^ 2) (a2 l * (xc T)⁻¹) (rho T (k + 1)) η (2 * (n : ℝ) ^ 2)
      hR hη0 hrn he hw (by nlinarith)
    have key : (rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) =
        ((rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2) - (rho T k - (k : ℂ) ^ 2)) +
          (abscissaRatioStep (l * (xc T)⁻¹ ^ 2) (a2 l * (xc T)⁻¹) (rho T (k + 1)) - 2 * (1 + rho T (k + 1))) := by
      rw [← hrec']; push_cast; ring
    have hdiff : ‖(rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
        (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ ≤ ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by
      rw [key]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ (k : ℝ) * (30 * (n : ℝ) ^ 2 * η) + 15 * (2 * (n : ℝ) ^ 2) * η := add_le_add hd hE
        _ = ((k : ℝ) + 1) * (30 * (n : ℝ) ^ 2 * η) := by ring
    have htri : ‖rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2‖ ≤
        ‖(rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) - (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ +
          ‖rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2‖ := by
      calc _ = ‖((rho T (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℂ) ^ 2) -
            (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)) + (rho T (k + 1) - ((k + 1 : ℕ) : ℂ) ^ 2)‖ := by
              rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    refine ⟨⟨?_, nk1⟩, ⟨?_, by rw [e2]; exact nz⟩, ?_⟩
    · rw [c1]; exact hk1
    · rw [c2]; nlinarith
    · rw [c1]; exact hdiff

end

end IsogenyEstimate.C.TorsionBoundAndJInvariantImage

namespace IsogenyEstimate.C

open WeierstrassCurve.Affine

theorem legendreTorsionComplexBound_holds : LegendreTorsionComplexBound := by
  intro l hl hl1 T n hn hnT hT
  by_cases hxT : xc T = 0
  · rw [hxT, norm_zero]; positivity
  by_contra hcon
  have hcon' : 15 * (n : ℝ) ^ 2 * max 1 ‖l‖ < ‖xc T‖ := lt_of_not_ge hcon
  have hm1 : (1 : ℝ) ≤ max 1 ‖l‖ := le_max_left _ _
  have hml : ‖l‖ ≤ max 1 ‖l‖ := le_max_right _ _
  have hx0 : 0 < ‖xc T‖ := norm_pos_iff.mpr hxT
  have hu : ‖(xc T)⁻¹‖ = ‖xc T‖⁻¹ := norm_inv _
  have hu0 : 0 ≤ ‖(xc T)⁻¹‖ := norm_nonneg _
  have hη0 : 0 ≤ max 1 ‖l‖ * ‖(xc T)⁻¹‖ := by positivity
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(xc T)⁻¹‖) ≤ 2 := by
    have e : 30 * (n : ℝ) ^ 2 * (max 1 ‖l‖ * ‖(xc T)⁻¹‖) = (30 * (n : ℝ) ^ 2 * max 1 ‖l‖) / ‖xc T‖ := by
      rw [hu]; field_simp
    rw [e, div_le_iff₀ hx0]
    nlinarith
  have he : ‖l * (xc T)⁻¹ ^ 2‖ ≤ (max 1 ‖l‖ * ‖(xc T)⁻¹‖) ^ 2 := by
    rw [norm_mul, norm_pow, mul_pow]
    have h1 : ‖l‖ ≤ max 1 ‖l‖ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hw : ‖a2 l * (xc T)⁻¹‖ ≤ 2 * (max 1 ‖l‖ * ‖(xc T)⁻¹‖) := by
    rw [norm_mul, a2, norm_neg]
    have h1 : ‖1 + l‖ ≤ 2 * max 1 ‖l‖ := by
      calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
        _ ≤ 2 * max 1 ‖l‖ := by rw [norm_one]; linarith
    calc ‖1 + l‖ * ‖(xc T)⁻¹‖ ≤ 2 * max 1 ‖l‖ * ‖(xc T)⁻¹‖ := mul_le_mul_of_nonneg_right h1 hu0
      _ = _ := by ring
  obtain ⟨-, ⟨h, -⟩, -⟩ := TorsionBoundAndJInvariantImage.norm_rho_sub_sq_increment_le l hl hl1 T hT hxT n _ hη0 hK he hw (n - 1) (by omega)
  rw [Nat.sub_add_cancel hn, TorsionBoundAndJInvariantImage.rho_of_eq_zero T n hnT, zero_sub, norm_neg,
    TorsionBoundAndJInvariantImage.normsq] at h
  have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left hK hnn
  nlinarith

end IsogenyEstimate.C
