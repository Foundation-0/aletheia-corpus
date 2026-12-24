/- Reading edition
Combines a numeric iterated tower inequality with polynomial vanishing estimates to bound
‖f^σ‖ times a monomial weight on a polydisc by the second iterate of F at R.
-/

import P.SpecialPoints.P.PolynomialDivisionNormBound
import P.SpecialPoints.Z.ZetaCoefficientPolynomialCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AnalyticUnitComparison
open MvPolynomial AlgebraicHeight

theorem product_bound_le_triple_iterate {t L R a : ℕ} (b : 1000 ≤ t) (r : R ≤ t) (n : a ≤ t) (l : L ≤ t) : t * ((1000 ^ R) ^ a * ((R + 1) * (L * t ^ R))) ≤ scale2^[3] t := by
  have p := scale_le_level_bound t
  have p' := scale_le_level_bound (scale2 t)
  have e1 : (1000 ^ R) ^ a ≤ scale2 (scale2 t) := twice_pow_le ((twice_pow_le (by omega) (by omega)).trans le_self_add) (by omega)
  have e2 : t ^ R ≤ scale2 t := twice_pow_le (by omega) (by omega)
  refine le_trans ?_ (twice_pow_le (a := scale2 (scale2 t) + 2) (b := 5) le_rfl (by omega))
  rw [pow_succ', pow_succ', pow_succ', sq]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))))
theorem norm_zpow_mul_prod_le_iterate {s a R : ℕ} {ζ : V s} {F} (o : AdmissibleGrowthFunction ζ F) (b : ScaleAtLeast65536 R) (n : a ≤ R) {f : V a → ℂ} (h : IsRelated2 ζ R (isChartPlace 1000 a) f) {σ : ℤ} (u : σ * σ = 1)
    (d : DifferentiableOn ℂ (fun y => f y ^ σ) (isChartPlace 1000 a)) : ∀ y ∈ isChartPlace 900 a, ‖f y ^ σ‖ * ∏ j, ‖y j‖ ^ R ≤ (F^[2] R : ℕ) := fun y m => by
  obtain ⟨Q, z, q, e⟩ := h
  have r : R ≤ F R := o.le_apply2 R
  have r' : 1000 ≤ F R := le_trans (by decide) (le_trans b r)
  have c0 : s ≤ F R := o.parameter_count_le_iterate_succ 0 R
  have l := z.has_bounded_polynomial_lift (r.trans (scale_le_level_bound _)) (by rw [Fintype.card_option, Fintype.card_fin]; nlinarith [square_le_bound (F R)])
  obtain ⟨k, i, j⟩ := (optionEquivLeft ℂ _ Q).support.exists_max_image (fun i => σ * i)
    (Polynomial.support_nonempty.2 ((map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 q))
  have c : (optionEquivLeft ℂ _ Q).support.card ≤ R + 1 := (Polynomial.card_supp_le_succ_natDegree _).trans
    (Nat.succ_le_succ ((natDegree_optionEquivLeft ℂ Q).trans_le ((degreeOf_le_totalDegree _ _).trans z.indexWeight)))
  have p : F R ≤ scale2^[2] (scale2 (F R)) := (scale_le_level_bound (F R)).trans (iterated_scale_mono (Nat.zero_le 2) (scale2 (F R)))
  refine (isBetweenAt_of_affine a _ _ ((R + 1 : ℕ) * ((scale2^[2] (scale2 (F R)) : ℕ) * (F R : ℝ) ^ R)) (Polynomial.mem_support_iff.1 i) (l.option_equiv_left_coeff k).indexWeight
    (fun w => by rw [optionEquivLeft_coeff_coeff]; exact z.lo o) (Nat.cast_nonneg _) d (fun x m => (norm_leading_coeff_mul_le_card_mul (n := fun i => σ * i)
      (c := fun i => eval x ((optionEquivLeft ℂ _ Q).coeff i)) i (fun l c => (j l (Finset.mem_of_mem_erase c)).lt_of_ne fun e =>
        Finset.ne_of_mem_erase c (Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one u) e))) ?g1 fun i => (l.option_equiv_left_coeff i).norm_eval_le
          (Nat.one_le_cast.2 (show 1 ≤ F R by omega)) (fun i => (o.up.2 i).trans (Nat.cast_le.2 (o.apply_zero_le_iterate_succ 0 R)))
          fun i => (m i).2.le.trans (Nat.ofNat_le_cast.2 r')).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by positivity))) y m).trans ?g2
  case g1 =>
    simp only [← zpow_mul, ← mul_assoc, u, one_mul, zpow_natCast]
    rw [← e x m, optionEquivLeft_elim_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  case g2 =>
    have := (Nat.mul_le_mul p (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left p R))))).trans
      (product_bound_le_triple_iterate (r'.trans p) (r.trans p) ((n.trans r).trans p) le_rfl)
    replace this : _ ≤ F^[2] R := o.le_iterate_succ_of_tower_bound (j := 6) (k := 1) b this
    exact_mod_cast this
theorem tagCoordMap : growthEstimate2 := fun _ _ _ _ o b _ n f d h => by
  simpa only [zpow_one] using norm_zpow_mul_prod_le_iterate o b n h (mul_one 1) (by simpa only [zpow_one] using d.differentiableOn)
end PureShimuraBounds2.HeightSizeComparisons.AnalyticUnitComparison
