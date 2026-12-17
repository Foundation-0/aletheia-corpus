/- Reading edition
Computes the squared centered norm of a generic fiber, proves independence from the
adapted point, and combines auxiliary estimates to bound distances at prime powers.
-/

import P.NumberFields.L.LocalSectionAndFiberPairingBoundsPart3
import P.NumberFields.G.GenericFiberFiniteIntegerStepsPart4
import P.Arithmetic.L.LocalDistanceBetweenNormalizedFibersPart2
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace PrimePowerFiberComparison

theorem centered_generic_fiber_norm_sq_eq_sum (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) {p : A.F × A.F} (hp : E.IsAdapted p) :
    norm2 (E.eval2 p).center2 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.degree2), FiniteRankModel.size2 (E.sectionSubmodule (e + 1)) -
        (2 * E.degree2 + 1) * ∑ v, (E.z v).mean2 - E.degree2 * (E.degree2 + 1) * A.M.mass2 - (∑ v, (E.z v).mean2) ^ 2 := by
  have a := LocalModels.Data2.sum_dim_product_eq_norm_sq E.toData2 hp.1
  have b := LocalModels.Data2.supportFiltration_degree_eq_sum E.toData2 hp.1
  rw [LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 hp] at a b
  have hm : mass2 (A.M.Sub Unit) = 1 := A.mass2
  rw [Filtration2.normOf_truncation_sq hm, b]
  linarith

theorem centered_norm_generic_fiber_eq (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) {p p' : A.F × A.F} (hp : E.IsAdapted p) (hp' : E.IsAdapted p') :
    norm2 (E.eval2 p).center2 = norm2 (E.eval2 p').center2 := by
  rw [← Real.sqrt_sq (normOf_nonneg (E.eval2 p).center2), ← Real.sqrt_sq (normOf_nonneg (E.eval2 p').center2),
    centered_generic_fiber_norm_sq_eq_sum A E hp, centered_generic_fiber_norm_sq_eq_sum A E hp']

end PrimePowerFiberComparison

open PrimePowerFiberComparison in
theorem prime_power_distance_of_aux_bounds (defectBound : Inputs3.TotalZeroEvalDefectBound) (pairingLower : Inputs3.FiberLocalPairingLowerBound) : PrimePowerFiberDistanceBound := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hRadiusEq : C.E.degree2 = k * R := by simp [LocalModels.Data2.degree2, C.range]
  have hs0 : ∀ v, (0 : A.CoordPolynomial) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hOnCurve : C.E.IsAdapted (0, 1) := by simpa using Lengths.GenericFiberFiniteIntegerStep.agreeOff C hs0
  have hFiberFinite : A.isFiniteBasic (C.E.eval2 (0, 1)) := by simpa [LocalExpansionData.SaturatedFiltration.eval2] using Lengths.GenericFiberFiniteIntegerStep.fin C hs0
  have hIntegerStep : LocalModels.IsIntegerStep (C.E.eval2 (0, 1)) (k * R) := by simpa [LocalExpansionData.SaturatedFiltration.eval2] using Lengths.GenericFiberFiniteIntegerStep.isIntegerStep_even_smul C hs0
  refine ⟨Inputs3.totalZeroEvalDefect A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (defectBound A C.E hOnCurve s).trans ?_
    have hD := A.D_nonneg hFiberFinite
    have hLogNonneg : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [boxErrorTerm, C.component2, hRadiusEq, C.H_eq_map_weight]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) hLogNonneg]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have huPos : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have hNeN : ∀ v, (((q : ℕ) ^ m : ℕ) : A.CoordPolynomial) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have huOnCurve : C.E.IsAdapted ((u : A.F), 1) := by simpa [hu] using Lengths.GenericFiberFiniteIntegerStep.agreeOff C hNeN
  have e0 : C.eval2 0 = C.E.eval2 (0, 1) := by simp [LocalExpansionData.SaturatedFiltration.eval2]
  have e1 : C.eval2 ((q : ℕ) ^ m) = C.E.eval2 ((u : A.F), 1) := by simp [LocalExpansionData.SaturatedFiltration.eval2, hu]
  obtain ⟨z', hzApprox, hzClose, -, hzBound⟩ := A.exists_scaled_step_approx hFiberFinite (LocalModels.IsIntegerStep.bounded2 hIntegerStep) ((k : ℝ≥0)⁻¹)
  have hzStep : LocalModels.IsIntegerStep z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at hzClose
  have G := pairingLower A C.E q hOnCurve huPos.ne' huOnCurve hzApprox hzStep
  rw [hvu] at G
  push_cast at G
  have height_bound_of_offdiag := LocalModels.height_bound_of_offdiag A.mass2 C.E.toData2 hk 1 (by simp) (by simpa using hOnCurve) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) hzStep
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, neg_zero,
    NNReal.coe_natCast] at height_bound_of_offdiag
  have hm : mass2 (A.M.Sub Unit) = 1 := A.mass2
  have short := Filtration2.dist_truncation_le hm z' ((k : ℝ≥0)⁻¹ • C.E.eval2 (0, 1))
  rw [Filtration2.truncation_smul] at short
  have hNormNonneg : 0 ≤ norm2 (C.E.eval2 (0, 1)).center2 := normOf_nonneg _
  have hQ : norm2 (C.E.eval2 (0, 1)).center2 ^ 2 / k - 2 * norm2 (C.E.eval2 (0, 1)).center2 ≤
      (C.E.h A.mass2).truncatedLocalPairing 1 z' (R + 1) - z'.mean2 * ∑ v, (C.E.z v).mean2 := by
    nlinarith [height_bound_of_offdiag, mul_le_mul_of_nonneg_right (short.trans hzBound) hNormNonneg]
  have hb : ((m : ℝ≥0) : ℝ) * ((norm2 (C.E.eval2 (0, 1)).center2 / k) ^ 2 - 2 * (norm2 (C.E.eval2 (0, 1)).center2 / k)) -
      2 * ((R : ℝ) + 1) * Inputs3.totalZeroEvalDefect A C.E q / k ≤
      (A.bracket2 q).b ((k : ℝ≥0)⁻¹ • C.E.eval2 ((u : A.F), 1)) ((A.bracket2 q).nu2 ((m : ℝ≥0) • z')) := by
    have h := (A.bracket2 q).busemann_smul_shift (k : ℝ≥0)⁻¹ 0 (C.E.eval2 ((u : A.F), 1)) ((A.bracket2 q).nu2 ((m : ℝ≥0) • z'))
    rw [Filtration2.translate_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * Inputs3.totalZeroEvalDefect A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hNormScale : norm2 ((k : ℝ≥0)⁻¹ • C.E.eval2 (0, 1)).center2 = norm2 (C.E.eval2 (0, 1)).center2 / k := by
    rw [Filtration2.truncation_smul, MetricCone.normOf_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : norm2 ((k : ℝ≥0)⁻¹ • C.E.eval2 ((u : A.F), 1)).center2 = norm2 (C.E.eval2 (0, 1)).center2 / k := by
    rw [Filtration2.truncation_smul, MetricCone.normOf_smul, centered_norm_generic_fiber_eq A C.E huOnCurve hOnCurve, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : norm2 (C.E.eval2 (0, 1)).center2 / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := MidpointSplitting.norm_truncation_le2 hm (Nat.cast_nonneg _) (grid_bounded_one_iff_integer_step.2 hIntegerStep)
    push_cast at h
    linarith
  have step := ArithmeticCore.E.WindowWeightTheory.isWindowWeight.FiltrationInterpolation.interp (A.bracket2 q) _ _ z' (m : ℝ≥0) _ _ hNormScale hX1 hzBound hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hMainIneq : (m : ℝ) ^ 2 * (8 * (norm2 (C.E.eval2 (0, 1)).center2 / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * Inputs3.totalZeroEvalDefect A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * Inputs3.totalZeroEvalDefect A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (norm2 (C.E.eval2 (0, 1)).center2 / k) + 4) ≤ (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * Inputs3.totalZeroEvalDefect A C.E q / k) =
        4 * m * (R + 1) * Inputs3.totalZeroEvalDefect A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt hMainIneq]

end ArithmeticCore.NumberFields.BoxEstimates
