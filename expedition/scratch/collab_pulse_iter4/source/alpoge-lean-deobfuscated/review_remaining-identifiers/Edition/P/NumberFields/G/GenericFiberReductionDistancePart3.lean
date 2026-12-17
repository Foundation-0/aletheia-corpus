/- Reading edition
Bounds the squared distance between the reduced generic fiber and the generic fiber of
reduced data using section dimension differences at an adapted point.
-/

import P.NumberFields.G.GenericFiberReductionEstimatesPart3

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace GenericFiberReductionDistanceBound
variable {A : LocalExpansionData}

theorem red_inf_comap_le (π : A.pairConsistencyIndicator) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoordPolynomial) (S : A.M.Sub κ) :
    A.B.red π (S.comap2 (toFieldMatrix t)) ≤ (A.B.red π S).comap2 (t.map π.upper_companion) := by
  rw [← SubmoduleModel.Sub.map_le_iff_le_comap3]
  exact (A.B.red_sub2 π t _).trans ((A.B.red π).monotone (SubmoduleModel.Sub.map_comap_le2 _ _))

theorem red_lam_le (π : A.pairConsistencyIndicator) {k : ℕ} (z : Fin k → A.M.F) (R : Fin k → ℕ) :
    A.B.red π (SupportReduction.lam z R) ≤ SupportReduction.lam (fun v => A.restrictValue π (z v)) R := by
  refine le_iInf fun j => ((A.B.red π).monotone (iInf_le _ j)).trans ?_
  have h := red_inf_comap_le π (fun (_ : Unit) i => if i = j then (1 : A.CoordPolynomial) else 0) ((z j.1).step (R j.1 - j.2))
  have e₁ : toFieldMatrix (fun (_ : Unit) i => if i = j then (1 : A.CoordPolynomial) else 0) = fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [toFieldMatrix, Matrix.map, hi]
  have e₂ : Matrix.map (fun (_ : Unit) i => if i = j then (1 : A.CoordPolynomial) else 0) π.upper_companion =
      fun _ i => if i = j then 1 else 0 := by
    ext _ i
    by_cases hi : i = j <;> simp [Matrix.map, hi]
  rw [e₁, e₂] at h
  convert h using 2 <;> congr 1 <;> funext _ i <;> congr

theorem red_sections_le {k : ℕ} (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} {E' : LocalModels.Data2 (A.upper_companion π).M k} (h : E.IsReduction π E') (e : ℕ) :
    A.B.red π (E.sectionSubmodule e) ≤ E'.sectionSubmodule e := by
  rw [SupportReduction.sections_eq_iInf_branchSpace E.toData2 E.cast E.one, SupportReduction.sections_eq_iInf_branchSpace E' h.1 E.one, h.2.2, funext h.2.1]
  have h₁ := red_inf_comap_le π (intMatrixCast A.CoordPolynomial (SupportReduction.co E.mappedLift E.R e)) (SupportReduction.lam E.z E.R)
  have e₁ : toFieldMatrix (intMatrixCast A.CoordPolynomial (SupportReduction.co E.mappedLift E.R e)) = intMatrixCast A.F (SupportReduction.co E.mappedLift E.R e) := by
    ext i j
    simp [toFieldMatrix, intMatrixCast]
  have e₂ : (intMatrixCast A.CoordPolynomial (SupportReduction.co E.mappedLift E.R e)).map π.upper_companion = intMatrixCast _ (SupportReduction.co E.mappedLift E.R e) := by
    ext i j
    simp [intMatrixCast]
  rw [e₁, e₂] at h₁
  exact h₁.trans (SubmoduleModel.Sub.comap_mono2 _ (red_lam_le π E.z E.R))

theorem eval_rel_le_sectionMassDefect {k : ℕ} (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} {E' : LocalModels.Data2 (A.upper_companion π).M k} (h : E.IsReduction π E') (s : A.CoordPolynomial)
    (e : ℕ) :
    ValuedLattice.rel ((E'.sectionSubmodule e).map (evalRow (π.upper_companion s, 1) e) : (A.upper_companion π).M.Sub Unit)
      (A.reduce2 π ((E.sectionSubmodule e).map (evalRow ((s : A.F), 1) e))) ≤ FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) := by
  have low := A.B.red_sub2 π (evalRow (s, 1) e) (E.sectionSubmodule e)
  rw [LocalModels.map_evalRow, toFieldMatrix, LocalModels.map_evalRow, map_one, map_one] at low
  refine (ValuedLattice.rel_anti_right _ low).trans ?_
  rw [← FiniteRankModel.rel_toReal, ← A.B.dim_red π (E.sectionSubmodule e), ← FiniteRankModel.rel_toReal_eq_dim_sub (red_sections_le E h e)]
  exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) (MeasuredSystem.rel_map_le _ _ _ _)

theorem agreeOff {k : ℕ} (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} {E' : LocalModels.Data2 (A.upper_companion π).M k} (h : E.IsReduction π E') {s : A.CoordPolynomial}
    (hs : E'.IsAdapted (π.upper_companion s, 1)) : E.IsAdapted ((s : A.F), 1) := by
  refine ⟨fun h₀ => one_ne_zero (congrArg Prod.snd h₀), fun v h₀ => hs.2 v ?_⟩
  have int : (E.mappedLift v 0 0 : A.CoordPolynomial) * s + (E.mappedLift v 0 1 : A.CoordPolynomial) = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [LocalModels.Data2.ratio_scalar_descends, E.cast v, intMatrixCast] using h₀
  simpa [LocalModels.Data2.ratio_scalar_descends, h.1 v, intMatrixCast] using congrArg π.upper_companion int

end GenericFiberReductionDistanceBound

open GenericFiberReductionDistanceBound in
theorem generic_fiber_reduction_dist_sq_bound : GenericFiberReductionDistanceBound := by
  intro A k E π E' s h hs'
  have hp := agreeOff E h hs'
  have hTotalRadiusEq : E'.degree2 = E.degree2 := by rw [LocalModels.Data2.degree2, h.2.2, LocalModels.Data2.degree2]
  have hx : GridBounded (E'.eval2 (π.upper_companion s, 1)) 1 E.degree2 :=
    grid_bounded_one_iff_integer_step.2 (hTotalRadiusEq ▸ E'.supportFiltration_eval_of_adapted hs' ▸ E'.supportFiltration_eval_boundedBy hs'.1)
  have hy : GridBounded (A.restrictValue π (E.eval2 ((s : A.F), 1))) 1 E.degree2 :=
    grid_bounded_one_iff_integer_step.2 (LocalExpansionData.bounded_by_reduce π (E.supportFiltration_eval_of_adapted hp ▸ E.supportFiltration_eval_boundedBy hp.1))
  have mean : (E'.eval2 (π.upper_companion s, 1)).mean2 = (A.restrictValue π (E.eval2 ((s : A.F), 1))).mean2 := by
    rw [LocalExpansionData.degree_reduce, ← E.supportFiltration_eval_of_adapted hp, ← E'.supportFiltration_eval_of_adapted hs', E.supportFiltration_degree_eq_sum hp.1, E'.supportFiltration_degree_eq_sum hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact LocalExpansionData.degree_reduce π (E.z v)
  have l1 : ∫ a, ValuedLattice.rel ((E'.eval2 (π.upper_companion s, 1)).step a) ((A.restrictValue π (E.eval2 ((s : A.F), 1))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.degree2), (FiniteRankModel.size2 (E'.sectionSubmodule (j + 1)) - FiniteRankModel.size2 (E.sectionSubmodule (j + 1))) := by
    rw [integral_eq_sum_ceil_grid one_pos (r := E.degree2) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hy.bounded2.low a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hx.2.2 a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [SupportReduction.sum_Ioc_eq_sum_fin _
      fun a => ValuedLattice.rel ((E'.eval2 (π.upper_companion s, 1)).step a) ((A.restrictValue π (E.eval2 ((s : A.F), 1))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [LocalExpansionData.step_reduce, SupportReduction.eval_step_eq_map_evalRow E.toData2 hp, ← hTotalRadiusEq, SupportReduction.eval_step_eq_map_evalRow E' hs']
    exact eval_rel_le_sectionMassDefect E h s _
  have law := (Filtration2.dist_sq_and_norm_sq_sub_le hx.bounded2 hy.bounded2).1
  rw [Filtration2.integral_abs_sub_of_degree_eq mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.degree2.cast_nonneg (α := ℝ))]

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
