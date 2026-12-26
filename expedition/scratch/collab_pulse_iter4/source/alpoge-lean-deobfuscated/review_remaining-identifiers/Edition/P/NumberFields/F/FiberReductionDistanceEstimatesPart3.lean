/- Reading edition
Compares generic fibres of integral support data with their reductions modulo primes.
Bounds the squared distance by volume differences of sections, then assembles the fibre
reduction estimates.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart3
import P.NumberFields.A.ArithmeticSupportEstimateAssemblyPart4

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels ArithmeticCore.NumberFields.BoxEstimates

namespace FiberReductionEstimates
variable {A : LocalExpansionData}

private theorem rel_eval_row_le_dim_sub_dim {k : ℕ} (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} {E' : LocalModels.Data2 (A.upper_companion π).M k} (h : E.IsReduction π E')
    (s q : A.CoordPolynomial) (e : ℕ) :
    ValuedLattice.rel ((E'.sectionSubmodule e).map (evalRow (π.upper_companion s, π.upper_companion q) e) : (A.upper_companion π).M.Sub Unit)
      (A.reduce2 π ((E.sectionSubmodule e).map (evalRow ((s : A.F), (q : A.F)) e))) ≤ FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e) := by
  have low := A.B.red_sub2 π (evalRow (s, q) e) (E.sectionSubmodule e)
  rw [LocalModels.map_evalRow, toFieldMatrix, LocalModels.map_evalRow] at low
  refine (ValuedLattice.rel_anti_right _ low).trans ?_
  rw [← FiniteRankModel.rel_toReal, ← A.B.dim_red π (E.sectionSubmodule e),
    ← FiniteRankModel.rel_toReal_eq_dim_sub (Lengths.GenericFiberReductionDistanceBound.red_sections_le E h e)]
  exact ENNReal.toReal_mono (FiniteRankModel.rel_ne_top _ _) (MeasuredSystem.rel_map_le _ _ _ _)


private theorem adapted_of_reduction_adapted {k : ℕ} (E : A.B.IntegralSupportData k) {π : A.pairConsistencyIndicator} {E' : LocalModels.Data2 (A.upper_companion π).M k} (h : E.IsReduction π E')
    {s q : A.CoordPolynomial} (hs : E'.IsAdapted (π.upper_companion s, π.upper_companion q)) : E.IsAdapted ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.mappedLift v 0 0 : A.CoordPolynomial) * s + (E.mappedLift v 0 1 : A.CoordPolynomial) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [LocalModels.Data2.ratio_scalar_descends, E.cast v, intMatrixCast] using h₀
  simpa [LocalModels.Data2.ratio_scalar_descends, h.1 v, intMatrixCast] using congrArg π.upper_companion int

private theorem dist_reduce_generic_fiber_sq_le {k : ℕ} (E : A.B.IntegralSupportData k) (π : A.pairConsistencyIndicator) (E' : LocalModels.Data2 (A.upper_companion π).M k) (s q : A.CoordPolynomial)
    (h : E.IsReduction π E') (hs' : E'.IsAdapted (π.upper_companion s, π.upper_companion q)) :
    dist (A.restrictValue π (E.eval2 ((s : A.F), (q : A.F)))) (E'.eval2 (π.upper_companion s, π.upper_companion q)) ^ 2 ≤
      4 * E.degree2 * ∑ j ∈ Finset.range (2 * E.degree2), (FiniteRankModel.size2 (E'.sectionSubmodule (j + 1)) - FiniteRankModel.size2 (E.sectionSubmodule (j + 1))) := by
  have hp := adapted_of_reduction_adapted E h hs'
  have hTotalRadiusEq : E'.degree2 = E.degree2 := by rw [LocalModels.Data2.degree2, h.2.2, LocalModels.Data2.degree2]
  have hx : GridBounded (E'.eval2 (π.upper_companion s, π.upper_companion q)) 1 E.degree2 :=
    grid_bounded_one_iff_integer_step.2 (hTotalRadiusEq ▸ E'.supportFiltration_eval_of_adapted hs' ▸ E'.supportFiltration_eval_boundedBy hs'.1)
  have hy : GridBounded (A.restrictValue π (E.eval2 ((s : A.F), (q : A.F)))) 1 E.degree2 :=
    grid_bounded_one_iff_integer_step.2 (LocalExpansionData.bounded_by_reduce π (E.supportFiltration_eval_of_adapted hp ▸ E.supportFiltration_eval_boundedBy hp.1))
  have mean : (E'.eval2 (π.upper_companion s, π.upper_companion q)).mean2 = (A.restrictValue π (E.eval2 ((s : A.F), (q : A.F)))).mean2 := by
    rw [LocalExpansionData.degree_reduce, ← E.supportFiltration_eval_of_adapted hp, ← E'.supportFiltration_eval_of_adapted hs', E.supportFiltration_degree_eq_sum hp.1, E'.supportFiltration_degree_eq_sum hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact LocalExpansionData.degree_reduce π (E.z v)
  have l1 : ∫ a, ValuedLattice.rel ((E'.eval2 (π.upper_companion s, π.upper_companion q)).step a)
      ((A.restrictValue π (E.eval2 ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.degree2), (FiniteRankModel.size2 (E'.sectionSubmodule (j + 1)) - FiniteRankModel.size2 (E.sectionSubmodule (j + 1))) := by
    rw [integral_eq_sum_ceil_grid one_pos (r := E.degree2) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hy.bounded2.low a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => ValuedLattice.rel_eq_zero_of_le (by rw [hx.2.2 a (mul_one (E.degree2 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [SupportReduction.sum_Ioc_eq_sum_fin _ fun a => ValuedLattice.rel ((E'.eval2 (π.upper_companion s, π.upper_companion q)).step a)
      ((A.restrictValue π (E.eval2 ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [LocalExpansionData.step_reduce, SupportReduction.eval_step_eq_map_evalRow E.toData2 hp, ← hTotalRadiusEq, SupportReduction.eval_step_eq_map_evalRow E' hs']
    exact rel_eval_row_le_dim_sub_dim E h s q _
  have law := (Filtration2.dist_sq_and_norm_sq_sub_le hx.bounded2 hy.bounded2).1
  rw [Filtration2.integral_abs_sub_of_degree_eq mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.degree2.cast_nonneg (α := ℝ))]

private theorem adapted_smul_and_generic_fiber_eq {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : LocalModels.Data2 M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.IsAdapted p) : D.IsAdapted (c • p) ∧ D.eval2 (c • p) = D.eval2 p := by
  have off : D.IsAdapted (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [LocalModels.Data2.ratio_scalar_descends, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.supportFiltration_eval_of_adapted off, ← D.supportFiltration_eval_of_adapted hp]
  exact Filtration2.ext (funext fun a => (D.generatedFamily (D.stepIndex a)).eval_smul_of_ne_zero p hc)

end FiberReductionEstimates
open FiberReductionEstimates

theorem fiber_reduction_estimates : FiberReductionEstimates := by
  intro A k R H N z C
  have rr : (C.E.degree2 : ℝ) = k * R := by exact_mod_cast TowerExcessBound.total_radius_eq_mul C
  refine ⟨TowerExcessBound.symmetricTowerExcess C.E, TowerExcessBound.torsionSum C.E,
    ⟨TowerExcessBound.symmetricTowerExcess_nonneg Lengths.section_dimension_defect_bound C.E, TowerExcessBound.sum_tower_excess_le_dim_mul Lengths.section_dimension_defect_bound C.E⟩,
    ⟨TowerExcessBound.residue_series_nonneg C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (TowerExcessBound.weighted_residue_sum_le Lengths.section_degree_with_defects_bound C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.component2
    simp only [hz, C.H_eq_map_weight, rr, boxErrorTerm]
    have hkRNonneg : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := Lengths.reduction_exists_and_cast_injective A C P hP
  have hE := hex.choose_spec
  have hUpperQ : P.upper_companion (Q : A.CoordPolynomial) = (Q : algClosureZMod P.1) := by simp [Pair.upper_companion]
  have hc : (Q : algClosureZMod P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have hUpperS : P.upper_companion s = (Q : algClosureZMod P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have hQPowMul : (Q : algClosureZMod P.1) ^ ((P.1 : ℕ) - 2) * (Q : algClosureZMod P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (algClosureZMod P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (algClosureZMod P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz, map_one]
  set s' : A.CoordPolynomial := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.CoordPolynomial) * s with hSEq2
  have hUpperSPrime : P.upper_companion s' = σ.coeff 0 := by
    rw [hSEq2, map_mul, map_natCast, hUpperS, Nat.cast_pow, ← mul_assoc, hQPowMul, one_mul]
  have hPairValid : hex.choose.IsAdapted (P.upper_companion s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [LocalModels.Data2.ratio_scalar_descends, hE.1 v, C.mappedLift v, ClassWordReduction.branchSpace, hUpperSPrime, sub_eq_add_neg] using hu
  have hPairSmul : (P.upper_companion s, P.upper_companion (Q : A.CoordPolynomial)) = (Q : algClosureZMod P.1) • (P.upper_companion s', (1 : algClosureZMod P.1)) := by
    rw [hUpperSPrime, hUpperS, hUpperQ]
    simp [Prod.smul_mk]
  obtain ⟨hEvalFst, hEvalSnd⟩ := adapted_smul_and_generic_fiber_eq hex.choose (P.upper_companion s', 1) hc hPairValid
  rw [← hPairSmul] at hEvalFst hEvalSnd
  have d := dist_reduce_generic_fiber_sq_le C.E P hex.choose s (Q : A.CoordPolynomial) hE hEvalFst
  have hres : wittResiduePoint σ = wittResiduePoint (P.2 s') := by
    simp only [wittResiduePoint]
    rw [← hUpperSPrime]
    rfl
  have hPairEval := Lengths.perfect_filtration_eq_reduced_fiber A C P hex.choose s' hE inj hPairValid
  rw [hres, hPairEval, ← hEvalSnd, TowerExcessBound.tower_excess_eq_sum C.E hex, ← rr]
  simpa [vectorJet] using d

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
