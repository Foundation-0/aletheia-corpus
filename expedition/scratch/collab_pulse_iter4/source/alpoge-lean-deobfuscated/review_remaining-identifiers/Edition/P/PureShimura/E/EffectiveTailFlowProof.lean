/- Reading edition
Proves the effective tail flow statement with an explicit constant quartic in the
dimension, constructing holomorphic strip flows with controlled growth.
-/

import P.PureShimura.C.ComplexComboNormEstimates
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.C.CellAssignmentAndKernelStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.H
open Matrix Complex Filter Topology
open W (norm2 realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix ProjectiveThetaImageInvariance hasFamilySizeWithAdvice Control BoundedEquationFamily)
open N (isAutomorphismMatrix movesTo)
open N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff)
open EntrywiseAnalyticAt.Y (chosenPoint movesTo_movedPoint sigma_equivariant chosenPoint_eq rational_action_mul isAutomorphism_e2_shift blockMinGram_mul_norm_sq_eq e2_zero3 matrixPointMap_mem_subalgebra eq_mulVec_of_movesTo_real analyticAt_comp_holomorphic indicatorWeight)
open EntrywiseAnalyticAt.P (finite_coord_valuations_below_one integral_automorph_props base_point_mem_domain)
open U
open scoped N.NilpotentOrbitDegeneration
open EntrywiseAnalyticAt.P (liftToGenericFiber degree4 E chart_single_step_contraction e2_mulVec_basepoint complexify_eq_linear projectors_on_I_eigen)
variable {D : Datum2} {y : Vec2 D.n ℝ}
variable (hy : y ∈ D.X)
include hy
variable {a : D.NilpotentConeData} {c : Vec2 a.m ℝ}
omit hy
theorem effective_tail_flow_holds : EffectiveTailFlow := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [domainPairMatrix_eq_quadForm] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have hNuPos : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := movesTo_of_preconnected hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (exists_related_point hy (single_nonneg2 j) _ (by simpa using k)).elim fun _ t => flowFactor_ne_zero hy t) fun k => by
        rw [← norm_ne_zero_iff, norm_flowFactor_eq_det hy, G, nilpotentSum_smul_eq, frameVariable_single, show (I * (2 * ζ.im : ℝ)) • permutationTags (frameZeroSet (a.N j)) =
          (2 * I) • permutationTags (ζ.im • frameZeroSet (a.N j)) from funext fun i => by simp only [permutationTags, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (blockMinGram_pos hy).ne' (norm_ne_zero_iff.2 (det_lift_ne_zero_small hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((height_bound_of_offdiag hy).nonneg8 (frameZeroSet (a.N j))))
        rw [N.A.cartanForm_smul]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => movesTo_movedPoint (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => chosenPoint y (G a (Pi.single j 1) z), fun t => ‖automorphyFactor5 a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / blockMinGram D y,
    (tendsto_norm_atTop_imaginary hy j).atTop_div_const (blockMinGram_pos hy), ?_, fun f hf z m => (analyticAt_comp_flow hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(flow_single_eq a j z).subst (motive := fun g => movesTo D g y _) (T' z m), by
      rw [← flow_single_eq, finiteness_branch_of_auxiliary_results hy (T' z m), div_mul_cancel₀ _ (blockMinGram_pos hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have hDeltaLe : δ ≤ 1 := by nlinarith
  have k := flowFactor_root_ratio_bound hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have hNormSubNorm := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have hScaledNormBound := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at hNormSubNorm
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [norm_flowFactor_zero] at k
  refine (le_div_iff₀ (blockMinGram_pos hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (blockMinGram_pos hy).le) k)
  push_cast
  nlinarith⟩
end PureShimura2.SubdataAndModularForms.H
