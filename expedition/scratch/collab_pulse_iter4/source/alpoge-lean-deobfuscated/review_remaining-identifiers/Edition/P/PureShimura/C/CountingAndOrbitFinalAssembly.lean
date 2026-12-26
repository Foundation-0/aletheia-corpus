/- Reading edition
Combines the small point gap and counting result with orbit reduction inputs and period
domain coordinates to derive two final finiteness conclusions.
-/

import P.PureShimura.G.GaloisInvariantMatrixUnitsAndDelta
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.P.PadicReductionAndCountingStatements
import P.PureShimura.B.BoundedIndexAlternateAssembly
import P.PureShimura.E.ExpansionSymmetryProof
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Reduction16
open Matrix Polynomial
open L (harm)
open Transfer4 (logT queryKey Lower2)
open hasTranslationInvariantSize (minpolyRootSet roots_finite2)
variable {p n : ℕ} {δ : SquareMatrix n ℚ}
variable (s : (minpoly ℚ δ).Separable)
include s
omit s
variable (reduceModHom : Siegel2.AdaptedPolynomialBasis) (routing_lower_bound : Siegel2.GramDeterminantBounds) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (grp : GroupStructureAndHeckeTori) (red : IsogenyRelationAxioms) (rat : ExpansionTermSymmetries) (output : boundedFiberWitnesses) (mem_ideal_of_weightedHomogeneous : PigeonholeIsogenyCollision) (inner_frame_apply_eq_matrix_sum : AuxiliaryGeneratorsAreAutomorphisms)
include reduceModHom routing_lower_bound mulVec_eq_zero_of_det_ne_zero hFrame7 grp red rat output mem_ideal_of_weightedHomogeneous inner_frame_apply_eq_matrix_sum
theorem final_of_counting_and_orbit (cn : PureShimuraBounds2.PadicQuantitativeReduction.SmallPointGapAndCounting) (hbMem : PureShimuraBounds2.PadicQuantitativeReduction.ReductionFromSubgroupCounting) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) : GaloisSegmentLocalData :=
  fun D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, hReduction45⟩ := red D C g s
  obtain ⟨finiteness_branch_of_auxiliary_results, -, hRational3⟩ := rat D C g s
  obtain ⟨slotLabels, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous D C g s
  obtain ⟨finBound2, -, fin⟩ := bounded_index_variant_of_inputs grp red rat output D C g s
  obtain ⟨frameConst, hFrame26, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + finiteness_branch_of_auxiliary_results + slotLabels + finBound2 + 3 < p) => cn D C p e (by omega) c1 c2 finiteness_branch_of_auxiliary_results slotLabels finBound2 (grp' p e eg (by omega))
    (hReduction45 p e eg (by omega)) (hRational3 p e eg (by omega)) (mem_ideal_of_weightedHomogeneous p e eg (by omega)) (fin p e eg (by omega))
  exact ⟨c1 + c2 + finiteness_branch_of_auxiliary_results + 2 * slotLabels + finBound2 + frameConst + 3, by omega, fun p _ e eg l P b γ u t θ N w w' 𝔱 U x a1 a2 a3 iterTwoPowLe iterLeAckFive iterAckFourLe a7 ackSixIterLe groundDominates scaledNOneLe b2 =>
    hbMem D C p e (by omega) _ c1 c2 frameConst (model_bound_of_growth_and_coordinates D _ s g.hundred_le_lam).1 (k p e eg (by omega)) (grp' p e eg (by omega)) (hReduction45 p e eg (by omega)) hFrame26
      (inner_frame_apply_eq_matrix_sum p e eg (by omega)) P b γ u t θ N w w' 𝔱 U x a1 a2 a3 iterTwoPowLe iterLeAckFive iterAckFourLe a7 ackSixIterLe groundDominates scaledNOneLe b2 _ (by omega)⟩
theorem final_variant_of_counting (cn : PureShimuraBounds2.PadicQuantitativeReduction.SmallPointGapAndCounting) (hbMem : PureShimuraBounds2.PadicQuantitativeReduction.DeltaBoundFromSubgroupCounting) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) : SharedChannelBoundedGenerator :=
  fun r₀ c₁ hCOneArg _ D C g s => by
  obtain ⟨c1, -, grp'⟩ := grp D C g s
  obtain ⟨c2, -, hReduction45⟩ := red D C g s
  obtain ⟨finiteness_branch_of_auxiliary_results, -, hRational3⟩ := rat D C g s
  obtain ⟨slotLabels, -, mem_ideal_of_weightedHomogeneous⟩ := mem_ideal_of_weightedHomogeneous D C g s
  obtain ⟨finBound2, -, fin⟩ := bounded_index_variant_of_inputs grp red rat output D C g s
  obtain ⟨frameConst, hFrame26, inner_frame_apply_eq_matrix_sum⟩ := inner_frame_apply_eq_matrix_sum D C g s
  have k := fun p [Fact p.Prime] e eg (l : c1 + c2 + finiteness_branch_of_auxiliary_results + slotLabels + finBound2 + 3 < p) => cn D C p e (by omega) c1 c2 finiteness_branch_of_auxiliary_results slotLabels finBound2 (grp' p e eg (by omega))
    (hReduction45 p e eg (by omega)) (hRational3 p e eg (by omega)) (mem_ideal_of_weightedHomogeneous p e eg (by omega)) (fin p e eg (by omega))
  obtain ⟨z, hz⟩ : PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition D.n) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun z : ℕ => PureShimuraBounds2.PadicQuantitativeReduction.coordinateSubspace D.n (PureShimuraBounds2.PadicQuantitativeReduction.mul_supported D.n) = z :=
    .intro _ (b := by unfold PureShimuraBounds2.PadicQuantitativeReduction.coordinateSubspace PureShimuraBounds2.PadicQuantitativeReduction.vanishingDegreeBound PureShimuraBounds2.PadicQuantitativeReduction.exponentBoxCard PureShimuraBounds2.PadicQuantitativeReduction.mul_supported PureShimuraBounds2.Params.K; infer_instance) rfl
  exact ⟨c1 + c2 + finiteness_branch_of_auxiliary_results + slotLabels + finBound2 + frameConst + 3 + (c₁ + (1 + (2 * slotLabels + finBound2 + 1) + c₁) * (z + (z + 1) * z)), by omega, fun p _ e eg l =>
    hbMem D C p e (by omega) _ c2 frameConst r₀ c₁ _ (model_bound_of_growth_and_coordinates D _ s g.hundred_le_lam).1 (k p e eg (by omega)) (hReduction45 p e eg (by omega)) (inner_frame_apply_eq_matrix_sum p e eg (by omega)) hCOneArg
      (hz ▸ Nat.le_add_left _ _)⟩
end PureShimura2.LatticeModel.Reduction16
