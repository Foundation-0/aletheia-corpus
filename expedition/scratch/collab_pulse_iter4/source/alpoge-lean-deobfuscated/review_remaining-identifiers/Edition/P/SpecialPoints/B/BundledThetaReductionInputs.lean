/- Reading edition
Collects auxiliary hypotheses and derives height domination, contracting stabilizers,
compact realization and singleton bases for the reductions to normalized and admissible
theta systems.
-/

import P.SpecialPoints.F.FixedPointExtensionOfDerivativeSolutions
import P.SpecialPoints.C.CompatibleThetaLiftAssembly
import P.SpecialPoints.I.IteratedGrowthFunctionAssembly
import P.SpecialPoints.G.GaloisInvarianceOfAdjoinedFields
import P.SpecialPoints.H.HomogeneousCoordinateAlgebraFiniteness
import P.SpecialPoints.H.HomogeneousIntegralityAndRationality
import P.SpecialPoints.B.BlockDiagonalReductionOfForms
import P.SpecialPoints.K.KillingFormLatticeTransfer
import P.SpecialPoints.H.HeightArithmeticAndPullback
import P.SpecialPoints.D.DefinableProjectiveThetaConditions
import P.SpecialPoints.K.KillingFormPullbackScaling
import P.SpecialPoints.P.ProjectiveImageBoundsAssembly
import P.SpecialPoints.T.ThetaProjectiveAnalyticInverse
import P.SpecialPoints.H.HomogeneousEvaluationNormAndDerivative
import P.SpecialPoints.G.GaloisConjugateTorusProducts
import P.SpecialPoints.S.SmallPointActionBoundedness
import P.SpecialPoints.I.IsolatedDefinablePointBounds
import P.SpecialPoints.P.PackagedSlashAndHeightStatements

set_option autoImplicit false
namespace PureShimuraBounds2.ThetaCoordinateBounds.everyAtom
open PureShimura2
structure RestIndex : Prop where
  (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (haStep : EntrywiseAnalyticAt.automorphicFormsClosure) (hOrderAux : EntrywiseAnalyticAt.HasPermutationExpansion) (exists_local_poincare_approx : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.PeakingApproximationHypothesis) (bp : EntrywiseAnalyticAt.finiteCover) (sl : EntrywiseAnalyticAt.localSliceParametrization) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily) (quarterMin : EntrywiseAnalyticAt.boundedFormsVanishAtCusps) (intCast_mulVec_eq : EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.FiniteMonomialChartCover)
  (ch : PureShimura2.N.BoundedFrobeniusPrime) (idealUnit : PureShimura2.N.domainAutomorphismProperties) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (normExponent : FunctionalTranscendence.DefiningMatrixHeightBound) (hResidueBasis : Z.BoundedResidueBasisDegree) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (hDomainAuto2 : Siegel2.F.domainAutomorphismProperties)
  (lv : PureShimura2.F.CanonicalHeights2) (c2 : PureShimura2.F.hTwoLeC) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (minLie : PureShimura2.F.MinimalLieDomainProperties) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (periodLinearMap : PureShimura2.F.FiniteTranslatesMeetingReducedSet)
  (hDistLe6 : ThetaBaseExistence) (gatherAt : PureShimura2.AdaptedPolynomialBasis) (it : HasLocalProductExpansion.AlgebraicRelationProperty) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (nu : HasLocalProductExpansion.NumericalBounds) (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer)
  (tensor2 : SubdataAndModularForms.ModelDimensionFormula) (tr : SubdataAndModularForms.HasPairedFlagTransfer) (gp : SubdataAndModularForms.QuadraticFieldExtensionBound) (pr : SubdataAndModularForms.QuotientGrowthBound) (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (hDivMul5 : ModularFunctionBounds.HolomorphicDivision2) (f1 : ModularFunctionBounds.LinearProjectiveEmbedding) (fg : ModularFunctionBounds.ProjectiveEmbeddingFromForms) (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (down2 : ModelValuationsAndHeights.PrimeZeroLocusOpenDense)
  (ja : ModelValuationsAndHeights.existsUnitJacobianMinor)
  (hcLe2 : scaleFactor5.torsionLevelFromThreeBounds) (hBlockEnd : scaleFactor5.ConjugationDataLaws) (valuation_criterion_of_bound : scaleFactor5.valuationModelCriterion) (id : scaleFactor5.ChartAnalyticityLaws) (hyPolar : scaleFactor5.AdaptedProfileScheme) (pf : scaleFactor5.ValuationLowerBound2) (logDetDefect : scaleFactor5.BoundedGenericLift2) (sp : scaleFactor5.ModelTransitionBounds) (ignoreExtra : scaleFactor5.ContinuationAlongContractible)
  (shiftedVertexProduct : scaleFactor5.TraceBallsContractibleAndCovering) (b2 : scaleFactor5.TraceBallProperties) (rowSchedule : scaleFactor5.RationalProjection2.spanCondition) (un : scaleFactor5.PolyGrowthCongruentIsUnipotent) (hIdempotentExists : scaleFactor5.AlgebraicIdempotentExists) (flip_conjugate_holds : scaleFactor5.CompactProjectionLaws) (el : scaleFactor5.SpecialPointStructure2) (fx : scaleFactor5.CommutationCriterion) (slotDegree : scaleFactor5.LiftingStatement3)
  (shiftedCoordEval : scaleFactor5.discLiftingCriterion) (hk : scaleFactor5.LevelTransport) (h2 : scaleFactor5.LocalChartsExist) (cast_ad_eq_ad : scaleFactor5.GenusTransferExists)
variable (H : RestIndex) {F : ℕ → ℕ}
include H
theorem assemble7 : CoordPolynomial.PointCountHypotheses := ⟨H.cn, H.ch, H.idealUnit, H.hcLe2, H.hBlockEnd, H.valuation_criterion_of_bound, H.id, H.haStep, H.finiteIndex, H.hyPolar, H.pf, H.logDetDefect, H.sp, H.ignoreExtra, H.shiftedVertexProduct, H.b2, H.rowSchedule, H.gp,
  PolynomialChartFunctions.energy H.normExponent H.hResidueBasis, Morphism3.analytic_dilation_rigidity⟩
theorem height_domination_extension : HeightDominationExtension := IndexBound.height_domination_statement H.hDistLe6 H.f1
theorem bounded_contracting_stabilizers : BoundedContractingStabilizers (A 20) := PolynomialChartFunctions.bounded_contracting_stabilizers H.hDomainAuto2 H.gp
theorem controlledTensor : CompactProjectiveRealization := ProjectiveImageBounds.controlledTensor H.hDistLe6 H.down2 H.monoElt H.f1
theorem singleton_base_criterion : SingletonBaseCriterion := PolynomialChartFunctions.singleton_base_criterion H.ch H.height_bound_of_offdiag H.normExponent H.haStep H.exists_local_poincare_approx H.guardedPhi H.quarterMin H.intCast_mulVec_eq H.monoElt H.pr (controlledTensor H)
theorem assemble_normalized_theta_bounds (b : ∀ G, MonotoneWithAckermannLowerBound G → NormalizedThetaFromFaithful G) (g : MonotoneWithAckermannLowerBound F) (en : BoundedPeriodDichotomy F) (sr : ColumnsFromBoundedPeriods F) (hIrredBounds : IrreducibleFormBounds F) (sp : SubFamilyStable F) (de : BoundedIrreducibleDecomposition F) (gatherAt : AdaptedPolynomialBasis F) :
    BoundedFormProperty (hxPolar^[9] F) := LevelChoiceProof.holds_of_iterNinetyNine F g en sr hIrredBounds sp de gatherAt fun G g =>
  ⟨fun _ => ProjectiveImageBounds.projective_image_bounds_main H.lv H.hDistLe6 H.it H.ho H.hc H.tensor2 H.tr H.gp H.monoElt H.down2 H.f1 HomogeneousCoordinateAlgebra.hIL (bounded_contracting_stabilizers H) g,
    IntegralityBounds.holds H.cn H.tensor2 H.inner_frame_apply_eq_matrix_sum H.gatherAt H.periodLinearMap H.haStep H.bp H.sl H.guardedPhi H.fg H.map_arithmeticAction2 g, IntegralityBounds.levelPowerOperator_prod H.cn H.tensor2 g H.hOrderAux H.fg,
    HomogeneousCoordinateAlgebra.pull H.hDistLe6 H.monoElt H.cn H.haStep H.hDivMul5 H.f1 (height_domination_extension H) (HomogeneousCoordinateAlgebra.isAlgebraic_of_galois_equivariant H.lv H.overflow_le_bucket_capacity H.map_arithmeticAction2 H.frameworkInput) g, b G g⟩
theorem top (g : MonotoneWithAckermannLowerBound F) (al : BoundedFormProperty F) (de : BoundedIrreducibleDecomposition F) (ignoreExtra : CongruenceLiftFixingCentralizer F) : existsAdmissibleThetaChoice (hxPolar^[9] F) := LevelChoiceProof.adjoin_eq_top_of_tower_generators F g H.cast_ad_eq_ad H.h2 al de ignoreExtra fun G g =>
  have co := ThetaPairInvariance.cone2 (controlledTensor H) (ProjectiveImageBounds.bounded_projective_closure_reduction H.monoElt HomogeneousCoordinateAlgebra.hIL) G g
  ⟨CurveValuation.finite_set_pullback_reduction H.cn H.tensor2 H.inner_frame_apply_eq_matrix_sum g, co, ThetaPairInvariance.theta_pair_invariance_reduction H.lv H.ho H.nu ProjectiveImageBounds.weightLevelSet G g, HeightBound3.compatible_lifts_assembly H.hBlockEnd H.lv H.overflow_le_bucket_capacity H.map_arithmeticAction2 H.frameworkInput H.cn H.haStep H.hc H.ce H.finiteIndex
    H.hIdempotentExists H.el H.id H.logDetDefect H.pf (CoordPolynomial.consistency_main (assemble7 H)) (height_domination_extension H) (bounded_contracting_stabilizers H) g (Morphism3.kernel_test_holds H.lv H.hDistLe6 H.it H.ho (ground_iterated_scale g three_pos))
      (Morphism3.bounded_theta_action_matrices_of_invariance H.lv H.hDistLe6 H.it H.ho H.overflow_le_bucket_capacity H.map_arithmeticAction2 H.frameworkInput H.cn H.haStep g) co, ThetaNormalization2.evaluation_eq_and_mem_of_height_bounds H.cn H.hcLe2 H.hBlockEnd H.id H.haStep H.c2 H.un H.finiteIndex H.overflow_le_bucket_capacity H.minLie H.frameworkInput
        H.rowSchedule H.hIdempotentExists H.flip_conjugate_holds H.el H.fx H.slotDegree H.ignoreExtra H.shiftedVertexProduct H.shiftedCoordEval H.hk g⟩
theorem everyAtom_holds (b : ∀ G, MonotoneWithAckermannLowerBound G → NormalizedThetaFromFaithful G) (g : MonotoneWithAckermannLowerBound F) (en : BoundedPeriodDichotomy F) (sr : ColumnsFromBoundedPeriods F) (hIrredBounds : IrreducibleFormBounds F) (sp : SubFamilyStable F) (de : BoundedIrreducibleDecomposition F) (gatherAt : AdaptedPolynomialBasis F) :
    existsAdmissibleThetaChoice (hxPolar^[9] (hxPolar^[9] F)) := by
  have a := assemble_normalized_theta_bounds H b g en sr hIrredBounds sp de gatherAt
  rw [iterNinetyNine_iterate F] at a ⊢
  exact top H (ground_iterated_scale g (by norm_num)) a (de.mono (ground_iterate_mono_index g (j := 1) (by norm_num))) ((MatrixSubspaceSizeProperties.exists_int_lift_of_reduction g gatherAt).mono (ground_iterate_mono_index g (j := 99) (by norm_num)))
end PureShimuraBounds2.ThetaCoordinateBounds.everyAtom
