/- Reading edition
Constructs the model descent input from atypical framework and theta arithmetic
hypotheses, then combines it with Lie, ℓ-adic, and stabilizer inputs to prove the
top-level domain constant bound.
-/

import P.PureShimura.D.DomainConstantBoundAssembly
import P.PureShimura.T.TorsionGenerationReductionAssembly
import P.PureShimura.M.MainTheoremAssemblyFromInputs
import P.PureShimura.L.LAdicLimitsOfCompatibleSequences
import P.PureShimura.R.ResidueClosureUnderInvolution
import P.PureShimura.P.PAdicIntegralityOfRepresentations
import P.PureShimura.F.FiniteClassificationOfCompatibleLifts
import P.PureShimura.L.LieRepresentationsAndComplexStructures
import P.PureShimura.C.ComplexStructureInGeneratedAlgebra
import P.PureShimura.T.TransportOfComplexGeneratedAlgebras
import P.PureShimura.S.SquareRootsOfMinusOneAndSpectra
import P.PureShimura.I.IntertwinersOfCompatibleLifts
import P.PureShimura.P.PermutationExpansionAssembly
import P.PureShimura.V.ValuationBoundsForAlgebraicNumbers
import P.PureShimura.V.ValuationCompatibleAutomorphisms

set_option autoImplicit false
namespace PureShimura2.BinaryPolynomial2.everyAtom
open HasPermutationExpansion

theorem exists_domain_genus_constant_le_A60 (a2 : Siegel2.F.GaloisTransitivity) (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (red : Siegel2.AdaptedPolynomialBasis) (s1 : Siegel2.WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (exists_lower_bound_of_four_places : Siegel2.placesFour) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (base : Siegel2.ThetaBaseExistence)
    (a1 : Siegel2.NormalizedThetaGaloisExistence) (a3 : Siegel2.GaloisInverseAndCommutantTransport) (hThetaAux24 : Siegel2.ThetaAndLieBounds.ThetaStandardAndRational) (c2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (localReg : CongruenceOfGaloisCompatibility)
    (S : Scheme2) : modelDescentFromInputs S := fun _ _ hFlatRep hAuxInput13 =>
  have hL1 := KillingFormTransport.real_rep_invariance_of_inputs l1
  have r1 := KillingFormTransport.bounded_torsion_input_of_inputs l1 overflow_le_bucket_capacity
  HasPermutationExpansion.exists_domain_genus_constant_le_A60 l1 routing_lower_bound red s1 mulVec_eq_zero_of_det_ne_zero exists_lower_bound_of_four_places hFrame7 base a1 hThetaAux24 c2 f1 localReg r1 (KillingFormTransport.torsion_input_of_alg_transport (KillingFormTransport.statement_of_coefficientNorm l1)) (DominatesLogIterates.closure_input_of_inputs l1 minLie hL1 r1) (FactorNormBound.fourPermutations a2 l1 overflow_le_bucket_capacity minLie hL1 r1)
    (projection_mul_closed l1 hL1 r1 (KillingFormTransport.statement_of_coefficientNorm l1)) (Intertwiners.expansion_bound r1 (AlgebraicValuationBounds.exists_poly_derivation_extends extendLie.isAdmissible.exists_scaled_trace_projection) padic_embedding_statement_holds) S (PadicLimits.powAct a1 a3 zilber_pink_of_orthogonal_to_both hFlatRep hAuxInput13 r1 S)
theorem all {S : Scheme2} (a2 : Siegel2.F.GaloisTransitivity) (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (locUnif : Siegel2.LocalUniformization) (hRoutingStep : Siegel2.SpecialLieStructure) (energyBounds : Siegel2.SubvarietyBasicProperties) (hIntermediateStep2 : Siegel2.MinimalLieDomainProperties) (hBlock5 : Siegel2.BlockLieProducts)
    (map_arithmeticAction2 : Siegel2.LieDomainTransportByIsomorphism) (defectIdeal : Siegel2.LatticeIndexBound) (red : Siegel2.AdaptedPolynomialBasis) (s1 : Siegel2.WeightedSlTwoNormEstimate) (mulVec_eq_zero_of_det_ne_zero : Siegel2.ReducedBoundProperties) (exists_lower_bound_of_four_places : Siegel2.placesFour) (hFrame7 : Siegel2.TraceBoundedConjugatesInSet) (base : Siegel2.ThetaBaseExistence) (a1 : Siegel2.NormalizedThetaGaloisExistence)
    (a3 : Siegel2.GaloisInverseAndCommutantTransport) (hBaseAux9 : Siegel2.torsionLevelFromThreeBounds) (hThetaAux24 : Siegel2.ThetaAndLieBounds.ThetaStandardAndRational) (hAnalyticInput2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct)
    (dyn : Lie.CartanClassification) (hLieDomain : Lie.MinusculeAbelianDichotomy) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) (c2 : F.hTwoLeC) (finiteness_branch_of_auxiliary_results : F.FieldEmbeddingTransfer) (hFlatRep : GaloisTransportOfRealizations) (powAct : GaloisTransportOfLieDomains)
    (hFixed7 : GaloisTransportOfHomomorphisms) (t1 : StabilizerFixesCentralizerModLevel) (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (s0 : LinearGroup.SiegelModelExists) (hCombined3 : LinearGroup.IntegralScalingHeightBound) (m0 : LinearGroup.FrobeniusNorm) (k : LinearGroup.K) (height_bound_of_offdiag : LinearGroup.MinimalLieDomainGaloisTransport) (productCompatibility_holds : LinearGroup.ProductCompatibility3) (pc : LinearGroup.hasSizeBound)
    (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) (hk : LinearGroup.ProjectiveHeightLaws) (hOrderAux : LinearGroup.HasPermutationExpansion) (sk : LinearGroup.GaloisConjugationStatement) (en : Top.boundedAffineSubspaceLift) (hTranslationSize : hasTranslationInvariantSize.PlaceExistenceHypothesis) (sep : hasTranslationInvariantSize.TorsionReductionRigidity) (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties)
    (fin : hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds) (hRelation3 : hasTranslationInvariantSize.unipotentGrowth) (ord : hasTranslationInvariantSize.EigenDecomposition S) (coordWeight : EffectiveLieBound.BoundedIndexNonvanishingSubgroup) (ne : GeometricPointStabilizers.SpectrumCardAlgebraic) (unipotentCriterion_holds : EffectiveLieBound.UnipotentCriterion) (vanishing_of_lattice_translates : E.BoundedFrobeniusPrime → EffectiveLieBound.EffectiveBoundStatement) (hIndex2 : EffectiveLieBound.NumberFieldGaloisIndex)
    (main_step_holds : EffectiveLieBound.LocalAlignmentMatrices) (log : GeometricPointStabilizers.LogarithmExistence) (hScalarAction : EffectiveLieBound.CentralIdempotentDecomposition) (main_of_bounds : EffectiveLieBound.CentralizerSeparabilityBound) (mk : EffectiveLieBound.CompatibleSystemsExist) (x : GeometricPointStabilizers.Ext S) (rk : GeometricPointStabilizers.LAdicLieSpanContains S) (hExtStab : E.uniformPeriodWitnessBound S) :
    Top.DomainConstantBound S :=
  exists_scheme_bound_of_orthogonality a2 l1 routing_lower_bound locUnif hRoutingStep energyBounds hIntermediateStep2 hBlock5 map_arithmeticAction2 defectIdeal base a1 hBaseAux9 hThetaAux24 hAnalyticInput2 f1 dyn hLieDomain lv overflow_le_bucket_capacity minLie frameworkInput c2 finiteness_branch_of_auxiliary_results hFlatRep powAct hFixed7 t1 hAuxInput13 s0 hCombined3 m0 k height_bound_of_offdiag productCompatibility_holds pc zilber_pink_of_orthogonal_to_both exists_iterated_contraction en hTranslationSize
    sep idealUnit fin hRelation3 ord coordWeight ne unipotentCriterion_holds vanishing_of_lattice_translates hIndex2 main_step_holds log hScalarAction main_of_bounds mk x rk hExtStab
    (exists_domain_genus_constant_le_A60 a2 l1 routing_lower_bound red s1 mulVec_eq_zero_of_det_ne_zero exists_lower_bound_of_four_places hFrame7 base a1 a3 hThetaAux24 hAnalyticInput2 f1 overflow_le_bucket_capacity minLie zilber_pink_of_orthogonal_to_both (LinearGroup.ResidueSubspaceFamily.compatible_of_reduction hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag productCompatibility_holds s0 sk hOrderAux) S)
    (BoundedRepresentation.gen l1 routing_lower_bound base a1 hThetaAux24 hAnalyticInput2 f1 overflow_le_bucket_capacity minLie hAuxInput13 hk hOrderAux sk fin S)

end PureShimura2.BinaryPolynomial2.everyAtom
