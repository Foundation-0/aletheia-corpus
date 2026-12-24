/- Reading edition
Combines Cartan classification, atypical framework estimates, theta matrix arithmetic,
ℓ-adic comparison, geometric stabilizers, model descent, and torsion generation reduction
to deduce the top-level domain constant bound.
-/

import P.PureShimura.G.GaloisEigenvalueCountTransfer
import P.PureShimura.C.CentralizerFlatnessAssembly
import P.PureShimura.I.IntegralityOfAdjointSpans
import P.PureShimura.G.GaloisInvarianceOfSpectra
import P.PureShimura.C.CubeSemisimpleIdealDecomposition
import P.PureShimura.M.MaximalTorusAndWeights
import P.PureShimura.C.CentralizerOfGeneratingSemisimpleSubalgebras
import P.PureShimura.K.KillingRepresentationsAndIdealComplements
import P.PureShimura.U.UltraproductLieValuationTransfer
import P.PureShimura.K.KillingFormProjectionDenominators
import P.PureShimura.K.KernelLevelFromBounds
import P.PureShimura.C.CartanConjugacyViaNilpotentExponentials
import P.PureShimura.H.HankelTraceSpectrumCardinality
import P.PureShimura.R.RootSubalgebraSemisimpleEquality
import P.PureShimura.P.PadicClosureComplexEmbeddings
import P.PureShimura.T.TraceFormRationalComparison
import P.PureShimura.C.CompatibleSubspaceFinitenessAssembly
import P.PureShimura.S.SymplecticRepresentationPackaging
import P.PureShimura.M.ModPSpanWitnessAssembly

set_option autoImplicit false
namespace PureShimura2.BinaryPolynomial2.everyAtom

theorem smul_up_eq_self (dyn : Lie.CartanClassification) (hLieDomain : Lie.MinusculeAbelianDichotomy) (hFinMod : Lie.DefiningMatrixHeightBound) : UniformConjugationBound := W.centralizer_of_dense_specialization semisimple_conjugate_into_cartan (X.specializations_bound W.weylElement W.faithful_representation_statement dyn hLieDomain hFinMod)
theorem exists_scheme_bound_of_orthogonality {S : Scheme2} (a2 : Siegel2.F.GaloisTransitivity) (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (locUnif : Siegel2.LocalUniformization) (hRoutingStep : Siegel2.SpecialLieStructure) (energyBounds : Siegel2.SubvarietyBasicProperties) (hIntermediateStep2 : Siegel2.MinimalLieDomainProperties) (hBlock5 : Siegel2.BlockLieProducts)
    (map_arithmeticAction2 : Siegel2.LieDomainTransportByIsomorphism) (defectIdeal : Siegel2.LatticeIndexBound) (base : Siegel2.ThetaBaseExistence) (a1 : Siegel2.NormalizedThetaGaloisExistence) (hBaseAux9 : Siegel2.torsionLevelFromThreeBounds) (hThetaAux24 : Siegel2.ThetaAndLieBounds.ThetaStandardAndRational) (hAnalyticInput2 : ThetaMatrixArithmetic.LevelFourPeriodicVectorsFixed) (f1 : ThetaMatrixArithmetic.pairedRowProduct)
    (dyn : Lie.CartanClassification) (hLieDomain : Lie.MinusculeAbelianDichotomy) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity) (c2 : F.hTwoLeC) (finiteness_branch_of_auxiliary_results : F.FieldEmbeddingTransfer) (hFlatRep : GaloisTransportOfRealizations) (powAct : GaloisTransportOfLieDomains)
    (hFixed7 : GaloisTransportOfHomomorphisms) (t1 : StabilizerFixesCentralizerModLevel) (hAuxInput13 : LinearGroup.SelfCorrespondencePreservesLeafSpace) (s0 : LinearGroup.SiegelModelExists) (hCombined3 : LinearGroup.IntegralScalingHeightBound) (m0 : LinearGroup.FrobeniusNorm) (k : LinearGroup.K) (height_bound_of_offdiag : LinearGroup.MinimalLieDomainGaloisTransport) (productCompatibility_holds : LinearGroup.ProductCompatibility3) (pc : LinearGroup.hasSizeBound)
    (zilber_pink_of_orthogonal_to_both : LinearGroup.ValuationMatrixBounds) (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) (en : Top.boundedAffineSubspaceLift) (hTranslationSize : hasTranslationInvariantSize.PlaceExistenceHypothesis) (sep : hasTranslationInvariantSize.TorsionReductionRigidity) (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties) (fin : hasTranslationInvariantSize.ThetaTorsionAndClosedSubgroupBounds) (hRelation3 : hasTranslationInvariantSize.unipotentGrowth) (ord : hasTranslationInvariantSize.EigenDecomposition S)
    (coordWeight : EffectiveLieBound.BoundedIndexNonvanishingSubgroup) (ne : GeometricPointStabilizers.SpectrumCardAlgebraic) (unipotentCriterion_holds : EffectiveLieBound.UnipotentCriterion) (vanishing_of_lattice_translates : E.BoundedFrobeniusPrime → EffectiveLieBound.EffectiveBoundStatement) (hIndex2 : EffectiveLieBound.NumberFieldGaloisIndex) (main_step_holds : EffectiveLieBound.LocalAlignmentMatrices) (log : GeometricPointStabilizers.LogarithmExistence) (hScalarAction : EffectiveLieBound.CentralIdempotentDecomposition)
    (main_of_bounds : EffectiveLieBound.CentralizerSeparabilityBound) (mk : EffectiveLieBound.CompatibleSystemsExist) (x : GeometricPointStabilizers.Ext S) (rk : GeometricPointStabilizers.LAdicLieSpanContains S) (hExtStab : E.uniformPeriodWitnessBound S) (exists_domain_genus_constant_le_A60 : modelDescentFromInputs S) (gen : TorsionGenerationReduction S) : Top.DomainConstantBound S :=
  shift_invariant_of_le.top_result_of_auxiliary_inputs coordWeight ne unipotentCriterion_holds vanishing_of_lattice_translates hIndex2 main_step_holds x a2 log hScalarAction main_of_bounds mk W.weylElement W.killing_derived_compl_center (smul_up_eq_self dyn hLieDomain x.lie.2.2.1) padic_logVector_properties traceForm_rational_comparison (W.jacobson_etale_lifts_localize pointAtSix.intermediate_subalgebra_eq_isKilling) padic_embedding_statement_holds
    (IsAdStable.sum2 a2) (HasPermutationExpansion.real_ceiling_bound W.weylElement a2 overflow_le_bucket_capacity minLie) (HasPermutationExpansion.span_bounded_elements_eq_top l1 routing_lower_bound locUnif hRoutingStep energyBounds hIntermediateStep2 hBlock5 map_arithmeticAction2 defectIdeal base a1 hBaseAux9 hThetaAux24 hAnalyticInput2 f1) hFlatRep hAuxInput13 powAct hFixed7 t1 en s0
    (A.twisted_minor_bound_holds padic_logVector_properties padic_embedding_statement_holds zilber_pink_of_orthogonal_to_both hTranslationSize sep idealUnit fin S ord) rk hExtStab exists_domain_genus_constant_le_A60
    (PureShimura2.BinaryPolynomial2.EffectivePrimeBound.conditional_inputs_of_aux_inputs padic_embedding_statement_holds lv overflow_le_bucket_capacity minLie frameworkInput c2 finiteness_branch_of_auxiliary_results hCombined3 m0 k height_bound_of_offdiag productCompatibility_holds pc zilber_pink_of_orthogonal_to_both exists_iterated_contraction sep idealUnit fin hRelation3 S) gen (InFundamentalDomain.bounded_primitive_element S) (valuation_center_count_bound S)
    (Ab.global_construction_of_inputs l1 routing_lower_bound base a1 hThetaAux24 hAnalyticInput2 f1 overflow_le_bucket_capacity minLie t1 S) (kernel_level_from_product_theta S)

end PureShimura2.BinaryPolynomial2.everyAtom
