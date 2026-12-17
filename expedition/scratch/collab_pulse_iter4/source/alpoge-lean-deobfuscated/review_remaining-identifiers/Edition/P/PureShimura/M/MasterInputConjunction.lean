/- Reading edition
Bundles all foundational input statements into one conjunction and derives the uniform
witness, ℓ-adic span, stabilizer and descent conclusions from it.
-/

import P.PureShimura.U.UniformLevelBoundAssembly
import P.PureShimura.R.RankReductionAssembly
import P.PureShimura.U.UniformPeriodWitnessAssembly
import P.PureShimura.M.MultiplicityEstimateAssembly
import P.PureShimura.D.DiscretenessAndCountingBounds
import P.PureShimura.I.IsogenyCongruenceConjugation
import P.PureShimura.V.VanishingOrderAxiomsForModularFunctions
import P.PureShimura.T.TripleProductCountingBounds
import P.PureShimura.U.UniformThetaComparisonConsequences
import P.PureShimura.G.GaloisEquivarianceThetaComparison
import P.PureShimura.E.EquivariantPullbackAndIntegralBounds
import P.PureShimura.C.CongruenceGaloisBoundAssembly
import P.PureShimura.A.ApproxClosureCongruenceLemmas
import P.PureShimura.V.VanishingOrderAndIntegralDescent
import P.PureShimura.C.ChartVanishingOrderAndWronskian
import P.PureShimura.N.NonarchimedeanLiouvilleBounds
import P.PureShimura.S.SeparatedAutomorphicFormBounds
import P.PureShimura.S.SmallIntegralKernelVectors
import P.PureShimura.C.CongruenceTorsionApproximation
import P.PureShimura.M.ModularSectionsAndOrbitDescent
import P.PureShimura.F.FixedPointLeavesAndTwistedFixedSets
import P.PureShimura.Z.ZeroEstimatesAndHomogeneousElimination
import P.PureShimura.K.KrullDimensionOfPrimeQuotients
import P.PureShimura.H.HomogeneousQuotientSubfields
import P.PureShimura.S.SliceSectionsAlgebraicDependence
import P.PureShimura.P.PolynomialBoundsAndCongruenceTransport
import P.PureShimura.H.HomogenizedPolynomialHeightBounds
import P.PureShimura.S.SeparatingFormsFromAuxiliaryInputs
import P.PureShimura.C.CoordinateEquivarianceAtFixedPoints
import P.PureShimura.L.LieCentralizerSlicesAndGaloisTransport
import P.PureShimura.E.EigenvalueBoundsAndPointStabilizers
import P.PureShimura.B.BasisSelectionForReductionBound
import P.PureShimura.P.PolynomialGridVanishingAndHeights
import P.PureShimura.C.ComplexEmbeddingsAndHeightBounds
import P.PureShimura.F.FinitenessAssembly
import P.PureShimura.S.StabilizerSequencesForceFullDomain
import P.PureShimura.C.ClosuresOrbitsAndCongruenceLevels
import P.PureShimura.N.NilpotentExponentialsAndPadicCounting
import P.PureShimura.Z.ZariskiClosuresAndTraceBoundedMonoids
import P.PureShimura.G.GradingFiltrationReductions
import P.PureShimura.F.FieldTransportAndSimpleFactors
import P.PureShimura.P.PadicDiagonalizationAndConjugation
import P.PureShimura.U.UltrametricBoundedSubgroupConjugation
import P.PureShimura.P.PadicPrimitiveElementApproximation
import P.PureShimura.P.PadicExponentialFixedLifts
import P.PureShimura.S.StabilizerFixedAlgebraicAssembly
import P.PureShimura.P.PullbackOfFixedSubspacesAlongEmbedding
import P.PureShimura.S.StabilizerBoundImplication
import P.PureShimura.U.UniformModularLatticeSeparation
import P.PureShimura.R.RootSystemsOfIntegralLieStructures
import P.PureShimura.M.MaximalSpectrumElementBounds
import P.PureShimura.L.LieAndTransportInputAssembly
import P.PureShimura.G.GaloisImageExtensionCommutation
import P.PureShimura.L.LocalLogApproximationAssembly
import P.PureShimura.S.SpectrumBoundsForLieImageSubspaces
import P.PureShimura.C.CongruenceLimitsAndAutomorphisms
import P.PureShimura.W.WeightFiltrationConjugationBounds
import P.PureShimura.K.KillingFormCentralizerIntegrality
import P.PureShimura.T.TotallyRealPolynomialSplittingFields
import P.PureShimura.F.FiniteOrderTwistsForIdeals
import P.PureShimura.F.FiniteSubfieldInSplittingField
import P.PureShimura.R.RegularSpanningSetsForIdeals
import P.PureShimura.F.FiniteOrderKillingIsometryReal
import P.PureShimura.P.PadicIdempotentIntegrality
import P.PureShimura.C.CentralizersAndComplexifiedSubspaces
import P.PureShimura.R.RegularAutomorphismRootDecomp
import P.PureShimura.D.DegreeBlockStabilityAndUniformPoints
import P.PureShimura.R.RationalCoordinatesAndIdealizers
import P.PureShimura.G.GaloisFixingSubgroupsAndLevels
import P.PureShimura.P.ProjectorDenominatorBounds

set_option autoImplicit false
namespace PureShimura2.GeometricPointStabilizers.everyAtom
def SegmentOutputs : Prop :=
  Siegel2.F.domainAutomorphismProperties ∧ Siegel2.F.GaloisTransitivity ∧ Siegel2.F.hNPos4 ∧ Siegel2.F.AdjointPairs ∧ Siegel2.F.OperatorAnticommutators ∧ Siegel2.F.ProductExpansionNormBounds ∧ Siegel2.F.ModelDimensionFormula ∧ Siegel2.F.BinaryPolynomial2 ∧ Siegel2.AdaptedPolynomialBasis ∧ Siegel2.coefficientNorm2 ∧ Siegel2.GramDeterminantBounds ∧ Siegel2.uniformHeightOrSubspace.FieldEnlargementBound ∧
  Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound ∧ ThetaMatrixArithmetic.pairedRowProduct ∧ HermitianTransfer.HermitianPointsHaveDomainLifts ∧ AdaptedPolynomialBasis ∧ UniformGenusBound ∧ QuadraticProjectionBound ∧ ThetaBaseExistence ∧ CharacterizationStatement ∧ ThetaAlgebraicityFromTorsion ∧ PrimeFiltrationFamily ∧ GaloisTransportOfHomomorphisms ∧ StabilizerFixesCentralizerModLevel ∧ F.CanonicalHeights2 ∧ F.SpecialLieStructure ∧ F.SubvarietyBasicProperties ∧ F.MinimalLieDomainProperties ∧ F.LieDomainTransportByIsomorphism ∧
  F.SpecialPointCountabilityAndDensity ∧ F.hTwoLeC ∧ F.InertiaFiniteness ∧ F.FiniteCompatibleSubspacesAtLevel ∧ F.FiniteTranslatesMeetingReducedSet ∧ F.LocalFinitenessAndTranslateLifting ∧ F.GeneralPositionDensity ∧ Lie.Comparison2 ∧ Lie.PeriodDomainCompatibility ∧ N.BoundedFrobeniusPrime ∧ N.domainAutomorphismProperties ∧ N.AdaptedValuationEstimates ∧ EntrywiseAnalyticAt.ProjectiveThetaImageInvariance ∧ EntrywiseAnalyticAt.automorphicFormsClosure ∧ EntrywiseAnalyticAt.SideFactorFamily ∧
  EntrywiseAnalyticAt.Y.FiniteCuspCover ∧ EntrywiseAnalyticAt.localSliceParametrization ∧ FunctionalTranscendence.PeriodCoordinateTopology ∧ FunctionalTranscendence.DefiningMatrixHeightBound ∧ FunctionalTranscendence.BoundedWronskianPowerExpansion ∧ HasLocalProductExpansion.AutomorphicClosedSetCriterion ∧ HasLocalProductExpansion.HolomorphicFunctionAxioms ∧ HasLocalProductExpansion.LocalWeakSpecialCharts ∧ scaleFactor5.LocalChartsExist ∧ scaleFactor5.RationalProjection2.spanCondition ∧ LinearGroup.IntegralScalingHeightBound ∧ LinearGroup.FrobeniusNorm ∧ LinearGroup.K ∧
  LinearGroup.Transfer4 ∧ LinearGroup.PointMorphisms ∧ LinearGroup.MinimalLieDomainGaloisTransport ∧ LinearGroup.ProductCompatibility3 ∧ LinearGroup.hasSizeBound ∧ LinearGroup.ProjectiveHeightLaws ∧ LinearGroup.BoundedSymplecticDiagonalization ∧ LinearGroup.BlockStatementFamily ∧ LinearGroup.IntertwinerEntryBound ∧ LinearGroup.ChartVariationExists ∧ LinearGroup.LeafIsExpOrbit ∧ LinearGroup.DominatingRationalVectorExists ∧ LinearGroup.HeightSizeComparisons ∧ LinearGroup.ValuationMatrixBounds ∧ LinearGroup.SelfCorrespondencePreservesLeafSpace ∧
  LinearGroup.CorrespondenceCommutesWithCentralizer ∧ LinearGroup.WronskianNonvanishing ∧ LinearGroup.WronskianGaloisEquivariance ∧ FiniteGrowthAlgebra.invariantSubspaceClosed ∧ H.ThetaRatioExponentialBounds ∧ H.SubvarietyAssembly.SubvarietyIrreducibleCore ∧ Z.DuplicationModelHeightLowerBound ∧ Z.BoundedResidueBasisDegree ∧ Z.TameAnalyticIsRational ∧ Z.BoundedQuotientIntegralOver ∧ PadicFrobeniusLift.CoordinateDenominatorBound ∧ W.siegelKernelSpanBound ∧ SubdataAndModularForms.HasPairedFlagTransfer ∧ SubdataAndModularForms.ModelDimensionFormula ∧
  SubdataAndModularForms.NumericalBounds ∧ SubdataAndModularForms.uniformAuxiliaryChartBounds ∧ SubdataAndModularForms.RankStatement ∧ SubdataAndModularForms.sl2TripleExpIdentities
theorem all (o : SegmentOutputs) {S : Scheme2} (_ : ModelValuationsAndHeights.ModelProjectiveEmbeddingBounds S) (x : Ext S) :
    E.uniformPeriodWitnessBound S ∧ LAdicLieSpanContains S ∧ uniformRestrictedStabilizerBound ∧ DoubleCoverWithSmallBoundary S ∧ combinedStabilizerBound S ∧ LinearDescentOfTrivialTorsionFiber S := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _⟩ := o
  obtain ⟨⟨_, _, _, _, -⟩, ⟨-, _, -⟩, ⟨_, _, -, _, -⟩, ⟨_, -, -, _⟩, -, _, -, _, -, -, _, -⟩ := id x
  have := HodgeDecomposition.dim_le_succ_of_minimal_prime_over_span; have := HodgeDecomposition.indexWeight; have := HodgeDecomposition.kerFixedField; have := ZeroEstimates2.hTelescoping; have := bigN.main3; have := HasBoundedProjectiveCoords.exists_bounded_coeffs_det_ne_zero; have := HasBoundedProjectiveCoords.low; have := HasBoundedProjectiveCoords.hse
  have := HasBoundedProjectiveCoords.zariski_closure_is_submonoid; have := HasBoundedProjectiveCoords.bounded_of_trace_bounded; have := HasBoundedProjectiveCoords.spectrumCard; have := HasBoundedProjectiveCoords.spectrumCard_bound_of_tangent_limit; have := padic_logVector_properties; have := UltrametricCartanConjugacy.bounded_subgroup_conjugate_bounded; have := PadicFixedPointExponentials.padic_packing_and_centralizer_covering
  have := LT.A.K.reduction_data_exists; have := E.SmallIntegralKernel.small_integral_kernel_rank_bound; have := Auxiliary56.X.isogeny_conjugation_holds; have := Auxiliary56.vanishing_axioms_hold; have := AlgebraicIdempotentExists.Q.weightLevelSet; have := AlgebraicIdempotentExists.Q.bound_of_equivariant_integral
  have := E7.sublattice_volume_contraction; have := E7.congruence_elements_commute_with_endos; have := E7.exists_totally_real_galois_field_containing; have := E7.ideals_have_finite_order_twist; have := E7.ideals_have_regular_spanning_set
  have := E7.finite_order_isometry_is_real; have := E7.idempotent_endo_is_integral; have := uniform_lattice_separation_modulus; have := root_span_criterion; have := EffectiveLieBound.CentralizersAndDiscriminants.root_system_of_toral; have := PadicLevelBounds.HasBoundedProjectiveCoords.evalRight
  have := E7.bounded_diagonal_torsion2; have := PadicLevelBounds.exists_bounded_root_decomp; have := PadicLevelBounds.reduction_extension_holds; have := PadicLevelBounds.AdelicCongruence.arithmetic_group_properties_hold
  have : E.TorsionApproximation.KernelSquareTorsionApproximation := by apply E.TorsionApproximation.of_basis_and_gram_bounds <;> with_reducible assumption
  have : TorusDecompositionFacts := by apply R.main_of_lie_inputs (S := S) <;> with_reducible assumption
  have : uniformPointStabilizerBound := by apply SpecialPointTorsion.uniform_point_stabilizer_bound <;> with_reducible assumption
  have : ModularFormSpaceAxioms := by apply OrbitClosuresAndStabilizers.sections_ground_relation_framework <;> with_reducible assumption
  have : BoundTransferStatement := by apply OrbitClosuresAndStabilizers.subgroup_bound_of_coset_cover <;> with_reducible assumption
  have : InducedHomFamilyExists := by apply OrbitClosuresAndStabilizers.algebraicIndependent_of_no_relations <;> with_reducible assumption
  have : ThetaAdditionFormula := by apply ZeroEstimates2.add <;> with_reducible assumption
  have : FiniteDegreeClosureCardBound := by apply ZeroEstimates2.explicit_cardinality_bound_at_zero <;> with_reducible assumption
  have : ChartPointLiftsAlongMorphism := by apply OrbitClosuresAndStabilizers.main_bound_of_auxiliary_inputs <;> with_reducible assumption
  have : FixedPointDegreeSumBound := by apply OrbitClosuresAndStabilizers.ext_fixes_invariant <;> with_reducible assumption
  have : frameTransportUnderBasisChange := by apply OrbitClosuresAndStabilizers.trace_mul_neg <;> with_reducible assumption
  have : coordinateStabilizerBound := by apply SpecialPointTorsion.stabilizer_assembly (S := S) <;> with_reducible assumption
  have : AlgebraicIdempotentExists.FaithfulEmbeddingsFromColumns := by apply AlgebraicIdempotentExists.Q.pull <;> with_reducible assumption
  have : AlgebraicIdempotentExists.thetaComparisonOfDegreeBounds := by apply AlgebraicIdempotentExists.Q.seq2 <;> with_reducible assumption
  have : ThetaHeightUnderHeckeBound S := And.right (by apply AlgebraicIdempotentExists.Q.scheme_bounds_of_theta_comparison <;> with_reducible assumption)
  have : Auxiliary56.consequencesOfThetaComparison S := by apply AlgebraicIdempotentExists.Q.scheme_theta_comparison_consequences <;> with_reducible assumption
  have : SeparatingFormsExist2 S := by apply bigN.combinedTensor <;> with_reducible assumption
  have : DoubleCoverWithSmallBoundary S := by apply SpecialPointTorsion.homogenized_relation_assembly <;> with_reducible assumption
  have : LevelSubgroupEtaleReduction := by apply SpecialPointTorsion.levelSubgroupEtaleReduction_holds <;> with_reducible assumption
  have : schemeStabilizerBound S := by apply SpecialPointTorsion.galois_slice_assembly <;> with_reducible assumption
  have : combinedStabilizerBound S := by apply SpecialPointTorsion.local_expansion_assembly2 <;> with_reducible assumption
  have : LinearDescentOfTrivialTorsionFiber S := by apply main_of_finiteness_inputs2 <;> with_reducible assumption
  have : AlgebraicIdempotentExists.ValuationDecayExponentBound := by apply AlgebraicIdempotentExists.Q.orbitPoint <;> with_reducible assumption
  have : AlgebraicIdempotentExists.AdaptedPointTransferByGaloisCompatibility := by apply AlgebraicIdempotentExists.Q.hSmul3 <;> with_reducible assumption
  have : AlgebraicIdempotentExists.ConjugateModularFormTransfer := by apply AlgebraicIdempotentExists.Q.continuous_automorphy_det <;> with_reducible assumption
  have : AlgebraicIdempotentExists.integralHomogeneousDescent := by apply AlgebraicIdempotentExists.Q.integral_homogeneous_descent_of_fin <;> with_reducible assumption
  have : AlgebraicIdempotentExists.transferAcrossDomain := by apply AlgebraicIdempotentExists.Q.sigma_equivariant <;> with_reducible assumption
  have : AlgebraicIdempotentExists.HeckeTranslateZeroStatement S := by apply AlgebraicIdempotentExists.Q.scheme_effective_galois_bound <;> with_reducible assumption
  have : AlgebraicIdempotentExists.modularFormSpanningBound := by apply AlgebraicIdempotentExists.Q.chartsCombined <;> with_reducible assumption
  have : Auxiliary56.analyticDimensionBound S := by apply Auxiliary56.everyAtom.derive_analytic_dimension_bound <;> with_reducible assumption
  have : indexedSchemeStabilizerBound S := by apply AlgebraicIdempotentExists.Q.scheme_counting_bound <;> with_reducible assumption
  have : AuxiliaryPolynomialExists4 S := by apply Auxiliary56.DiscretenessAndSeparatedSets.counting_bound_holds <;> with_reducible assumption
  have : LatticeIndexBound := by apply OrbitClosuresAndStabilizers.defectIdeal <;> with_reducible assumption
  have : BoundedLevelDescent := by apply OrbitClosuresAndStabilizers.boundedStepPoints <;> with_reducible assumption
  have : NilpotentFlowVanishingBound := by apply NilpotentPadicOrbits.algRoot <;> with_reducible assumption
  have : ConjugationBoundOfFrame := by apply TriBits.padic_conjugation_assembly <;> with_reducible assumption
  have : PrimitiveProjectionPairStatement := by apply LT.A.K.primitive_projection_pair_holds <;> with_reducible assumption
  have : E7.ExistsTrivializingField := by apply E7.pointAtSix.stabilizer_fixed_of_congruence_lift <;> with_reducible assumption
  have : E7.ReductionPlaceStatement := by apply E7.prime_matching_from_hypotheses <;> with_reducible assumption
  have : PadicLevelBounds.fixedPointOrbitBound := by apply PadicLevelBounds.Ab.boundExists <;> with_reducible assumption
  have : LargeLevelParameterChoice S := by apply E7.final_statement_of_inputs4 <;> with_reducible assumption
  have : LocalLogApproximationAndSeparation S := by apply E7.local_log_approximation_and_separation <;> with_reducible assumption
  have : LocalSetupExists S := by apply E7.main_of_components4 <;> with_reducible assumption
  have : LieSpanFullOrReducible S := by apply E7.affine_system_statement <;> with_reducible assumption
  have : LAdicLieSpanContains S := by apply E7.main_aux <;> with_reducible assumption
  have : PadicLevelBounds.reductionExistsStatement := by apply PadicLevelBounds.CellAssignment.reduction_exists_of_domain_props <;> with_reducible assumption
  have : projectionStabilizerBound := by apply SpectrumMaximizingElements.projectionStabilizerBound_of_hypotheses <;> with_reducible assumption
  have : simpleDomainStabilizerBound := by apply PadicLevelBounds.CellAssignment.stabilizer_bound_implication <;> with_reducible assumption
  have : CongruenceCommutesCommutant := by apply TransportAssembly.eigenvalue_rigidity <;> with_reducible assumption
  have : RebaseAutomorphyFactor := by apply TransportAssembly.move <;> with_reducible assumption
  have : EmbeddingFactorExponent := by apply embedding_factor_exponent <;> with_reducible assumption
  have : ModularFormPullback := by apply modular_pullback_of_inputs <;> with_reducible assumption
  have : uniformRestrictedStabilizerBound := by apply PullbackFixedSpaces.uniform_bound_of_inputs (S := S) <;> with_reducible assumption
  have : uniformLevelBound := by apply arithmetic_point_bound_of_theta_and_lie_inputs (S := S) <;> with_reducible assumption
  obtain ⟨_, _⟩ : hSizeBound8 S ∧ SubdomainIdempotentDecomposition S := by apply rank_and_reduction_of_inputs <;> with_reducible assumption
  have : geomProduct S := by apply R.galois_level_bound_of_inputs <;> with_reducible assumption
  have : E.uniformPeriodWitnessBound S := by apply R.cartan_embedding <;> with_reducible assumption
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> with_reducible assumption
end PureShimura2.GeometricPointStabilizers.everyAtom
