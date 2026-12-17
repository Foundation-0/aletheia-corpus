/- Reading edition
Combines a long list of previously established properties to prove the final pair of
statements, namely the retraction for local charts together with a companion conclusion.
-/

import P.PureShimura.F.FrobeniusTwistLiftingStep
import P.PureShimura.E.ExtensionInterfaceInstances
import P.PureShimura.E.EtaleMorphismsAndCoordinateDerivations
import P.PureShimura.E.EtaleModPLiftingWithFrobenius
import P.PureShimura.S.SeparableLaurentSeriesExtensions
import P.PureShimura.B.BoundedChartDataAssembly
import P.PureShimura.H.HenselTypeLiftingFamilies
import P.PureShimura.E.EtaleNonzeroDivisorsAndDescent
import P.PureShimura.E.EtaleRepresentationAndDivisibility
import P.PureShimura.F.FactorialUnitsAndGroupMembership
import P.PureShimura.I.IntegralGroupElementsAndLifting
import P.PureShimura.A.AdicFrobeniusLiftCharts
import P.PureShimura.W.WeightGapDivisibilityFiltration
import P.PureShimura.P.PowerSeriesDerivationRigidity
import P.PureShimura.P.PowerSeriesAdicLiftIdeal
import P.PureShimura.C.ChevalleyIntegralModelsAndEstimates
import P.PureShimura.L.LocalThetaTransportBridge
import P.PureShimura.F.FrobeniusFixedSubringGeneration
import P.PureShimura.W.WittPairCompatibleLiftEvaluation
import P.PureShimura.D.DerivationLiftsAndAdjointRelations
import P.PureShimura.T.TrivialTwistedTorsionFiberBasics
import P.PureShimura.B.BasepointChartAndTranslationFactors
import P.PureShimura.C.ChartSaturationUnderTranslations
import P.PureShimura.T.TwistedTorsionCongruenceTools
import P.PureShimura.C.ChartSaturationAssembly
import P.PureShimura.H.HodgeDecompositionLiftAssembly
import P.PureShimura.F.FrobeniusIteratesAndLevelTranslations
import P.PureShimura.P.PairedFlagTransferAndComparisons
import P.PureShimura.C.CongruenceLevelDichotomy
import P.PureShimura.R.RegularCompleteRingsAreValuationLike
import P.PureShimura.T.TaggedSlotTransferAndGramBounds
import P.PureShimura.C.CentralizerRepresentativeBounds
import P.PureShimura.D.DerivationConstantsSubring
import P.PureShimura.C.CoverCompositionAndEtaleness
import P.PureShimura.F.FiberwiseLiftTransport
import P.PureShimura.G.GaloisEquivariantTorusUnits
import P.PureShimura.F.FrameMatricesAndBracketMorphisms

set_option autoImplicit false
namespace PureShimura2.FrobeniusChartsAndTransfer
open LatticeModel

theorem top (w : boundedFiberWitnesses) (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (fb : factorization3) (orbitInput2 : UniqueFrobeniusPowerSeriesExtension) (delta5 : FrobeniusGaugeHorizontality) (sr : PowerSeriesLiftProperties) (selectByKeyOrder : PairIterationProperties) (hFlatRep : StripDataExists) (hFinal24 : AlgebraicChartLiftExists)
    (complexMatrixEmbedding : frobeniusLiftsExist) (gp : compatibleLevelsExist) (hOrderAux : congruenceBaseChangeInvariance) (hFinMod : PeriodCoordinatesSatisfyDomain) (co : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) (normalizedDeviationSum : hasTranslationInvariantSize.IntegralLiftsFromUnitDet) (rel : FiniteGrowthAlgebra.BoundedSeminormKernelGenerators) (aut : FiniteGrowthAlgebra.domainAutomorphismProperties) (size2 : FiniteGrowthAlgebra.FrobeniusTwistedSurjectivity)
    (lb : FiniteGrowthAlgebra.TwistedCentralizerDenominatorBound) (re : FiniteGrowthAlgebra.GramDeterminantAndGenerationBounds) (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (a2 : Siegel2.F.GaloisTransitivity) (intervalProjection2 : ExistenceStatement) (torusElement2 : heightsStatementFromUniform) : RetractionForLocalCharts ∧ congruenceTransferAlongCovers :=
  have e2 := unique_theta_lift toSubmodule2 estimate_inputs
  have hSubmoduleAux := lifting_implies toSubmodule2
  have o := hPt toSubmodule2 estimate_inputs
  have un := ramanujanIdentities.exists_poly_derivation_extends toSubmodule2 ex
  have cl := AuxiliaryHypothesis.extended_group_law_consequences toSubmodule2
  have cn := AdicChartLifts.chart_frobenius_lift_theorem toSubmodule2 hSubmoduleAux
  have nb := N.repSubgroupConjAndIndex_of_liftingProperty w toSubmodule2 quarterMin firstErrorBound estimate_inputs e2 hSubmoduleAux (GaloisTorusUnits.eq_of_comap_eq2 aut) cn (GaloisTorusUnits.congruence_lifting_assembly aut size2 ex toSubmodule2 quarterMin cn estimate_inputs hSubmoduleAux fb)
  have sp := N.span_bounded_elements_eq_top w quarterMin estimate_inputs hSubmoduleAux
  have hNAux := N.algebraic_of_fiber_relation w quarterMin estimate_inputs e2 hSubmoduleAux hFinMod
  have ta := GaloisTorusUnits.theta_ratio_statement w coordDiff.term_model_exists (GaloisTorusUnits.norm2 w coordDiff.term_model_exists (GaloisTorusUnits.rational_matrix_statement_of_galois a2) (GaloisTorusUnits.auxiliary_bound_of_function_estimate a2 (GaloisTorusUnits.localization_statement_of_count_bound w)))
  have k := PureShimura2.LatticeModel.X.codeBit_closed ty nat hgZero2 fb w
  have hAutAux := OrbitResults.twisted_torsion_assembly k aut lb re normalizedDeviationSum
  have r := OrbitResults.mem_roots_map_of_eval_eq_zero k aut size2 intervalProjection2 ta hAutAux
  have c := ChartSaturation.conclusion_of_hypotheses w estimate_inputs o toSubmodule2 firstErrorBound complexMatrixEmbedding cn nb sp ta
  have hAutConstruction := ChartSaturation.chart_saturation_assembled w estimate_inputs o toSubmodule2 firstErrorBound complexMatrixEmbedding cn nb sp (GaloisTorusUnits.eq_of_comap_eq2 aut) (FiniteGrowthAlgebra.estimates_of_frobenius_lift w) c (OrbitResults.graded_forms_assembly k aut hAlgebra2 co hkLe3 toSubmodule2 firstErrorBound estimate_inputs hSubmoduleAux cn nb torusElement2 hAutAux c) hAlgebra2 co hkLe3
  have h := basisThreePointLimit ty complexMatrixEmbedding
  have t := over_maps_modP_etale_of_inputs nb sp
  have hExpansionAux := quasiperiodic_lift_properties_of_inputs w o hSubmoduleAux quarterMin complexMatrixEmbedding hOrderAux (main_statement_of_components w o h complexMatrixEmbedding fb cn AdicChartLifts.uniformization_comparison r) r DualNumberAndFrobeniusLifts.hClosed4 t uniformization_holds
  have ge := centralizerSet.weightedMaximum_holds w rel sr quarterMin estimate_inputs e2 hSubmoduleAux o (AuxiliaryHypothesis.gauss_lemma2 toSubmodule2 ex estimate_inputs e2) ty nat hgZero2 fb orbitInput2 delta5 complexMatrixEmbedding gp AdicChartLifts.uniformization_comparison AdicChartLifts.exp_factorization_assembly (DualNumberAndFrobeniusLifts.compatible_family_of_fiber_data w) r hAutConstruction
  have on := On2.one2 w estimate_inputs complexMatrixEmbedding gp cn (FiniteGrowthAlgebra.estimates_of_bounded_fibers w) (of_forall_large_prime fun _ _ _ _ e _ _ => e.approxData.up) nb r hAutConstruction hExpansionAux ge (hNAux hExpansionAux) (DualNumberAndFrobeniusLifts.intervalGrading w ty nat hgZero2 hFinMod r hExpansionAux (hNAux hExpansionAux))
  have ch := chartExtension_of_components w toSubmodule2 hOrderAux DualNumberAndFrobeniusLifts.hClosed4 hExpansionAux t
  have g := ChartAmalgamation.reg2 w sr EtaleLifting.levelSubgroupEtaleReduction_holds toSubmodule2 ex quarterMin estimate_inputs hSubmoduleAux o (AuxiliaryHypothesis.evalRight quarterMin estimate_inputs e2 hSubmoduleAux) hFlatRep (ramanujanIdentities.bounded_chart_data_of_lifting toSubmodule2 sr w) complexMatrixEmbedding hOrderAux h cn (AdicChartLifts.adic_lift_theorem w sr orbitInput2 hFinal24) DualNumberAndFrobeniusLifts.hClosed4 hExpansionAux ge
    (slotDegree w o hExpansionAux on) (sector_and_auxiliary_inputs firstErrorBound) ch
  have st := centralizerSet.centralizer_bound_assembly w rel firstErrorBound cl quarterMin estimate_inputs hSubmoduleAux un fb complexMatrixEmbedding hOrderAux cn (FiniteGrowthAlgebra.estimates_of_bounded_fibers w) (localShiftPoint w) nb r hExpansionAux on (sector_and_auxiliary_inputs firstErrorBound) g
  have pr := adjusted_implies_pair_consistency w toSubmodule2 firstErrorBound cl quarterMin estimate_inputs r nb
  have hToJ := toj w estimate_inputs hSubmoduleAux un nb h
  have hRelationAux := wittVariables w o hSubmoduleAux quarterMin (hLt2 rel) hOrderAux pr hToJ st (slotDegree w o hExpansionAux on)
  ⟨energy w hOrderAux DualNumberAndFrobeniusLifts.hClosed4 (exists_lift9 w hSubmoduleAux un ramanujanIdentities.exists_laurent_lift fb AdicChartLifts.uniformization_comparison AdicChartLifts.exp_factorization_assembly (localShiftPoint w) selectByKeyOrder complexMatrixEmbedding (hLt2 rel) hOrderAux hToJ g ch hExpansionAux hRelationAux (sector_and_auxiliary_inputs firstErrorBound)) hRelationAux
    (power_series_congruence_lift_of_inputs w toSubmodule2 hSubmoduleAux sr delta5 AdicChartLifts.preserves_pairing_of_additivity complexMatrixEmbedding (hLt2 rel) hOrderAux pr hToJ st hExpansionAux), congruence_transfer_of_inputs w toSubmodule2 firstErrorBound cl quarterMin r t uniformization_holds⟩

end PureShimura2.FrobeniusChartsAndTransfer
