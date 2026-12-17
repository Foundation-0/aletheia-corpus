/- Reading edition
Combines a long list of structural, Frobenius, group-theoretic, and frame inputs to prove
both the uniform good hash statement and the adjusted degree transfer statement.
-/

import P.PureShimura.T.TopLevelAssembly
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.ChartDataFromLiftingInputs
import P.PureShimura.W.WittPairStatementFromCountBound
import P.PureShimura.I.InitialStructureFrobeniusCriterion
import P.PureShimura.L.LaurentIntegralityExtensionProof
import P.PureShimura.P.PowerSeriesLiftOfApproximations
import P.PureShimura.E.EstimatesFromLatticeModel
import P.PureShimura.W.WittPairMainAssembly
import P.PureShimura.F.FullGoodRingBoundAndEstimates
import P.PureShimura.C.ChartCoverStatementWithUnitConstant
import P.PureShimura.F.FullInputAssemblyTheorem
import P.PureShimura.C.CoreHypothesisAssembly
import P.PureShimura.F.FrobeniusTwistCosetProof
import P.PureShimura.P.PowerOfTwoConstraintAssembly
import P.PureShimura.T.TwistedTorsionFiberAssembly
import P.PureShimura.L.LiftedChartUniformization
import P.PureShimura.T.TaggedIndexTranslationAndCharacterization
import P.PureShimura.A.AdjustedLiftExtensionAndGoodHash
import P.PureShimura.H.HenselLiftingAssembly
import P.PureShimura.A.AdmissibleChartLiftRigidity
import P.PureShimura.L.LevelledStatementLifts
import P.PureShimura.A.AdjustedDegreeRigidityProof
import P.PureShimura.H.HeckeTransferCompatibilityProof
import P.PureShimura.F.FiniteRepresentativesForApproximations
import P.PureShimura.C.CombinedStatementAssembly
import P.PureShimura.Q.QuasiperiodicFromTaggedIndexProof
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
namespace PureShimura2.FrobeniusChartsAndTransfer
open LatticeModel
theorem good_hash_and_adjusted_transfer (w : boundedFiberWitnesses) (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (orbitInput2 : FrobeniusDeformationUnique) (delta5 : DerivationCompatibility2) (sr : PowerSeriesLiftProperties) (selectByKeyOrder : FrobeniusPairIterationProperties) (hFlatRep : LiftDataExists) (hFinal24 : GradedFamilyLiftExists)
    (complexMatrixEmbedding : LiftAdmissibleAndUnique) (gp : GroupStructureAndHeckeTori) (hOrderAux : BaseChangeInvariance) (hFinMod : PeriodCoordinatesSatisfyDomain) (co : EffectiveTorusFromUnipotents) (hkLe3 : EffectiveAutomorphismFiniteIndex) (normalizedDeviationSum : hasTranslationInvariantSize.etaleUnitMinorLifting) (rel : FiniteGrowthAlgebra.chevalleyRelationsStatement) (aut : FiniteGrowthAlgebra.automorphismDecompStatement) (size2 : FiniteGrowthAlgebra.langLemmaStatement)
    (lb : FiniteGrowthAlgebra.boundedDenominatorStatement) (re : FiniteGrowthAlgebra.henselLiftingStatement) (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (a2 : Siegel2.F.GaloisTransitivity) (intervalProjection2 : EtaleFrameExists) (torusElement2 : WeightProjectorWitnesses) : GoodHashUniform ∧ AdjustedDegreeOverTransfer :=
  have e2 := unique_theta_lift toSubmodule2 estimate_inputs
  have hSubmoduleAux := lifting_implies toSubmodule2
  have o := hPt toSubmodule2 estimate_inputs
  have un := ramanujanIdentities.exists_poly_derivation_extends toSubmodule2 ex
  have cl := AuxiliaryHypothesis.extended_group_law_consequences toSubmodule2
  have cn := AdicChartLifts.initial_structure_frobenius_criterion toSubmodule2 hSubmoduleAux
  have nb := N.universal_chart_lift_data w toSubmodule2 quarterMin firstErrorBound estimate_inputs e2 hSubmoduleAux (GaloisTorusUnits.level_two_consequence aut) cn (GaloisTorusUnits.assemble_core_statement aut size2 ex toSubmodule2 quarterMin cn estimate_inputs hSubmoduleAux fb)
  have sp := N.hecke_transfer_compatibility w quarterMin estimate_inputs hSubmoduleAux
  have hNAux := N.quasiperiodic_lift_from_tagged_index w quarterMin estimate_inputs e2 hSubmoduleAux hFinMod
  have ta := GaloisTorusUnits.combined_statement_holds2 w coordDiff.term_model_exists (GaloisTorusUnits.norm2 w coordDiff.term_model_exists (GaloisTorusUnits.rational_matrix_statement_of_galois a2) (GaloisTorusUnits.auxiliary_bound_of_function_estimate a2 (GaloisTorusUnits.localization_statement_of_count_bound w)))
  have k := PureShimura2.LatticeModel.X.core_structure_of_uniqueness ty nat hgZero2 fb w
  have hAutAux := OrbitResults.levelled_statement_with_regularity k aut lb re normalizedDeviationSum
  have r := OrbitResults.levelled_statement_with_definability k aut size2 intervalProjection2 ta hAutAux
  have c := ChartSaturation.saturation_statement_of_inputs w estimate_inputs o toSubmodule2 firstErrorBound complexMatrixEmbedding cn nb sp ta
  have hStepBound := ChartSaturation.main_statement_of_all_inputs w estimate_inputs o toSubmodule2 firstErrorBound complexMatrixEmbedding cn nb sp (GaloisTorusUnits.level_two_consequence aut) (FiniteGrowthAlgebra.estimates_from_lattice_model w) c (OrbitResults.twisted_fiber_levelled_of_saturation k aut hAlgebra2 co hkLe3 toSubmodule2 firstErrorBound estimate_inputs hSubmoduleAux cn nb torusElement2 hAutAux c) hAlgebra2 co hkLe3
  have h := unit_minor_independent_of_lift ty complexMatrixEmbedding
  have t := over_maps_etale nb sp
  have hExpansion := quasiperiodic_lift_properties w o hSubmoduleAux quarterMin complexMatrixEmbedding hOrderAux (quasiperiodic_centralizer_unit w o h complexMatrixEmbedding fb cn AdicChartLifts.lift_comparison_all_charts r) r DualNumberAndFrobeniusLifts.chart_cover_uniform_of_large_primes t admissible_family_condition
  have ge := centralizerSet.main_statement_holds3 w rel sr quarterMin estimate_inputs e2 hSubmoduleAux o (AuxiliaryHypothesis.gauss_lemma2 toSubmodule2 ex estimate_inputs e2) ty nat hgZero2 fb orbitInput2 delta5 complexMatrixEmbedding gp AdicChartLifts.lift_comparison_all_charts AdicChartLifts.lifted_chart_comparison (DualNumberAndFrobeniusLifts.witt_pair_statement_of_count_bound w) r hStepBound
  have on := On2.tagged_index_characterization_of_axioms w estimate_inputs complexMatrixEmbedding gp cn (FiniteGrowthAlgebra.estimates_of_bounded_fibers_model w) (fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ => e.approxData.up⟩) nb r hStepBound hExpansion ge (hNAux hExpansion) (DualNumberAndFrobeniusLifts.witt_pair_main_of_inputs w ty nat hgZero2 hFinMod r hExpansion (hNAux hExpansion))
  have ch := laurent_integrality_extends w toSubmodule2 hOrderAux DualNumberAndFrobeniusLifts.chart_cover_uniform_of_large_primes hExpansion t
  have g := ChartAmalgamation.hensel_lifting_of_axioms w sr EtaleLifting.levelSubgroupEtaleReduction_holds toSubmodule2 ex quarterMin estimate_inputs hSubmoduleAux o (AuxiliaryHypothesis.evalRight quarterMin estimate_inputs e2 hSubmoduleAux) hFlatRep (ramanujanIdentities.chart_data_of_lifting_inputs toSubmodule2 sr w) complexMatrixEmbedding hOrderAux h cn (AdicChartLifts.power_of_two_constraints_hold w sr orbitInput2 hFinal24) DualNumberAndFrobeniusLifts.chart_cover_uniform_of_large_primes hExpansion ge
    (lift_difference_adjusted w o hExpansion on) (adjusted_degree_rigidity firstErrorBound) ch
  have st := centralizerSet.target_statement_holds w rel firstErrorBound cl quarterMin estimate_inputs hSubmoduleAux un fb complexMatrixEmbedding hOrderAux cn (FiniteGrowthAlgebra.estimates_of_bounded_fibers_model w) (frobenius_twist_in_coset_set w) nb r hExpansion on (adjusted_degree_rigidity firstErrorBound) g
  have pr := adjusted_implies_pair_consistency2 w toSubmodule2 firstErrorBound cl quarterMin estimate_inputs r nb
  have hReduce := frobenius_lift_chart_exists w estimate_inputs hSubmoduleAux un nb h
  have hStepRes := adjusted_degree_quotient w o hSubmoduleAux quarterMin (group_points_are_automorphisms rel) hOrderAux pr hReduce st (lift_difference_adjusted w o hExpansion on)
  ⟨good_hash_uniform w hOrderAux DualNumberAndFrobeniusLifts.chart_cover_uniform_of_large_primes (adjusted_lift_extension w hSubmoduleAux un ramanujanIdentities.exists_laurent_lift fb AdicChartLifts.lift_comparison_all_charts AdicChartLifts.lifted_chart_comparison (frobenius_twist_in_coset_set w) selectByKeyOrder complexMatrixEmbedding (group_points_are_automorphisms rel) hOrderAux hReduce g ch hExpansion hStepRes (adjusted_degree_rigidity firstErrorBound)) hStepRes
    (adjusted_degree_power_series_lift w toSubmodule2 hSubmoduleAux sr delta5 AdicChartLifts.chart_lift_rigidity complexMatrixEmbedding (group_points_are_automorphisms rel) hOrderAux pr hReduce st hExpansion), adjusted_degree_over_transfer2 w toSubmodule2 firstErrorBound cl quarterMin r t admissible_family_condition⟩
end PureShimura2.FrobeniusChartsAndTransfer
