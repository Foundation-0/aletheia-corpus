import ZilberPink.Modular.ConvergentSeries.Main
import ZilberPink.Modular.ConvergentSeries.WeightedSeries
import ZilberPink.Modular.ConvergentSeries.Truncation
import ZilberPink.Modular.ConvergentSeries.Slices
import ZilberPink.Modular.ConvergentSeries.WeierstrassDivision
import ZilberPink.Modular.ConvergentSeries.Noetherian
import ZilberPink.Modular.ConvergentSeries.NormalForm
import ZilberPink.Modular.ConvergentSeries.ConstantRank
import ZilberPink.Modular.ConvergentSeries.Lemmas
import ZilberPink.Modular.Tower.Pigeonhole
import ZilberPink.Modular.Tower.Closure
import ZilberPink.Modular.Tower.Relations
import ZilberPink.Modular.Tower.IdealGerms
import ZilberPink.Modular.Tower.InductionStep
import ZilberPink.Modular.Tower.Graph
import ZilberPink.Modular.Tower.Determinant
import ZilberPink.Modular.Tower.SuperpolynomialDecay
import ZilberPink.Modular.Tower.Main
import ZilberPink.Modular.PointCounting.DivisorBound
import ZilberPink.Modular.PointCounting.MaximalCounterexample
import ZilberPink.Modular.PointCounting.LowerDescent
import ZilberPink.Modular.PointCounting.TowerApplications
import ZilberPink.Modular.PointCounting.ExponentialCompositions
import ZilberPink.Modular.PointCounting.Cells
import ZilberPink.Modular.PointCounting.Arcs
import ZilberPink.Modular.Tower.Norm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Final

theorem towerConstruction_holds : ZilberPinkModular.F.TowerConstruction := by
  have b1a := ZilberPinkModular.B.WeightedPowerSeries.B1a_holds
  have b1b := ZilberPinkModular.B.WeightedPowerSeries.B1b_holds
  have b1c := ZilberPinkModular.B.WeightedPowerSeries.B1c_holds
  have b1d := ZilberPinkModular.B.WeightedPowerSeries.B1d_holds
  have b2a := ZilberPinkModular.B.WeightedPowerSeries.B2a_holds
  have b2' := ZilberPinkModular.B.WeightedPowerSeries.B2'_holds
  have b2'b := ZilberPinkModular.B.WeightedPowerSeries.convergentSeriesIdentity_holds
  have b3a := ZilberPinkModular.B.B3Truncation.B3a_holds
  have b3b := ZilberPinkModular.B.B3Truncation.B3b_holds
  have b3c := ZilberPinkModular.B.B3Truncation.B3c_holds
  have b3d := ZilberPinkModular.B.PowerSeriesSlices.B3d_holds
  have b4 := ZilberPinkModular.B.PowerSeriesDivision.convergent_series_division
  have b5a := ZilberPinkModular.B.PowerSeriesDivision.weights_admissible_for_division
  have b5b := ZilberPinkModular.B.PowerSeriesDivision.weierstrass_division_series
  have b6a := ZilberPinkModular.B.ConvergentSeriesNoetherian.B6a_of b1a b1b b1c b4
  have b6b := ZilberPinkModular.B.ConvergentSeriesNoetherian.B6b_of b1a b1b b1c b4
  have b7 := ZilberPinkModular.B.ConvergentSeriesNoetherian.B7_of b1a b1b b1c b3b b6a b6b
  have b8 := ZilberPinkModular.B.convergent_series_normal_form
  have crc := ZilberPinkModular.B.ConstantRank.constant_rank_arc
  have com := ZilberPinkModular.B.Common.commonPrimesBound_holds
  obtain ⟨wdiv, prep, tay, crf, -⟩ := ZilberPinkModular.B.main_implication_holds b1a b1b b1c b1d b2a b2' b2'b b3a b3b b3c b3d
    b4 b5a b5b b6a b6b b7 b8 crc com
  have seams : ZilberPinkModular.F.ConvergentSeriesInputs := ⟨wdiv, prep, tay, crf⟩
  have pf := ZilberPinkModular.F.PigeonholeHelpers.pigeonholeFinite_holds
  have pc := ZilberPinkModular.F.PigeonholeHelpers.pigeonholeCover_holds
  have f0a := ZilberPinkModular.F.PigeonholeHelpers.F0a_holds
  have f0b := ZilberPinkModular.F.PigeonholeHelpers.F0b_holds
  have f0c := ZilberPinkModular.F.PigeonholeHelpers.F0c_holds
  have f0d := ZilberPinkModular.F.PigeonholeHelpers.F0d_holds
  have f0e := ZilberPinkModular.F.PigeonholeHelpers.F0e_holds
  have f0f := ZilberPinkModular.F.PigeonholeHelpers.F0f_holds
  have f0g := ZilberPinkModular.F.PigeonholeHelpers.F0g_holds
  have f0h := ZilberPinkModular.F.PigeonholeHelpers.F0h_holds
  have f0h' := ZilberPinkModular.F.PigeonholeHelpers.divideParametersRefinement_holds
  have f1a := ZilberPinkModular.F.F1Closure.F1a_holds
  have f1b := ZilberPinkModular.F.F1Closure.F1b_holds
  have f1c := ZilberPinkModular.F.F1Closure.F1c_holds
  have f1d := ZilberPinkModular.F.F1Closure.F1d_holds
  have f1e := ZilberPinkModular.F.F1Closure.F1e_holds
  have f1f := ZilberPinkModular.F.f1f_holds
  have f2 := ZilberPinkModular.F.F2_holds
  have f4s := ZilberPinkModular.F.F4Int.F4span_of wdiv
  have f4i := ZilberPinkModular.F.F4Int.towerGermIntegrality_of_weierstrassDivision wdiv
  have norm : ZilberPinkModular.F.TowerNormStatement := ZilberPinkModular.F.towerNormStatement_of f2 f0a f0e f0h' pf
  have adv := ZilberPinkModular.F.TowerExtension.towerExtensionImplication_holds f2 f4s f4i norm seams
  have ga := ZilberPinkModular.F.towerZeroSetContainsGraph_holds
  have gb := ZilberPinkModular.F.derivationOfLinearMem_holds
  have l2 := ZilberPinkModular.F.L2Det.L2_of f4s
  have l3a := ZilberPinkModular.F.L3End.L3a_of f4i
  have l3b := ZilberPinkModular.F.L3End.L3b_of f4i
  have tower := ZilberPinkModular.F.main_implication_holds seams pf pc f0a f0b f0c f0d f0e f0f f0g f0h
    f1a f1b f1c f1d f1e f1f adv ga gb l2 l3a l3b
  exact tower

end ZilberPinkModular.Final
