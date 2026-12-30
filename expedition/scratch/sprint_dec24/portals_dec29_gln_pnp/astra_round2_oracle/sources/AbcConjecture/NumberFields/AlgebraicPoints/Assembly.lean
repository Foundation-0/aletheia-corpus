import AbcConjecture.NumberFields.RelativeDiscriminant.Main
import AbcConjecture.NumberFields.AlgebraicPoints.PairStatements
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.ProductFormula.VojtaInequality
import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.RelativeLift
import AbcConjecture.NumberFields.HeightInequalities.Towers.Descent.DescentRatios
import AbcConjecture.NumberFields.HeightInequalities.Towers.Descent.TangentQuotients
import AbcConjecture.NumberFields.HeightInequalities.Towers.Descent.TowerNumbers
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.NoetherNormalisation
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.EffectiveNullstellensatz
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.RankConditions
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.RelationDegree
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.SmallSolutionOfRank
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Chevalley.GenericTransfer
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.GenericWitness
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.IntegralDegree
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems
import AbcConjecture.NumberFields.Vojta.Bertini.DualDerivations
import AbcConjecture.NumberFields.Vojta.Bertini.DerivationExtensionality
import AbcConjecture.NumberFields.Vojta.Bertini.DiscreteValuation
import AbcConjecture.NumberFields.Vojta.Bertini.Main
import AbcConjecture.NumberFields.Vojta.Bertini.Normalisation
import AbcConjecture.NumberFields.Vojta.Bertini.ValuationRings
import AbcConjecture.NumberFields.Vojta.Bertini.DiscretePole
import AbcConjecture.NumberFields.Vojta.Charts.TruncatedCountingFunction
import AbcConjecture.NumberFields.Vojta.Charts.SumOverPlaces
import AbcConjecture.NumberFields.Vojta.Effective.Polynomials.MinimalPolynomialDegree
import AbcConjecture.NumberFields.Vojta.TripleExponential.Main
import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.GrowthFunctions
import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints
import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints.CoverQuotientBounds
import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints.MorphismHeight
import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints.QuotientCalculus
import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints.PlacesBound
import AbcConjecture.NumberFields.Vojta.TripleExponential.RationalPoints.FunctionFieldPoint
import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.FrameInequality.RankOneDeterminant
import AbcConjecture.NumberFields.Vojta.SmallRelationDescent.FrameSumBound

namespace AbcNumberFields.Points
open AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.Extra AbcNumberFields.Extra.Towers AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta

structure FrameStages : Prop where
  traces : TraceWitnessOf
  sheet : ComponentAtPointOf
  fields : NormalFieldsOf
  next : NextLocusOf
  isolated : IsolatedHeightOf
  initial : InitialLocus
  step : DescentStepOf
  violator : TorusViolatorOf
  gain : GainOfFramesOf
  torus : IntoTorus
  frames : FramesOf

structure PairStages : Prop where
  quot : QuotFramesOf
  gradient : GradientBoundOf
  hypersurface : HypersurfaceOf
  field : FieldFramesOf
  dual : VojtaDualOf
  terms : TermsOf

open Relative in
theorem torusInequality_level_nine (a : ℕ) : Relative.TorusInequality a (level a 9) :=
  torusInequalityOf_of_charts scaleLossLaws polyDominatingIterateLaws₂ (chartChoiceOf (uniformiserOf idealCovering) (archimedeanScaleOf balancedElement))
    (TorusTowers.chartSectionsOf Cover.spanLaws TorusTowers.pivotColumns torusAuxiliary genericSlides tensorSection) a _ _
    (step_level (i := 7) polyDominatingIterateLaws₂)
    (chartModelOf boundedLaws polyDominatingIterateLaws₂ a _ _ (step_level (i := 4) polyDominatingIterateLaws₂)
      (modelAtPoint_of (Fibre.fibreStages polyDominatingIterateLaws₂) a EffSharp.Adjunction.relativeLift FrameModel.freeCoordinates
        FrameModel.coverSpecialises _ fun _ => le_rfl))
    (monomialFormula_of_stages
    ⟨calcPowerOf, fieldLeaves, widePowerOf, stagesPowerOf, masterPowerOf, Parts.rationalPowerOf, coverPowerOf,
      monomialFormulaOf⟩ a _ fun _ => le_rfl)

theorem nullstellensatz : Chevalley.Nullstellensatz :=
  Chevalley.nullstellensatzOf Chevalley.linearNormalisation Chevalley.relationDegree

theorem framesTower_of (t : FrameStages) : FramesTower :=
  have s := Fibre.fibreStages polyDominatingIterateLaws₂
  have rank := Chevalley.rankConditionsOf nullstellensatz
  t.frames scaleLossLaws polyDominatingIterateLaws₂ Slow.frameSumLe s.height Towers.Descent.tangentQuotients (t.gain Sharp.End.rankOneDet)
    t.torus towerNumbers fun a =>
    have systems := systemsOf a _ _ (step_level (i := 0) (j := 4) polyDominatingIterateLaws₂)
    have fair := (step_level (a := a) (i := 9) (j := 10) polyDominatingIterateLaws₂).1
    t.violator scaleLossLaws t.initial Towers.Descent.descentRatios a (level a 9) fair
      (t.step scaleLossLaws a _ fair
        (t.fields scaleLossLaws (Chevalley.transferOf rank) (Normal.Chevalley.smallSolutionOf_rankConditions rank)
          (t.traces (CurveHeights.balancedDenominatorOfElement balancedElement)) a _ _ (step_level (i := 4) polyDominatingIterateLaws₂)
          (t.sheet EffSharp.Adjunction.relativeLift a _ _ (step_level (i := 3) polyDominatingIterateLaws₂) (leaf_level s a s.height 2)
            (etaleParameters_of s a 1) (generator_of s a) (leaf_level s a s.inverse 2)
            (s.factor a _ _ (step_level (i := 1) polyDominatingIterateLaws₂) (leaf_level s a s.root 0) (leaf_level s a s.height 0)))
          (genericWitnessOf (Bertini.logPlaceOf Bertini.dualDerivations Bertini.logDerivIntegral Bertini.normalisation
            Bertini.discretePole) Bertini.dualDerivations Bertini.derivationExt a _ _ (step_level (i := 1) polyDominatingIterateLaws₂)
            (integralDegreeOf Chevalley.linearNormalisation Size.minpolyDegree a _ _ (step_level (i := 0) polyDominatingIterateLaws₂)))
          systems.1 systems.2)
        (torusInequality_level_nine a) (t.next EffectiveHeightInequalities.Descent.cut a _ _ (step_level (i := 0) polyDominatingIterateLaws₂)))
      (t.isolated a _ _ (step_level (i := 2) polyDominatingIterateLaws₂) (leaf_level s a s.root 1) (etaleParameters_of s a 0))

theorem allPointsTower_of (t : PairStages) (frames : FramesTower) : AllPointsTower :=
  have s := Fibre.fibreStages polyDominatingIterateLaws₂
  ⟨VojtaExplicitBounds.vojtaWithOf Bertini.dualExists Bertini.derivationExt _
      (t.dual scaleLossLaws polyDominatingIterateLaws₂ Charts.sumOverPlaces Charts.countOverPlaces leafPairCalculus_holds s.kernel
        s.parameters pairPointOf_holds boundsOfCoverQuotOf_holds t.field t.quot frames),
    t.hypersurface scaleLossLaws polyDominatingIterateLaws₂ leafPlacesBoundWith_holds t.quot t.gradient
      (formsHeightPowerOf_holds nullstellensatz) frames, t.terms scaleLossLaws t.quot frames⟩

end AbcNumberFields.Points
