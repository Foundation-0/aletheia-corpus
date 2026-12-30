import AbcConjecture.NumberFields.RelativeDiscriminant.Calculus
import AbcConjecture.NumberFields.RelativeDiscriminant.Descent
import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.Main
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.SectionsAtPrime
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.RootJets
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.TraceForm
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.NonIsobaricElimination
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.SubstitutionBounds
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.IterateGrowth
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.SectionDescent
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.DegreeOneSystems
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.WittDeformation
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.ProductRetractions
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.TrivialCoverSize
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.WeightPowerSums
import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula.QuotientHeight
import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.JetCoordinates
import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.GenericVanishing
import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.Components
import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.SingleSection
import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.JetNorm
import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.SectionTaylorCoefficients
import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.MonomialFamily
import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula.MonomialCover
import AbcConjecture.NumberFields.Vojta.AlgebraicLemmas
import AbcConjecture.NumberFields.Vojta.Effective.Polynomials.PolynomialSize
import AbcConjecture.NumberFields.TorusDescent.ChartSections
import AbcConjecture.NumberFields.TorusDescent.Pivots
import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.CuttingFreeCoordinate
import AbcConjecture.NumberFields.HeightInequalities.CurveHeights.BalancedDenominator
import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.Main
import AbcConjecture.NumberFields.HeightInequalities.Towers.TorusInequality.PowerSeriesRoot
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.SymbolSizes
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.CriticalBound
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.CompanionRoots
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.PowerSeriesSplitting
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.BoundStep
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.LogarithmicDerivativeCongruence
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.CongruenceStep
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.CriticalPoint
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.FactorialMonotone
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.NearestCriticalPoint
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.TameStep
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.TaylorJet
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.TwoLargestTerms
import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots.UnitRoot
import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.RelativeLift
import AbcConjecture.NumberFields.Vojta.PolynomialModel.FreeCoordinates
import AbcConjecture.NumberFields.Vojta.PolynomialModel.CoverSpecialisation
import AbcConjecture.NumberFields.Vojta.Taylor.ClearDenominator
import AbcConjecture.NumberFields.Vojta.PlaceClasses.LocalSizes
import AbcConjecture.NumberFields.Vojta.Cover.JetSpans
import AbcConjecture.NumberFields.Elimination.Main
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.DiscriminantErrorTerm
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.InverseApproximation
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.Uniformiser
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.ArchimedeanScale
import AbcConjecture.NumberFields.HeightInequalities.AlgebraicPoints.ProductFormula.ConclusionOnCover

namespace AbcNumberFields.Relative
open AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.Extra AbcNumberFields.Extra.Towers AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta

structure TorusInequalitySteps : Prop where
  choice : ChartChoiceOf
  model : ChartModelOf
  gate : TorusInequalityOf
  torus : TorusOf

structure SymbolStages : Prop where
  congruence : RootCongruenceOf
  arcs : ArcRootsOf
  bounds : SlopeBoundsOf
  minor : SlopeMinorOf
  places : PlacesOver
  ramification : RamificationSum
  cusps : CuspSum
  row : RowBoundOf
  gain : SlopeGainOf
  symbols : SymbolsOf

structure DescentStages : Prop where
  tangent : TangentBasis
  arc : EtaleArc
  next : NextStateOf
  zero : ZeroStateOf
  relation : ArcsOrRelationOf
  system : StateSystem
  height : CoefficientHeight
  mono : GainMono
  step : StepDownOf
  descent : DescentOf
  bounds : TowerBounds

theorem monomialFormula_of_stages (s : FormulaStages) (a : ℕ) : From (level a 7) (MonomialFormula a) := by
  have up : ∀ i j, i < j → Step a (level a i) (level a j) := fun _ _ h => step_level polyDominatingIterateLaws₂ h
  have clear := Taylor.clearRingOf rational_retraction_taylor_denominators
  have root := rootJetsPowerOf_holds a _ _ (up 0 1 (by norm_num))
  exact monomialFormula_of s calculusBelow scaleLossLaws (cancelPlaceOf idealCovering)
    (CurveHeights.balancedDenominatorOfElement balancedElement) VojtaExplicitBounds.conclusionAtLifts Types.localSizes polyDominatingIterateLaws₂
    polyDominatingIterateGrowth_holds PolynomialLeaves.height_holds PolynomialLeaves.special_holds PolynomialLeaves.killable_holds
    PolynomialLeaves.system_holds PolynomialLeaves.input_holds PolynomialLeaves.weights_holds PolynomialLeaves.base_holds
    monomialCover_holds
    (implicitDescendsOf_holds a _ _ (up 2 5 (by norm_num)) (traceImplicitOf_holds a _ _ (up 1 2 (by norm_num)) root))
    (monomialFamilyOf_holds (oneSectionOf_holds components_holds genericVanishing_holds) a _ _ (up 3 6 (by norm_num))
      (jetCoordinatesOf_holds a _ _ (up 1 3 (by norm_num)) root)
      (jetNormOf_holds a _ _ (up 2 3 (by norm_num)) (jetCoordinatesOf_holds a _ _ (up 1 2 (by norm_num)) root))
      (sectionTaylorOf_holds clear a _ _ (up 1 3 (by norm_num))
        (PolynomialLeaves.deform_holds a _ _ (up 0 1 (by norm_num))))
      (eliminationPowerOf_holds clear Elimination.elim a _ _ (up 0 3 (by norm_num))))

theorem torusInequality_level_eight_of_steps (f : FormulaStages) (s : TorusInequalitySteps) (a : ℕ) : TorusInequality a (level a 8) :=
  s.gate scaleLossLaws polyDominatingIterateLaws₂ (s.choice (uniformiserOf idealCovering) (archimedeanScaleOf balancedElement))
    (TorusTowers.chartSectionsOf Cover.spanLaws TorusTowers.pivotColumns torusAuxiliary genericSlides tensorSection) a _ _
    (step_level (i := 7) polyDominatingIterateLaws₂)
    (s.model boundedLaws polyDominatingIterateLaws₂ a _ _ (step_level (i := 4) polyDominatingIterateLaws₂)
      (modelAtPoint_of (Fibre.fibreStages polyDominatingIterateLaws₂) a EffSharp.Adjunction.relativeLift FrameModel.freeCoordinates
        FrameModel.coverSpecialises _ fun _ => le_rfl))
    (monomialFormula_of_stages f a _ fun _ => le_rfl)

open TorusTowers Towers.Symbols in
theorem symbols_of (s : SymbolStages) : Symbols :=
  have split := symbolsSplitOf seriesRoot companionRoots
  have roots := rootDerivativeOf taylorJet unitRoot nearestCritical criticalPointOf factorialMono twoTerms congJet
    boundStepOf tameStepOf congStepOf companionRoots split criticalBound
  have arcs := s.arcs symbolSizes split
  have bounds := s.bounds symbolSizes arcs roots.1 roots.2 (s.congruence companionRoots split criticalBound)
  s.symbols symbolSizes (s.gain bounds (s.minor arcs) s.places s.cusps (s.row bounds s.ramification))

theorem RelativeAt.mono {r n C E C' E' : ℕ} (h : RelativeAt r n C E) (hC : C ≤ C') (hE : E ≤ E') :
    RelativeAt r n C' E' := fun k F _ _ _ _ _ hr x h₀ h₁ => by
  have low := (Two.levelLaws E' k).2.2.2.1 C E hE
  have high := (Two.levelLaws E' k).2.1 C C' hC
  have := h k F hr x h₀ h₁
  unfold Two.level logRootDisc at low high
  linarith

theorem relative_of (f : FormulaStages) (g : TorusInequalitySteps) (y : SymbolStages) (s : DescentStages) :
    (∀ r n, RelativeAt r n (relativeFactor r n) (relativeExp r n)) ∧ AbcRelative :=
  have fibre := Fibre.fibreStages polyDominatingIterateLaws₂
  have main := s.descent scaleLossLaws (s.next Descent.cut)
    (fun d => s.zero d _ _ (step_level (i := 2) polyDominatingIterateLaws₂) (leaf_level fibre d fibre.root 1) (etaleParameters_of fibre d 0))
    s.height (s.step scaleLossLaws polyDominatingIterateLaws₂ s.tangent
      (fun d => s.relation s.arc d _ _ (step_level (i := 2) polyDominatingIterateLaws₂) (leaf_level fibre d fibre.height 1)
        (etaleParameters_of fibre d 0))
      s.system s.height s.mono (symbols_of y) (g.torus scaleLossLaws polyDominatingIterateLaws₂ (torusInequality_level_eight_of_steps f g)))
  ⟨main, fun r n => (main r n).mono (s.bounds polyDominatingIterateLaws₂ r n).1 (s.bounds polyDominatingIterateLaws₂ r n).2⟩

end AbcNumberFields.Relative
