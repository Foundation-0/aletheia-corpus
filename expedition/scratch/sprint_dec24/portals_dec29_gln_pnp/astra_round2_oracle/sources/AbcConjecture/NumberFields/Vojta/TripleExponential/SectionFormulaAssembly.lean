import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets
import AbcConjecture.NumberFields.OneSidedEstimates.Main
import AbcConjecture.NumberFields.Elimination.Bounds

namespace AbcNumberFields.V.Four
open AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate

def CalcOPowerOf : Prop := Sharp.ShapesBelow Calc (OneSided.calcBound OneSided.linearBound) → CalcOOf integralCoordDegreeBound →
  Leaf CalcOPower
def EliminationPowerOf : Prop := Taylor.ClearRing → Elimination.Elim → ∀ a G G', Step a G G' → EliminationPower a G'

def level (a i : ℕ) : ℕ → ℕ := (fair a)^[9 ^ i]

variable {a i j : ℕ}

theorem step_of_le (laws : PolyDominatingIterateLaws) {G : ℕ → ℕ} (h : ∀ b, level a (i + 1) b ≤ G b) : Step a (level a i) G :=
  ((laws a).2.2 _ (laws a).1).2.2.2 i G h

theorem step_level (laws : PolyDominatingIterateLaws) (h : i < j := by norm_num) : Step a (level a i) (level a j) :=
  step_of_le laws fun b => ((laws a).2.2 _ (laws a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

structure FormulaStages : Prop where
  laws : PolyDominatingIterateLaws
  growth : PolyDominatingIterateGrowth
  leaves : PolynomialLeaves
  calculus : CalcOPowerOf
  wide : WidePowerOf
  stages : StagesPowerOf
  master : MasterPowerOf
  rational : RationalPowerOf
  root : RootJetsPowerOf
  trace : TraceImplicitOf
  descends : ImplicitDescendsOf
  cover : CoverPowerOf
  eliminate : EliminationPowerOf
  coordinates : JetCoordinatesOf
  vanishing : GenericVanishing
  components : Components
  one : OneSectionOf
  norm : JetNormOf
  taylor : SectionTaylorOf
  family : MonomialFamilyOf
  monomialCover : Leaf MonomialCover
  formula : MonomialFormulaOf

theorem monomialFormula_of (s : FormulaStages)
    (calculus : Sharp.ShapesBelow Calc (OneSided.calcBound OneSided.linearBound)) (pass : CalcOOf integralCoordDegreeBound)
    (clear : Taylor.ClearRing) (elim : Elimination.Elim) (lifts : ConclusionAtLifts) (sizes : Types.LocalSizes) (a : ℕ) :
    From (level a 7) (MonomialFormula a) := by
  have up : ∀ i j, i < j → Step a (level a i) (level a j) := fun _ _ h => step_level s.laws h
  have leaf : ∀ {P}, Leaf P → ∀ j, P (level a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have grow : ∀ b Q, level a 2 (b + Q) ≤ (Q + 2) ^ level a 2 b := fun b Q => by
    have := s.growth a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have wi := s.wide a _ _ (up 1 2 (by norm_num)) (leaf (s.calculus calculus pass) 0)
  have st := s.stages a _ _ (up 2 3 (by norm_num)) grow wi (leaf s.leaves.algebra 1) (leaf s.leaves.short 1)
    (leaf s.leaves.special 1)
  have ma := s.master a _ _ (up 3 4 (by norm_num)) (leaf s.leaves.killable 2) (leaf s.leaves.special 2) st
  have ra := s.rational a _ _ (up 4 5 (by norm_num)) ma (leaf s.leaves.merge 3) (leaf s.leaves.system 3)
    (leaf s.leaves.input 3) (leaf s.leaves.special 3) (leaf s.leaves.height 3)
  have ro := s.root a _ _ (up 0 1 (by norm_num))
  have de := s.descends a _ _ (up 2 5 (by norm_num)) (s.trace a _ _ (up 1 2 (by norm_num)) ro)
  have pr := s.cover lifts a _ _ (up 5 6 (by norm_num)) (leaf s.leaves.weights 4) (leaf s.leaves.base 4) de ra
  have fa := s.family (s.one s.components s.vanishing) a _ _ (up 3 6 (by norm_num))
    (s.coordinates a _ _ (up 1 3 (by norm_num)) ro)
    (s.norm a _ _ (up 2 3 (by norm_num)) (s.coordinates a _ _ (up 1 2 (by norm_num)) ro))
    (s.taylor clear a _ _ (up 1 3 (by norm_num)) (leaf s.leaves.deform 0))
    (s.eliminate clear elim a _ _ (up 0 3 (by norm_num)))
  exact fun _ h => s.formula sizes a _ _ (step_of_le s.laws h) fa (leaf s.monomialCover 5) pr

theorem tensorSection_of (initial : InitialForm) (linear : LinearLaws) (triangular : Triangular)
    (deform : EtaleDeformationOf) (slides : GenericSlidesOf) (invariance : InvarianceOf) (order : NormalOrderOf)
    (chart : ChartCoefficientOf) (tensor : TensorSectionOf) : GenericSlides ∧ TensorSection :=
  ⟨slides (deform linear),
    tensor (invariance linear initial) (order linear initial (deform linear)) triangular (chart linear initial)⟩

end AbcNumberFields.V.Four
