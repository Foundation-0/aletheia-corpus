import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormulaAssembly
import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
import AbcConjecture.NumberFields.Vojta.TripleExponential.Descent

namespace AbcNumberFields.V.Four
open AbcNumberFields.V.EffectiveHeightInequalities

structure FibreStages : Prop where
  laws : PolyDominatingIterateLaws
  height : Leaf QuotHeight
  root : Leaf Lang.RootHeight
  kernel : Leaf KernelMinor
  inverse : Leaf InverseInRoot
  parameters : EtaleParametersOf
  factor : FactorHeightOf
  generator : GeneratorOf
  model : ModelAtPointOf

structure NormalStages : Prop where
  linear : Chevalley.LinearNormalisation
  relation : Chevalley.RelationDegree
  zeros : Chevalley.NullstellensatzOf
  rank : Chevalley.RankConditionsOf
  small : Chevalley.SmallSolutionOf
  transfer : Chevalley.TransferOf
  degree : IntegralDegreeOf
  witness : GenericWitnessOf
  systems : SystemsOf
  traces : RationalWitness
  sheet : ComponentAtPointOf
  fields : NormalFieldsOf

structure DescentStages : Prop where
  tangent : Leaf TangentQuot
  next : NextLocusOf
  isolated : IsolatedHeightOf
  violator : TorusViolatorOf
  gain : GainOfFramesOf
  torus : IntoTorus
  numbers : TowerNumbers
  frames : FramesRatOf
  terms : IntTermsOf

variable (s : FibreStages) (a : ℕ)
include s

theorem leaf_level {P : (ℕ → ℕ) → Prop} (h : Leaf P) (j : ℕ) : P (level a (j + 1)) :=
  h a _ _ (step_level s.laws j.succ_pos)

theorem etaleParameters_of (j : ℕ) : EtaleParameters a (level a (j + 2)) :=
  s.parameters a _ _ (step_level (i := 1) s.laws (by omega)) (leaf_level s a s.kernel 0)

theorem generator_of : Generator a (level a 3) :=
  s.generator a _ _ (step_level (i := 2) s.laws) (leaf_level s a s.height 1) (etaleParameters_of s a 0)
    (s.factor a _ _ (step_level (i := 1) s.laws) (leaf_level s a s.root 0) (leaf_level s a s.height 0))

theorem modelAtPoint_of (lift : EffSharp.Adjunction.RelativeLift) (free : FrameModel.FreeCoordinates)
    (covers : FrameModel.CoverSpecialises) : From (level a 4) (ModelAtPoint a) := fun _ h =>
  s.model lift free covers a _ _ (step_of_le s.laws h) (leaf_level s a s.height 2) (etaleParameters_of s a 1)
    (generator_of s a) (leaf_level s a s.inverse 2)

theorem normalFields_of (t : NormalStages) (lift : EffSharp.Adjunction.RelativeLift) (minpoly : Size.MinpolyDegree)
    (place : Bertini.LogPlace) (duals : Bertini.DualDerivations) (ext : Bertini.DerivationExt) :
    NormalFields a (level a 9) fun g => 2 ^ level a 9 g :=
  have rank := t.rank (t.zeros t.linear t.relation)
  have systems := t.systems a _ _ (step_level (i := 0) (j := 4) s.laws)
  t.fields (t.transfer rank) (t.small rank) t.traces a _ _ (step_level (i := 4) s.laws)
    (t.sheet lift a _ _ (step_level (i := 3) s.laws) (leaf_level s a s.height 2) (etaleParameters_of s a 1)
      (generator_of s a) (leaf_level s a s.inverse 2))
    (t.witness place duals ext a _ _ (step_level (i := 1) s.laws)
      (t.degree t.linear minpoly a _ _ (step_level (i := 0) s.laws))) systems.1 systems.2

theorem towers_of (u : DescentStages) (cut : Descent.Cut) (primes : Sharp.Limit.PrimePlaces)
    (rankOne : Sharp.End.RankOneDet) (le : Slow.FrameSumLe) (gate : ∀ a, TorusInequality a (level a 9))
    (normal : ∀ a, NormalFields a (level a 9) fun g => 2 ^ level a 9 g) : FramesRatTower ∧ IntTermsTower :=
  have frames := u.frames s.laws le s.height u.tangent (u.gain primes rankOne) u.torus u.numbers fun a =>
    u.violator a (level a 9) (step_level (j := 10) s.laws).1 (normal a) (gate a)
      (u.next cut a _ _ (step_level (i := 0) s.laws))
      (u.isolated a _ _ (step_level (i := 2) s.laws) (leaf_level s a s.root 1) (etaleParameters_of s a 0))
  ⟨frames, u.terms frames⟩

end AbcNumberFields.V.Four
