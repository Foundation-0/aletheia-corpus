import Integration.Core

/-! Use one application of the stabilization theorem. All games in
the exterior and all internal comparisons then refer to this pair. -/
namespace UniversalDet.Integration
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure Forcing TA Boundary
variable {D I J U V X Y K W F G R i j : Z}

open Construction Foundations
variable {Ω : Cardinal.{0}}

def Stable (Ω : Cardinal.{0}) : Prop :=
  ∃ J < Ω.ord,
    (∀ i ≥ J, chain Ω Berkeley.language i = chain Ω Berkeley.language J) ∧
    ∀ x : Z, x ∈ chain Ω Berkeley.language J ↔ ∀ i < Ω.ord, x ∈ chain Ω Berkeley.language i

structure Joint (Ω : Cardinal.{0}) (D K W : Z) : Prop where
  identity : D = (Berkeley.N W).carrier
  fixedPoint : D = Successor.next restoration Berkeley.language D
  stable : Stable Ω
  construction : Global D K W
  countable : (W : Set Z).Countable
  zfc : ModelsZFC W
  exteriorLarge : UnboundedExtendibles W
  determinate : UniversalOD W
  groundGames : AllGroundGames D W
  hod : HOD.Every W
  uniformPairs : Bound.Uniform D W
  ordinalPairs : Bound.AllOrdinalPairs W
  innerCountable : (D : Set Z).Countable
  inner : TA.Application.Inner W D
  zf : ModelsZF D
  dc : DC D
  ta : Weak.Universal D
  ad : Boundary.AD D
  plays : OldPlays D W
  subsets : ∀ X ∈ D, CountableIn W X = CountableIn D X
  tests : TA.Exterior.AllTests W
  approximation : Successor.ApproxInput W Berkeley.N
  comparisons : Core D

theorem joint (v : Vopenka Ω) (h : Berkeley.TowerTheorem)
    (n : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → OneSide M κ) :
    ∃ D K W, Joint Ω D K W := by
  obtain ⟨D,K,W,g,next,eq,st⟩ := Berkeley.Two.simultaneous h (neeman_of_one_side n) v
  subst D
  have w := g.witness
  have z := w.world.1
  have l := w.world.2.1
  obtain ⟨cd,cw⟩ := TA.Exterior.countable w
  have ap := Berkeley.tower_approximation h
  have lit := Berkeley.literature h (Berkeley.persistence h) ap
  exact ⟨_,K,W,rfl,next,st,g,cw,z,l,w.world.2.2,w.games,g.normal,
    Bound.uniform z w.pairs,Bound.ordinal_pairs w,cd,TA.Application.inner w,
    w.ground,w.choice,g.weak,ta_ad w.ground w.choice g.weak,w.plays,
    fun _ hx => Successor.same_countable w.ground w.sub w.plays hx,
    TA.Exterior.all_tests g lit (Berkeley.measure_literature h),ap W z cw l,
    core w.ground w.choice g.weak⟩

/-- The forcing-only alternative. Structural requires all three
properties Core, Projects and Joins at each relevant supercompact. -/
theorem structural (v : Vopenka Ω) (s : Sealing.Structural)
    (n : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → OneSide M κ) :
    ∃ D K W, Joint Ω D K W :=
  joint v (Sealing.towers s) n

/-- Expanded principal conclusions, with the complete witness retained. -/
theorem canonical (v : Vopenka Ω) (h : Berkeley.TowerTheorem)
    (n : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → OneSide M κ) :
    ∃ D K W, D = (Berkeley.N W).carrier ∧ Global D K W ∧
      (W : Set Z).Countable ∧ W.IsTransitive ∧ ModelsZFC W ∧ UnboundedExtendibles W ∧
      UniversalOD W ∧ AllGroundGames D W ∧ HOD.Every W ∧ Bound.Uniform D W ∧ Bound.AllOrdinalPairs W ∧
      (D : Set Z).Countable ∧ D.IsTransitive ∧ ModelsZF D ∧ DC D ∧ Weak.Universal D ∧
      TA.Application.Inner W D ∧ OldPlays D W ∧
      (∀ X ∈ D, CountableIn W X = CountableIn D X) ∧ TA.Exterior.AllTests W ∧
      Core D ∧ TA.UA D ∧ Boundary.OrdinalUA D ∧ (∃ A, ClassTower D A) ∧
      ¬ ArbitraryUA D ∧ Joint Ω D K W := by
  obtain ⟨D,K,W,r⟩ := joint v h n
  obtain ⟨a,b,_,_,_,_,_,_,_,t,_,_,q⟩ := r.comparisons
  exact ⟨D,K,W,r.identity,r.construction,r.countable,r.zfc.1.trans,r.zfc,r.exteriorLarge,
    r.determinate,r.groundGames,r.hod,r.uniformPairs,r.ordinalPairs,r.innerCountable,r.zf.trans,
    r.zf,r.dc,r.ta,r.inner,r.plays,r.subsets,r.tests,r.comparisons,a,b,t,q,r⟩

end
end UniversalDet.Integration
