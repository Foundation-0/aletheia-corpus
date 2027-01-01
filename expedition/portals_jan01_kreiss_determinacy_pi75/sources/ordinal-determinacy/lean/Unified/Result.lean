import Foundations.Closed
import Integration.Model
import Unified.Parameters

/-!
The unified theorem uses the actual canonical model of the restored world.
We take all three witnesses together, so the comparison theorem applies in
the very same ground as the exterior winning strategies.

The separate basis variant retains the seed witnesses in the presentation.
It exposes data for subsequent work without adding a hypothesis to the
article's result.
-/
namespace UniversalDet.Unified
noncomputable section

open ZFSet Search.Code Search.Code.Small Forcing Measure TA Boundary
open Construction Foundations Integration
variable {Ω : Cardinal.{0}} {D K W : Z}

/-- The stable construction supplies exactly the inner theory needed
for comparison. The tower and its approximation theorem are now proved. -/
theorem assemble (g : Global D K W)
    (next : (Berkeley.N W).carrier = Successor.next restoration Berkeley.language D)
    (can : D = (Berkeley.N W).carrier) (st : Stable Ω) : Joint Ω D K W := by
  subst D
  have w := g.witness
  have z := w.world.1
  have l := w.world.2.1
  obtain ⟨cd,cw⟩ := TA.Exterior.countable w
  exact ⟨rfl,next,st,g,cw,z,l,w.world.2.2,w.games,g.normal,
    Bound.uniform z w.pairs,Bound.ordinal_pairs w,cd,TA.Application.inner w,
    w.ground,w.choice,g.weak,ta_ad w.ground w.choice g.weak,w.plays,
    fun _ hx => Successor.same_countable w.ground w.sub w.plays hx,
    TA.Exterior.all_tests g Berkeley.One.interpretation Berkeley.One.measures,
    Berkeley.tower_approximation Concrete.tower_theorem W z cw l,
    Integration.core w.ground w.choice g.weak⟩

/-- Simultaneous determinacy and comparison in a single pair of models.
The projection theorem in Closed is applied only in the restored world. -/
theorem joint (v : Vopenka Ω) : ∃ D K W, Joint Ω D K W := by
  obtain ⟨D,K,W,g,next,can,st⟩ := Closed.simultaneous v
  exact ⟨D,K,W,assemble g next can st⟩

/-- The conclusion of Integration.canonical with the two literature
premises discharged. The quantifiers on W and D precede all the claims. -/
theorem canonical (v : Vopenka Ω) :
    ∃ D K W, D = (Berkeley.N W).carrier ∧ Global D K W ∧
      (W : Set Z).Countable ∧ W.IsTransitive ∧ ModelsZFC W ∧ UnboundedExtendibles W ∧
      UniversalOD W ∧ AllGroundGames D W ∧ HOD.Every W ∧ Bound.Uniform D W ∧ Bound.AllOrdinalPairs W ∧
      (D : Set Z).Countable ∧ D.IsTransitive ∧ ModelsZF D ∧ DC D ∧ Weak.Universal D ∧
      TA.Application.Inner W D ∧ OldPlays D W ∧
      (∀ X ∈ D, CountableIn W X = CountableIn D X) ∧ TA.Exterior.AllTests W ∧
      Core D ∧ TA.UA D ∧ Boundary.OrdinalUA D ∧ (∃ A, ClassTower D A) ∧
      ¬ ArbitraryUA D ∧ Joint Ω D K W := by
  obtain ⟨D,K,W,r⟩ := Unified.joint v
  obtain ⟨a,b,_,_,_,_,_,_,_,t,_,_,q⟩ := r.comparisons
  exact ⟨D,K,W,r.identity,r.construction,r.countable,r.zfc.1.trans,r.zfc,r.exteriorLarge,
    r.determinate,r.groundGames,r.hod,r.uniformPairs,r.ordinalPairs,r.innerCountable,r.zf.trans,
    r.zf,r.dc,r.ta,r.inner,r.plays,r.subsets,r.tests,r.comparisons,a,b,t,q,r⟩

/-- The article's joint conclusion, including capture and determinacy
with ground parameters and with countable sequences of ordinals. -/
theorem paper (v : Vopenka Ω) :
    ∃ D K W, Joint Ω D K W ∧ ParameterGames D W ∧ SequenceGames D W := by
  obtain ⟨D,K,W,r⟩ := Unified.joint v
  exact ⟨D,K,W,r,parameterGames r,sequenceGames r⟩

open Companion ClubGame in
/-- Assemble the same conclusion with the seed supply retained. The
simultaneous theorem forgets this datum, so we retain it at the moment
the supported presentation is chosen. -/
theorem jointWithBasis (v : Vopenka Ω) : ∃ D K W, Joint Ω D K W ∧ Limit.Basis D := by
  have lit := Berkeley.One.interpretation
  have all := Construction.ready v lit
  obtain ⟨J,f⟩ := diagonal_frame v all
  obtain ⟨P,R,c,B,u,sp,m,old,large⟩ :=
    Exterior.present v (all J f.bound) f.bound (build J) start f
  have t := c.frame.tower
  have small := c.collapse.stage_count t.lim.pos
  have cnt := extension_countable (c.collapse.stage_count c.frame.bound) c.G
  have src := Successor.source_universal c.presented c.collapse.count u.basis.dc u.common sp lit
    (solovay _ u.model cnt u.extendibles)
  have w := Closed.witness c u src
  have le := (t.segments _ c.frame.bound).subset le_rfl
  have a := both w m large le old small cnt lit
  have h := abundant m.1 large (lit _ m small large).1
  have g := abundant u.model.1 u.extendibles (lit _ u.model cnt u.extendibles).1
  have global : Global (c.D c.κ) (c.D 0) (extension (c.D c.κ) c.G) :=
    ⟨a,fun i => (t.ords _ t.lim.pos i).symm.trans (t.ords _ c.frame.bound i),
      tests m small h w.ground le old a.initialGames,
      tests u.model cnt g w.ground w.sub w.plays w.games,
      same_wadge w.ground m.1 le old u.model.1 w.sub w.plays a.sides,HOD.every w⟩
  obtain ⟨eq,e⟩ := identify lit Berkeley.One.detects Berkeley.One.measures c u sp w
  have next := Successor.identify_universal c.presented c.collapse.count u.basis.dc u.common sp lit
  refine ⟨_,_,_,assemble global next eq ⟨J,f.bound,e,fun x => ⟨?_,fun k => k _ f.bound⟩⟩,
    u.basis⟩
  intro hx i _
  rcases le_total i J with l|l
  · exact (build J).descend l le_rfl hx
  rwa [e i l]

end
end UniversalDet.Unified
