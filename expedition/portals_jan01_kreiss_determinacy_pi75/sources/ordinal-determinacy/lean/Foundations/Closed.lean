import Foundations.ClosedMain

/-! Simultaneous consequences of the same diagonal and the canonical
identity for Berkeley.N. The external-games theorem starts with
its own countable model and unbounded supercompacts. -/
namespace UniversalDet.Foundations.Closed
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Limit Construction
variable {M D W E X A P R : Z} {δ K : Ord} {Ω : Cardinal.{0}}
  {g : Ord → Ord} {L : Language}
open Companion ClubGame UniversalDet.Bound
open Berkeley (N language)

theorem simultaneous (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ (N W).carrier = Successor.next restoration language D ∧
      D = (N W).carrier ∧ ∃ J < Ω.ord,
        (∀ i ≥ J, chain Ω language i = chain Ω language J) ∧
        ∀ x : Z, x ∈ chain Ω language J ↔ ∀ i < Ω.ord, x ∈ chain Ω language i := by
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
  obtain ⟨eq,e⟩ := identify lit Berkeley.One.detects Berkeley.One.measures c u sp w
  refine ⟨_,_,_,⟨a,fun i => (t.ords _ t.lim.pos i).symm.trans (t.ords _ c.frame.bound i),
    tests m small h w.ground le old a.initialGames,
    tests u.model cnt g w.ground w.sub w.plays w.games,
    same_wadge w.ground m.1 le old u.model.1 w.sub w.plays a.sides,HOD.every w⟩,
    Successor.identify_universal c.presented c.collapse.count u.basis.dc u.common sp lit,
    eq,J,f.bound,e,fun x => ⟨?_,fun k => k _ f.bound⟩⟩
  intro hx i _
  rcases le_total i J with l|l
  · exact (build J).descend l le_rfl hx
  rwa [e i l]

theorem final (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ Uniform D W ∧ AllOrdinalPairs W ∧
      ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W ∧ HOD.Every W := by
  obtain ⟨D,K,W,g,_⟩ := Closed.simultaneous v
  have w := g.witness
  exact ⟨D,K,W,g,uniform w.world.1 w.pairs,ordinal_pairs w,
    w.world.1,w.world.2.1,w.world.2.2,g.normal⟩

theorem canonical (v : Vopenka Ω) :
    ∃ K W, Global (N W).carrier K W ∧ Uniform (N W).carrier W ∧ AllOrdinalPairs W := by
  obtain ⟨D,K,W,g,_,rfl,_⟩ := Closed.simultaneous v
  exact ⟨K,W,g,uniform g.witness.world.1 g.witness.pairs,ordinal_pairs g.witness⟩

theorem games (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) :
    Uniform (N M).carrier M ∧ AllGroundGames (N M).carrier M ∧
      Comparisons (N M).carrier M ∧ Tests (N M).carrier M :=
  Berkeley.One.games m cnt unb (fun _ h => oneSide m unb h)

end
end UniversalDet.Foundations.Closed
