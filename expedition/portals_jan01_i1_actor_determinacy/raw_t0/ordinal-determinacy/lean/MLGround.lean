import Integration.Model

/-! Expose the seed supply of the very same diagonal ground.
    Uses the pinned simultaneous construction and joint assembly at the
    level of their constituent theorems. No change of the forcing or inputs. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open Boundary ZFSet Search.Code Search.Code.Small Forcing Measure TA
open Construction Foundations Companion ClubGame
variable {Ω : Cardinal.{0}}

theorem jointWithBasis (v : Vopenka Ω) (h : Berkeley.TowerTheorem)
    (neeman : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → OneSide M κ) :
    ∃ D K W, Integration.Joint Ω D K W ∧ Limit.Basis D := by
  have n := neeman_of_one_side neeman
  have ap := Berkeley.tower_approximation h
  have lit := Berkeley.literature h (Berkeley.persistence h) ap
  have all := ready v lit
  obtain ⟨J,f⟩ := diagonal_frame v all
  obtain ⟨P,R,c,B,u,sp,m,old,large⟩ :=
    Exterior.present v (all J f.bound) f.bound (build J) start f
  let D := c.D c.κ
  let K := c.D 0
  let W := extension D c.G
  have t := c.frame.tower
  have small := c.collapse.stage_count t.lim.pos
  have cnt := extension_countable (c.collapse.stage_count c.frame.bound) c.G
  have src := Successor.source_universal c.presented c.collapse.count u.basis.dc u.common sp lit
    (solovay _ u.model cnt u.extendibles)
  have w := witness n c u src
  have le := (t.segments _ c.frame.bound).subset le_rfl
  have a := both w m large le old small cnt lit
  have left := abundant m.1 large (lit _ m small large).1
  have right := abundant u.model.1 u.extendibles (lit _ u.model cnt u.extendibles).1
  have g : Global D K W :=
    ⟨a,fun i => (t.ords _ t.lim.pos i).symm.trans (t.ords _ c.frame.bound i),
      tests m small left w.ground le old a.initialGames,
      tests u.model cnt right w.ground w.sub w.plays w.games,
      same_wadge w.ground m.1 le old u.model.1 w.sub w.plays a.sides,HOD.every w⟩
  have next := Successor.identify_universal c.presented c.collapse.count u.basis.dc u.common sp lit
  have meas := Berkeley.measure_literature h
  obtain ⟨eq,e⟩ := identify lit (Berkeley.detection lit) meas c u sp w
  have st : Integration.Stable Ω := by
    refine ⟨J,f.bound,e,fun x => ⟨?_,fun k => k _ f.bound⟩⟩
    intro hx i _
    rcases le_total i J with l|l
    · exact (build J).descend l le_rfl hx
    rwa [e i l]
  have z := w.world.1
  have l := w.world.2.1
  obtain ⟨cd,cw⟩ := TA.Exterior.countable w
  refine ⟨D,K,W,?_,u.basis⟩
  have can : D = (Berkeley.N W).carrier := eq
  have gw : Global (Berkeley.N W).carrier K W := can ▸ g
  have inner : TA.Application.Inner W D := by
    rw [can]
    exact TA.Application.inner gw.witness
  exact ⟨eq,eq.trans next,st,g,cw,z,l,w.world.2.2,w.games,g.normal,
    Bound.uniform z w.pairs,Bound.ordinal_pairs w,cd,inner,
    w.ground,w.choice,g.weak,ta_ad w.ground w.choice g.weak,w.plays,
    fun _ hx => Successor.same_countable w.ground w.sub w.plays hx,
    TA.Exterior.all_tests gw lit meas,ap W z cw l,
    Integration.core w.ground w.choice g.weak⟩

#print axioms jointWithBasis
end
end UniversalDet.MitchellChoice
