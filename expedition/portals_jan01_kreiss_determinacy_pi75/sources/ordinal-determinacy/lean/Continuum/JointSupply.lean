import Continuum.TerminalSupply
import Unified.Result
/- Retain the full lifted links while assembling the manuscript's witnesses. -/
namespace CanonicalContinuum.Reuse
noncomputable section

open UniversalDet UniversalDet.Unified
open ZFSet Search.Code Search.Code.Small Forcing Measure TA Boundary
open Construction Foundations Integration Companion ClubGame
variable {Ω : Cardinal.{0}}

theorem jointWithSupply (v : Vopenka Ω) : ∃ D K W, Joint Ω D K W ∧ Limit.Basis D ∧ CanonicalContinuum.Reuse.Supply W := by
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
    u.basis,CanonicalContinuum.Reuse.supply u⟩
  intro hx i _
  rcases le_total i J with l|l
  · exact (build J).descend l le_rfl hx
  rwa [e i l]

end
end CanonicalContinuum.Reuse
