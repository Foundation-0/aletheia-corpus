import UniversalDet.TwoUniverses
import UniversalDet.HODNormal
import UniversalDet.CompanionHigh
import UniversalDet.CompanionSides

/-!
# Simultaneous consequences in the same two transitive models

K presents the initial rank in the countable collapse. D and W
are from that same presentation. Statements about the canonical
identity have two additional, explicit manuscript hypotheses.
-/
namespace UniversalDet.Construction
noncomputable section
open ZFSet Search.Code Forcing Limit Companion ClubGame
variable {Ω : Cardinal.{0}} {L : Language} {N : Z → Search.Code.Expanded}
    {D K W : Z}

structure Global (D K W : Z) : Prop extends Both D K W where
  initial_ord : ∀ i : Ord, i.toZFSet ∈ K ↔ i.toZFSet ∈ D
  tests_initial : Tests D K
  tests_final : Tests D W
  reductions : SameWadge D K W
  normal : HOD.Every W

theorem simultaneous (v : Vopenka Ω) (lit : Successor.Literature N L)
    (sol : SolovayInput) (n : NeemanAtExtendibles) :
    ∃ D K W, Global D K W ∧ (N W).carrier = Successor.next restoration L D ∧
      ((ClubGame.Detection N ∧ Measure.Literature N) → D = (N W).carrier ∧
        ∃ J < Ω.ord, (∀ i ≥ J, chain Ω L i = chain Ω L J) ∧
          ∀ x : Z, x ∈ chain Ω L J ↔ ∀ i < Ω.ord, x ∈ chain Ω L i) := by
  have all := ready v lit
  obtain ⟨J,f⟩ := diagonal_frame v all
  obtain ⟨P,R,c,B,u,sp,m,old,large⟩ :=
    Exterior.present v (all J f.bound) f.bound (build J) start f
  have t := c.frame.tower
  have small := c.collapse.stage_count t.lim.pos
  have cnt := extension_countable (c.collapse.stage_count c.frame.bound) c.G
  have src := Successor.source_universal c.presented c.collapse.count u.basis.dc u.common sp lit
    (sol _ u.model cnt u.extendibles)
  have w := witness n c u src
  have le := (t.segments _ c.frame.bound).subset le_rfl
  have a := both w m large le old small cnt lit
  have h := abundant m.1 large (lit _ m small large).1
  have g := abundant u.model.1 u.extendibles (lit _ u.model cnt u.extendibles).1
  refine ⟨_,_,_,⟨a,fun i => (t.ords _ t.lim.pos i).symm.trans (t.ords _ c.frame.bound i),
    tests m small h w.ground le old a.initialGames,
    tests u.model cnt g w.ground w.sub w.plays w.games,
    same_wadge w.ground m.1 le old u.model.1 w.sub w.plays a.sides,HOD.every w⟩,
    Successor.identify_universal c.presented c.collapse.count u.basis.dc u.common sp lit,?_⟩
  rintro ⟨detect,measures⟩
  obtain ⟨eq,e⟩ := identify lit detect measures c u sp w
  refine ⟨eq,J,f.bound,e,fun x => ⟨?_,fun k => k _ f.bound⟩⟩
  intro hx i _
  rcases le_total i J with l|l
  · exact (build J).descend l le_rfl hx
  rwa [e i l]

/-- The HOD corollary alone uses only the main input list. -/
theorem with_normal (berkeley : BerkeleyInput) (sol : SolovayInput)
    (n : NeemanAtExtendibles) (v : Vopenka Ω) :
    ∃ W, ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W ∧ HOD.Every W := by
  obtain ⟨N,L,lit⟩ := berkeley
  obtain ⟨D,W,w,_⟩ := obtain_model v lit sol n
  exact ⟨W,w.world.1,w.world.2.1,w.world.2.2,HOD.every w⟩

theorem global_canonical (v : Vopenka Ω) (lit : Successor.Literature N L)
    (sol : SolovayInput) (n : NeemanAtExtendibles)
    (detect : ClubGame.Detection N) (measures : Measure.Literature N) :
    ∃ K W, Global (N W).carrier K W := by
  obtain ⟨D,K,W,g,_,i⟩ := simultaneous v lit sol n
  exact ⟨K,W,(i ⟨detect,measures⟩).1 ▸ g⟩

end
end UniversalDet.Construction
