import UniversalDet.Exterior
import UniversalDet.CanonicalScope
import UniversalDet.ClubAgreement
import UniversalDet.WeakChoice
import UniversalDet.CompanionInverse

/-! The same D games, with strategies interpreted separately in
the initial and final ZFC universes. -/
namespace UniversalDet.Construction
noncomputable section
open ZFSet Search.Code Forcing Limit Companion ClubGame
variable {Ω : Cardinal.{0}} {L : Language} {N : Z → Search.Code.Expanded}
    {D W K : Z}

def Comparisons (D W : Z) :=
  ∀ X ∈ D, X.Nonempty → ∀ Y ∈ D, Y.Nonempty → ∀ A B,
    IsPayoff D X A → IsPayoff D Y B → ComparableIn W X Y A B

structure Both (D K W : Z) : Prop where
  witness : Witness D W
  weak : Weak.Universal D
  initial : ModelsZFC K
  large : UnboundedExtendibles K
  sub : D ⊆ K
  old : OldPlays D K
  initialGames : AllGroundGames D K
  sides : Sides D K W
  clubs : Agree D K W
  decided : Decisions D W
  left : Comparisons D K
  right : Comparisons D W

theorem both (w : Witness D W) (m : ModelsZFC K) (large : UnboundedExtendibles K)
    (sub : D ⊆ K) (old : OldPlays D K) (small : (K : Set Z).Countable)
    (cnt : (W : Set Z).Countable) (lit : Successor.Literature N L) : Both D K W := by
  have s : Sides D K W := by
    intro X hx ne A ha
    rcases w.weak _ hx ne _ ha with a|a
    · exact ⟨_,a.wins m sub old hx,a.wins w.world.1 w.sub w.plays hx⟩
    exact ⟨_,a.wins m sub old hx,a.wins w.world.1 w.sub w.plays hx⟩
  have i := abundant m.1 large (lit _ m small large).1
  have r := abundant w.world.1.1 w.world.2.1 (lit _ w.world.1 cnt w.world.2.1).1
  have g := w.weak.outer m sub old
  exact ⟨w,w.weak,m,large,sub,old,g,s,
    agreement w.ground m small i sub old w.world.1 cnt r w.sub w.plays s,
    ClubGame.decide w.ground w.world.1.1 w.sub w.plays r.towers w.games,
    fun _ hx ne _ hy _ _ _ a b => comparison m.1 w.ground sub old g hx ne hy a.1 b.1,
    fun _ hx ne _ hy _ _ _ a b => comparison w.world.1.1 w.ground w.sub w.plays w.games
      hx ne hy a.1 b.1⟩

theorem two_universes (v : Vopenka Ω) (lit : Successor.Literature N L)
    (sol : SolovayInput) (n : NeemanAtExtendibles) :
    ∃ D K W, Both D K W ∧ (N W).carrier = Successor.next restoration L D ∧
      ((ClubGame.Detection N ∧ Measure.Literature N) → D = (N W).carrier) := by
  have all := ready v lit
  obtain ⟨J,f⟩ := diagonal_frame v all
  obtain ⟨P,R,c,B,u,sp,m0,old0,large0⟩ :=
    Exterior.present v (all J f.bound) f.bound (build J) start f
  have cnt := extension_countable (c.collapse.stage_count c.frame.bound) c.G
  have src := Successor.source_universal c.presented c.collapse.count u.basis.dc u.common sp lit
    (sol _ u.model cnt u.extendibles)
  have w := witness n c u src
  have le := (c.frame.tower.segments _ c.frame.bound).subset le_rfl
  exact ⟨_,_,_,both w m0 large0 le old0 (c.collapse.stage_count c.frame.tower.lim.pos) cnt lit,
    Successor.identify_universal c.presented c.collapse.count u.basis.dc u.common sp lit,
    fun h => (identify lit h.1 h.2 c u sp w).1⟩

end
end UniversalDet.Construction
