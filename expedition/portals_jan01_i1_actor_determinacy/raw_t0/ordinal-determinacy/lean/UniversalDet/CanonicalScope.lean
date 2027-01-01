import UniversalDet.CanonicalModel
import UniversalDet.Nonvacuity

/-! Simultaneous ordinary and referee versions for the specified
interpretation of the canonical inner model of a single final W. -/
namespace UniversalDet.Construction
open Search.Code Forcing
theorem canonical_games {Ω : Cardinal.{0}} (v : Vopenka Ω) (N : Z → Expanded) (L : Language)
    (b : Successor.Literature N L) (s : SolovayInput)
    (n : NeemanAtExtendibles) (c : ClubGame.Detection N) (m : Measure.Literature N) :
    ∃ W, FinalWorld W ∧ ModelsZF (N W).carrier ∧ DC (N W).carrier ∧
      Weak.Universal (N W).carrier ∧ AllGroundGames (N W).carrier W ∧
      PairsAtEveryOrder (N W).carrier W ∧ ClubGame.Decisions (N W).carrier W := by
  obtain ⟨W,w,h,_⟩ := canonical v b s n c m
  have cnt : (W : Set Z).Countable := by
    obtain ⟨_,G,_,_,small,_,_,eq⟩ := w.presentation
    rw [eq]
    exact Forcing.extension_countable small G
  have p := (b W w.world.1 cnt w.world.2.1).1
  have high := Companion.abundant w.world.1.1 w.world.2.1 p
  exact ⟨W,w.world,w.ground,w.choice,h,w.games,w.pairs,
    ClubGame.decide w.ground w.world.1.1 w.sub w.plays high.towers w.games⟩

end UniversalDet.Construction
