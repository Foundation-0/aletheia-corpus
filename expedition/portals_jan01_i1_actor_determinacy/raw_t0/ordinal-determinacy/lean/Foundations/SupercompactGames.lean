import Foundations.AfterSolovay
import Foundations.Reversal

/-! The cofinal-height result is independent of the iteration.
SolovayAt and all the bounded-rank enumerations in PaperHigh
are derived here at genuine supercompact heights. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Small Companion Construction UniversalDet.Bound
variable {M : Z} {N : Z → Expanded} {L : Language}

theorem high_of_supercompact (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (sc : UnboundedSupercompacts M)
    (tower : ∀ δ, SupercompactIn M δ → ∃ s : OrdinaryTower M δ, PaperAt s N L) :
    PaperHigh M N L := by
  intro α ha
  obtain ⟨δ,lt,k⟩ := sc _ ha
  exact ⟨δ,lt,k.2.1.1,solovay_supercompact m cnt k,
    fun _ h => Magidor.small_rank m k h,tower _ k⟩

/-- Conditional only. The canonical interpretation, paper comparison
and the one remaining orientation of the projection game are visible. -/
theorem games_of_comparison_and_projection (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (sc : UnboundedSupercompacts M) (b : Canonical M N L)
    (tower : ∀ δ, SupercompactIn M δ → ∃ s : OrdinaryTower M δ, PaperAt s N L)
    (p : ∀ δ, SupercompactIn M δ → OneSide M δ) :
    Uniform (N M).carrier M ∧ AllGroundGames (N M).carrier M ∧
      Comparisons (N M).carrier M ∧ Tests (N M).carrier M := by
  apply Bound.games m cnt b (high_of_supercompact m cnt sc tower)
  apply disjunctions_of_one_side m.1
  intro α ha
  obtain ⟨δ,lt,k⟩ := sc _ ha
  exact ⟨δ,lt,k.2.1.1,p _ k⟩

end
end UniversalDet.Foundations
