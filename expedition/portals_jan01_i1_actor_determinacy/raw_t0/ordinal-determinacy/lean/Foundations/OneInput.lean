import Foundations.SeedOrderHereditary
import Foundations.CommonHeights

/-! All stationary tower and canonical model inputs are discharged.
Only the projection dichotomy remains external here. -/
namespace UniversalDet.Foundations.Concrete
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Berkeley Sealing

theorem hereditary : Hereditary :=
  fun _ m cnt u _ sk => SeedOrder.all m cnt u sk

theorem structural : Structural := structure_of hereditary ordinals comparison

theorem tower_theorem : TowerTheorem := towers_from_representatives hereditary

end
end UniversalDet.Foundations.Concrete

namespace UniversalDet.Foundations.Berkeley.One
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing
open Construction UniversalDet.Bound
open Concrete (tower_theorem)
variable {Ω : Cardinal.{0}} {M : Z}

theorem interpretation : Successor.Literature N language :=
  literature tower_theorem (persistence tower_theorem) (tower_approximation tower_theorem)

theorem berkeley : Construction.BerkeleyInput := ⟨N,language,interpretation⟩

theorem detects : ClubGame.Detection N := detection interpretation

theorem measures : Measure.Literature N := measure_literature tower_theorem

theorem main (n : NeemanAtExtendibles) : MainStatement :=
  Construction.main berkeley solovay n

theorem final (n : NeemanAtExtendibles) (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ Uniform D W ∧ AllOrdinalPairs W ∧
      ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W ∧ HOD.Every W :=
  Bound.final berkeley solovay n v

theorem simultaneous (n : NeemanAtExtendibles) (v : Vopenka Ω) :
    ∃ D K W, Global D K W ∧ (N W).carrier = Successor.next restoration language D ∧
      D = (N W).carrier ∧ ∃ J < Ω.ord,
        (∀ i ≥ J, chain Ω language i = chain Ω language J) ∧
        ∀ x : Z, x ∈ chain Ω language J ↔ ∀ i < Ω.ord, x ∈ chain Ω language i :=
  by
    obtain ⟨D,K,W,g,t,h⟩ := Construction.simultaneous v interpretation solovay n
    exact ⟨D,K,W,g,t,h ⟨detects,measures⟩⟩

theorem canonical (n : NeemanAtExtendibles) (v : Vopenka Ω) :
    ∃ K W, Global (N W).carrier K W ∧ Uniform (N W).carrier W ∧ AllOrdinalPairs W :=
  Bound.canonical v interpretation solovay n detects measures

open Companion in
theorem games (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (p : ∀ δ, SupercompactIn M δ → OneSide M δ) :
    Uniform (N M).carrier M ∧ AllGroundGames (N M).carrier M ∧
      Comparisons (N M).carrier M ∧ Tests (N M).carrier M :=
  games_of_towers_and_projection m cnt unb tower_theorem p

theorem main_of_projection
    (p : ∀ M : Z, ModelsZFC M → ∀ δ : Ord, SupercompactIn M δ → OneSide M δ) :
    MainStatement :=
  main (neeman_of_supercompact_projection p)

end
end UniversalDet.Foundations.Berkeley.One
