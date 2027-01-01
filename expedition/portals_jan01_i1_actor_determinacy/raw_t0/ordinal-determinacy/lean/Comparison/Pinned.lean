import Comparison.Verified
import Foundations.Reduction

/-! Reuse the independently checked Berkeley reduction. The abstract
proof above this import does not require any tower hypothesis. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Application
open Foundations
variable {Ω : Cardinal.{0}}

theorem tower_inputs (h : Foundations.Berkeley.TowerTheorem)
    (p : Foundations.Berkeley.Persistence) : TowerInputs :=
  fun _ m cnt l => ⟨Foundations.Berkeley.search m cnt l h,
    Foundations.Berkeley.comparison m cnt l h p⟩

theorem with_tower_data (v : Vopenka Ω)
    (h : Foundations.Berkeley.TowerTheorem) (p : Foundations.Berkeley.Persistence)
    (n : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → OneSide M κ)
    (meas : Measure.Literature N) (b : ∀ W, Berkeley37 W) (t : ∀ W, Hamkins39 W) :
    ∃ K W, Result K W :=
  canonical v (tower_inputs h p) (neeman_of_one_side n) meas b t

theorem endpoint (v : Vopenka Ω)
    (h : Foundations.Berkeley.TowerTheorem) (p : Foundations.Berkeley.Persistence)
    (n : ∀ M : Z, ModelsZFC M → ∀ κ : Ord, ExtendibleIn M κ → OneSide M κ)
    (meas : Measure.Literature N) (b : ∀ W, Berkeley37 W) (t : ∀ W, Hamkins39 W) :
    ∃ D W, D = (Foundations.Berkeley.N W).carrier ∧
      (D : Set Z).Countable ∧ D.IsTransitive ∧ ModelsZF D ∧ DC D ∧ Weak.Universal D ∧
      UA D ∧ UnboundedExtendibles D ∧ Consequences D ∧
      (W : Set Z).Countable ∧ ModelsZFC W ∧ UnboundedExtendibles W ∧
      Inner W D ∧ OldPlays D W ∧ (∀ X ∈ D, CountableIn W X = CountableIn D X) ∧
      Exterior.AllTests W := by
  obtain ⟨K,W,r⟩ := with_tower_data v h p n meas b t
  obtain ⟨c,d,m,dc,a,u,e,q⟩ := r.internal
  exact ⟨_,W,rfl,c,d,m,dc,a,u,e,q,r.exterior.1,r.exterior.2.1,r.exterior.2.2,
    r.innerModel,r.same_lists,r.same_countable,r.club⟩

end Application

end
end UniversalDet.TA
