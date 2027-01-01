import Comparison.Large
import Comparison.Cross

/-! The application to the same canonical model, with the inherited
theorem inputs separated from the new internal argument. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Application
open Foundations
variable {κ δ η : Ord} {Ω : Cardinal.{0}}


def CountableModel (D : Z) : Prop :=
  (D : Set Z).Countable ∧ D.IsTransitive ∧ ModelsZF D ∧ DC D ∧ Weak.Universal D ∧
    UA D ∧ UnboundedExtendibles D ∧ Consequences D

structure Result (K W : Z) : Prop where
  canonical : Construction.Global (N W).carrier K W
  exterior : (W : Set Z).Countable ∧ ModelsZFC W ∧ UnboundedExtendibles W
  innerModel : Inner W (N W).carrier
  internal : CountableModel (N W).carrier
  same_lists : OldPlays (N W).carrier W
  same_countable : ∀ X ∈ (N W).carrier, CountableIn W X = CountableIn (N W).carrier X
  club : Exterior.AllTests W

theorem apply_canonical (g : Construction.Global (N W).carrier K W)
    (lit : Successor.Literature N lang) (meas : Measure.Literature N)
    (b : Berkeley37 W) (t : Hamkins39 W) :
    Result K W := by
  have h := g.witness
  obtain ⟨d,w⟩ := Exterior.countable h
  obtain ⟨q,r⟩ := from_TA h.ground h.choice g.weak
  exact ⟨g,⟨w,h.world.1,h.world.2.1⟩,inner h,
    ⟨d,h.ground.trans,h.ground,h.choice,g.weak,r,transfer h b t,q⟩,h.plays,
    fun _ hx => Successor.same_countable h.ground h.sub h.plays hx,
    Exterior.all_tests g lit meas⟩

/-- The first two components of Successor.Literature for the
fixed explicit hierarchy. We derive its third component below. -/
def TowerInputs : Prop :=
  ∀ W : Z, ModelsZFC W → (W : Set Z).Countable → UnboundedExtendibles W →
    Search.Code.Berkeley W N lang ∧ Successor.ComparisonInput W N

theorem literature (base : TowerInputs) (b : ∀ W, Berkeley37 W) : Successor.Literature N lang := by
  intro W w cnt l
  obtain ⟨p,q⟩ := base _ w cnt l
  exact ⟨p,q,fun _ e small => (cover_approx w l (b _) e small).2⟩

/-- This version consumes the current pinned foundation proof of
Solovay absorption and derives detection for the concrete hierarchy. -/
theorem canonical (v : Vopenka Ω) (base : TowerInputs) (n : NeemanAtExtendibles)
    (meas : Measure.Literature N) (b : ∀ W, Berkeley37 W) (t : ∀ W, Hamkins39 W) : ∃ K W, Result K W := by
  have lit := literature base b
  obtain ⟨K,W,g,_,_⟩ := Foundations.canonical_of_inputs v lit n
    (Foundations.Berkeley.detection lit) meas
  exact ⟨_,_,apply_canonical g lit meas (b W) (t W)⟩

theorem model (v : Vopenka Ω) (base : TowerInputs) (n : NeemanAtExtendibles)
    (meas : Measure.Literature N) (b : ∀ W, Berkeley37 W) (t : ∀ W, Hamkins39 W) :
    ∃ D W, D = (Foundations.Berkeley.N W).carrier ∧ CountableModel D ∧
      (W : Set Z).Countable ∧ ModelsZFC W ∧ UnboundedExtendibles W ∧
      (∀ η : Ord, η.toZFSet ∈ D ↔ η.toZFSet ∈ W) ∧ Exterior.AllTests W := by
  obtain ⟨K,W,e⟩ := canonical v base n meas b t
  exact ⟨_,W,rfl,e.internal,e.exterior.1,e.exterior.2.1,e.exterior.2.2,
    fun η => ⟨fun k => e.innerModel.sub k,e.innerModel.ordinals η⟩,e.club⟩
end Application

end
end UniversalDet.TA
