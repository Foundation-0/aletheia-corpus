import SupportBase.Saturation

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {s t a b p q v T Y : Z}
open Recurrence

def Hit (i H y : Z) := ∃ j ∈ i, pair j y ∈ H

def Hull (Y L F T i H : Z) : Prop :=
  (∀ l ∈ L, ∀ y ∈ Y, pair l y ∈ F → Hit i H y) ∧
  (∀ x ∈ Y, ∀ z ∈ Y, ∀ y ∈ Y, Hit i H x → Hit i H z →
    pair (pair x z) y ∈ T → Hit i H y)

theorem unused_of {r : Z → Z} (h : ¬ Hit i (graphOn i r) y) :
    Unused (graphOn i r) y :=
  unused.mpr fun _ k => h ⟨_,(pair_graphOn.mp k).1,k⟩

theorem closed (m : ModelsZF D) (hy : Y ∈ D) (hl : L ∈ D) (hf : F ∈ D) (ht : T ∈ D)
    (o : L.IsOrdinal) (f : UniqueValues F) (g : UniqueValues T) :
    ∃ i ∈ D, i.IsOrdinal ∧ ∃ H ∈ D, UniqueValues H ∧ Hull Y L F T i H := by
  obtain ⟨i,hi,d,h⟩ := saturated m hy hl hf ht o f g
  have r := (Recurrence.graph generate_code m (param_in m hy hl hf ht) d hi).1
  refine ⟨_,hi,d,_,r,fun _ _ _ p q =>
    (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm,?_,?_⟩
  · intro l k y t u
    by_contra n
    exact h (.inl ⟨_,k,_,t,k,u,unused_of n⟩)
  rintro x p z q y t ⟨s,a,b⟩ ⟨v,c,e⟩ u
  by_contra n
  exact h (.inr ⟨_,a,_,c,_,t,a,c,unused_of n,_,p,_,q,b,e,u⟩)

end
end VerificationMaster.Support
