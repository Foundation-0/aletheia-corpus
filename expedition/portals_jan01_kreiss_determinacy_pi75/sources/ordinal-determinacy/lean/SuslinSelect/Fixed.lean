import SuslinSelect.Density

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

def FixedSets (D K U P : Z) :=
  ∀ A ∈ pos D U P, ∃ B ∈ pos D U P, B ⊆ A ∧ ∃ T, Closed D K T ∧
    ∀ x ∈ Cantor D, x ∈ B ↔ Projection D K T x x

theorem FixedPairs.sets (m : ModelsZF D) (f : FixedPairs D K U P) : FixedSets D K U P := by
  intro A a
  obtain ⟨v,k⟩ := mem_powers.mp (mem_sep.mp a).1
  have g := graph_mem m v (q := fun x => x) (by model)
  have b : graphOn A (fun x => x) ⊆ prod A (Cantor D) :=
    (graph_fn fun _ t => k t).1
  obtain ⟨B,t,u,T,c,r,e⟩ := f A a _ g b (fun _ h => ⟨_,k h,pair_graphOn.mpr ⟨h,rfl⟩⟩)
  refine ⟨_,t,u,_,c,?_⟩
  intro x w
  rw [e _ w]
  constructor
  · rintro ⟨y,j,l⟩
    have p : y = x := (pair_graphOn.mp (r _ w _ j l)).2
    exact p ▸ l
  exact fun h => ⟨_,w,h⟩

theorem Bound.single (d : Bound D K) (a : x ∈ Cantor D) (b : y ∈ Cantor D) :
    ∃ T, Closed D K T ∧ ∀ z ∈ Cantor D, ∀ w ∈ Cantor D, Projection D K T z w ↔ z = x ∧ w = y := by
  let m := d.zf
  let p := fun z w (_ : Z) => z = x ∧ w = y
  have ex : Explicit D p := by
    have i := (mem_powers.mp a).1
    have j := (mem_powers.mp b).1
    unfold Explicit Pred p left right
    model
  have st : Stable D K p := by
    intro z w t f v u s h _ X Y _ A
    exact ⟨X.eq s a (.fixed _) (A.map fun _ e => e.2.2.2.1),
      Y.eq h b (.fixed _) (A.map fun _ e => e.2.2.2.2)⟩
  obtain ⟨_,k⟩ := d.empty
  have r : Represented D K fun z w => z = x ∧ w = y :=
    represented d ex st fun _ _ _ _ => ⟨fun e => ⟨_,k,e⟩,fun ⟨_,_,e⟩ => e⟩
  obtain ⟨T,c,x⟩ := r
  exact ⟨_,c,fun _ b _ j => (x _ b _ j).symm⟩

end
end VerificationMaster.SuslinSelect
