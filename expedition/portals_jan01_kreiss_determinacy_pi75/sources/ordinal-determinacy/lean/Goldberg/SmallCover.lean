import Goldberg.SampleBook

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}
variable {key : TruthKey}

theorem count_image (a : A ∈ CountableIn D X) (b : A.Nonempty) :
    ImageOf D omegaZ A := by
  obtain ⟨_,v⟩ := b
  obtain ⟨F,j,k,t⟩ := (mem_sep.mp a).2.resolve_left (fun n => n ⟨_,v,rfl⟩)
  refine ⟨_,j,k,?_⟩
  intro y g
  obtain ⟨_,h,e⟩ := t _ g
  exact ⟨_,h,ev_eq (isFunc_iff.mp k).2.1 e⟩

theorem count_onto (m : ModelsZF D) (a : A ∈ D) (h : ImageOf D omegaZ A)
    (v : A ⊆ X) : A ∈ CountableIn D X := by
  obtain ⟨F,i,j,t⟩ := h
  apply count_of_lists m a v
  refine ⟨_,i,(isFunc_iff.mp j).2.1,?_⟩
  intro x h
  obtain ⟨_,k,rfl⟩ := t _ h
  obtain ⟨_,e,_⟩ := j.2 _ k
  exact ⟨_,k,(ev_eq (isFunc_iff.mp j).2.1 e).symm ▸ e⟩

theorem hc_container (m : ModelsZF D) (dc : DC D)
    (a : A ∈ CountableIn D (hereditary D)) :
    ∃ B ∈ CountableIn D (hereditary D), B.IsTransitive ∧ A ⊆ B := by
  let T := (CountableIn D (hereditary D)).sep ZFSet.IsTransitive
  have z : hereditary D ∈ D := objects_old m m.omega_mem
  have c := countable_in m z
  have t : T ∈ D := by
    apply Rel.sep m c
    unfold ZFSet.IsTransitive
    model
  have n : T.Nonempty := ⟨_,mem_sep.mpr ⟨empty_small m,fun _ h => (notMem_empty _ h).elim⟩⟩
  obtain ⟨r,i,_,j⟩ := Pullback.coded m t (countable_parts a).1
    (p := fun x y => y ∈ x) (by model)
  have h (x) (u : x ∈ A) : ∃ b ∈ T, pair b x ∈ r := by
    obtain ⟨B,k,l,v,w⟩ := (hereditary_image m).mp ((countable_parts a).2 u)
    have b : B ⊆ hereditary D := fun _ e => (hereditary_image m).mpr ⟨_,k,l,v,e⟩
    have p : B ∈ T := mem_sep.mpr ⟨count_onto m k v b,l⟩
    exact ⟨_,p,(j _ _).mpr ⟨p,u,w⟩⟩
  obtain ⟨p,d,g⟩ := TA.cover m dc t i a n h
  have u := range_small m c (p := fun i => (p i).val) d (fun i => (mem_sep.mp (p i).property).1)
  refine ⟨_,union_small m dc z u,?_,?_⟩
  · intro x k y l
    obtain ⟨_,b,e⟩ := mem_sUnion.mp k
    obtain ⟨n,rfl⟩ := mem_range.mp b
    exact mem_sUnion_of_mem ((mem_sep.mp (p n).property).2 _ e l) b
  intro x k
  obtain ⟨i,w⟩ := g _ k
  exact mem_sUnion_of_mem ((j _ _).mp w).2.2 (mem_range.mpr ⟨i,rfl⟩)

end
end VerificationMaster.Goldberg
