import Goldberg.AvailableTrial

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

def listing (D F x : Z) := left (ev F (param D x))
def relationOf (D F x : Z) := right (ev F (param D x))

theorem listing_fn (m : ModelsZF D) (a : F ∈ D) : Fn D (listing D F) := by
  have h := (param_cont (A₀ := fun _ => True) m).1
  unfold listing left
  model

theorem relationOf_fn (m : ModelsZF D) (a : F ∈ D) : Fn D (relationOf D F) := by
  have h := (param_cont (A₀ := fun _ => True) m).1
  unfold relationOf right
  model

theorem hc_product (m : ModelsZF D) (dc : DC D)
    (a : X ∈ hereditary D) (b : Y ∈ hereditary D) : prod X Y ∈ hereditary D := by
  have v : hereditary D ∈ D := objects_old m m.omega_mem
  have e := hc_closed m dc (combine_small m dc v ((hc_iff m dc).mp a) ((hc_iff m dc).mp b))
  apply hc_subset m dc (hc_square m dc e) (m.product (m.trans _ v a) (m.trans _ v b))
  intro _ i
  obtain ⟨_,l,_,k,rfl⟩ := mem_prod.mp i
  exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl l),mem_union.mpr (.inr k)⟩

theorem list_code (m : ModelsZF D) (dc : DC D) (a : I ∈ CountableIn D (Cantor D))
    (b : I.Nonempty) :
    ∃ N ∈ hereditary D, roster N = I := by
  obtain ⟨N,j,h,g⟩ := count_image a b
  have c := small_mono a (fun _ i => real_object m i)
  have k := hc_product m dc (omega_object m) (hc_closed m dc c)
  refine ⟨_,hc_subset m dc k j h.1,?_⟩
  ext x
  rw [roster,im_iff]
  exact ⟨fun ⟨_,i,e⟩ => e ▸ value h i,g x⟩

theorem chart_code (m : ModelsZF D) (dc : DC D) (h : RealCover D (hereditary D) F)
    (u : z ∈ Cantor D) (a : I ∈ CountableIn D (Cantor D)) (b : I.Nonempty)
    (j : R ∈ D) :
    ∃ x ∈ Cantor D, arg D x = z ∧ roster (listing D F x) = I ∧
      relationOf D F x ∈ D ∧ relationOf D F x ⊆ prod I I ∧
      agreesOn (listing D F x) (relationOf D F x) R := by
  obtain ⟨N,v,l⟩ := list_code m dc a b
  have i := (countable_parts a).1
  obtain ⟨S,s,k,t⟩ := Pullback.coded m i i (p := fun x y => pair x y ∈ R) (by model)
  have q := hc_closed m dc (small_mono a (fun _ i => real_object m i))
  have w := hc_pair m dc v (hc_subset m dc (hc_square m dc q) s k)
  obtain ⟨y,e,g⟩ := im_iff.mp (h.2.2 w)
  have p := CodesAD.links m 0 u e
  refine ⟨_,p.1,p.2.2.1,?_⟩
  simp only [listing,relationOf,param,p.2.2.2,g,left_pair,right_pair,agreesOn,l]
  exact ⟨trivial,s,k,fun _ b _ c => (t _ _).trans (and_iff_right b |>.trans (and_iff_right c))⟩

end
end VerificationMaster.Goldberg
