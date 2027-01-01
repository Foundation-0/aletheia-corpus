import Goldberg.Paths

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

theorem Assembled.enlarge (h : Assembled D J K A I R) (b : A ⊆ B) :
    Assembled D J K B I R := by
  obtain ⟨i,s,r,t,k,v⟩ := h
  refine ⟨i,s,r,t,k,?_⟩
  intro n f e
  obtain ⟨_,a,w⟩ := v n f e
  exact ⟨_,b a,w⟩

theorem Growing.twin (gr : Growing D J K A) (dc : DC D) (a : p ∈ A) (b : q ∈ A) :
    ∃ I R S, Assembled D J K A I R ∧ Assembled D J K A I S ∧
      region p ⊆ I ∧ region q ⊆ I ∧
      (∀ x ∈ region p, ∀ y ∈ region p, pair x y ∈ R ↔ pair x y ∈ claims p) ∧
      (∀ x ∈ region q, ∀ y ∈ region q, pair x y ∈ S ↔ pair x y ∈ claims q) := by
  obtain ⟨f,g,u,v,e,t,i,j⟩ := gr.synchronize dc a b
  obtain ⟨B,_,m,d,h,c⟩ := u.on_path gr
  obtain ⟨C,_,n,l,w,s⟩ := v.on_path gr
  have r := h.assemble c
  have y := w.assemble s
  have p' := (m _).mpr ⟨0,e⟩
  have q' := (n _).mpr ⟨0,t⟩
  have z := parallel_regions (J := J) n m j
  have k : terrain J C = terrain J B := subset_antisymm z (parallel_regions m n i)
  rw [k] at y
  exact ⟨_,_,_,r.enlarge d,y.enlarge l,h.covers p',fun _ a => z (w.covers q' a),
    fun _ a _ b => h.observed_at c p' a b,fun _ a _ b => w.observed_at s q' a b⟩

theorem Growing.glue (gr : Growing D J K A) (dc : DC D)
    (h : ∀ I R S, Assembled D J K A I R → Assembled D J K A I S → R = S) :
    Assembled D J K A (terrain J A) (dataSet J A) := by
  apply gr.assemble
  intro p a q b
  obtain ⟨I,R,S,r,s,_,_,c,d⟩ := gr.twin dc a b
  obtain rfl := h _ _ _ r s
  exact fun _ u v _ e j => (c _ u _ e).symm.trans (d _ v _ j)

end
end VerificationMaster.Goldberg
