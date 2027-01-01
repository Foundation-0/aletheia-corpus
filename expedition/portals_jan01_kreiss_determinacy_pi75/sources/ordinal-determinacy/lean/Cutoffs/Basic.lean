import Boundary.Theta
import Boundary.Wellorders
import Comparison.CardinalNormal

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

theorem word : F ∈ sequences D X ↔ F ∈ D ∧ IsFunc omegaZ X F := by
  rw [sequences,mem_sep,mem_inter]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨mem_powerset.mpr h.2.1,h.1⟩,h.2⟩⟩

theorem word_sub (s : X ⊆ Y) : sequences D X ⊆ sequences D Y := by
  intro f a
  obtain ⟨hf,b,c⟩ := word.mp a
  refine word.mpr ⟨hf,?_,c⟩
  intro z t
  obtain ⟨x,h,y,k,rfl⟩ := mem_prod.mp (b t)
  exact pair_mem_prod.mpr ⟨h,s k⟩

theorem total (m : ModelsZF D) (hi : I ∈ D) (hx : X ∈ D) (ne : X.Nonempty)
    (l : Lists D I X) : ImageOf D I X := by
  obtain ⟨_,hf,u,c⟩ := l
  obtain ⟨F,h,f,s⟩ := UniversalDet.Columns.total m hi hx ne hf u c
  refine ⟨_,h,f,?_⟩
  intro y a
  obtain ⟨x,b,e⟩ := s _ a
  exact ⟨_,b,ev_eq (isFunc_iff.mp f).2.1 e⟩

theorem lists_fn (m : ModelsZF D) (hi : I ∈ D) {f : Z → Z} (a : Fn D f)
    (s : ∀ x ∈ X, ∃ i ∈ I, f i = x) : Lists D I X := by
  refine ⟨_,graph_mem m hi a,fun _ _ _ u v =>
    (pair_graphOn.mp u).2.trans (pair_graphOn.mp v).2.symm,?_⟩
  intro x h
  obtain ⟨i,k,rfl⟩ := s _ h
  exact ⟨_,k,pair_graphOn.mpr ⟨k,rfl⟩⟩

theorem lower (m : ModelsZF D) (hi : I ∈ D) (hx : X ∈ D) (ne : X.Nonempty) (s : X ⊆ I) :
    ImageOf D I X := total m hi hx ne ((Lists.idle m hi).adjust (fun _ k => k) s)

theorem first (o : I.IsOrdinal) (s : A ⊆ I) (ne : A.Nonempty) :
    firstIn A ∈ A ∧ ∀ x ∈ A, x ∉ firstIn A := by
  obtain ⟨x,hx,k⟩ := ZFSet.mem_wf.has_min {z | z ∈ A} ne
  have e : firstIn A = x := by
    apply singleton_union hx
    intro y hy
    rcases (o.mem (s hy)).mem_trichotomous (o.mem (s hx)) with a|a|a
    · exact (k y hy a).elim
    · subst y; exact iff_of_true (fun z b c => k z c b) rfl
    · exact ⟨fun h => (h x a hx).elim,fun q => (mem_irrefl _ (q ▸ a)).elim⟩
  rw [e]
  exact ⟨hx,fun y hy => k y hy⟩

theorem invert (m : ModelsZF D) (hi : I ∈ D) (o : I.IsOrdinal) (hx : X ∈ D)
    (l : Lists D I X) : Emb D X I := by
  obtain ⟨F,hf,u,c⟩ := l
  let f (x : Z) := firstIn (I.sep fun i => pair i x ∈ F)
  have t (x : Z) (a : x ∈ X) : f x ∈ I ∧ pair (f x) x ∈ F := by
    obtain ⟨i,b,k⟩ := c _ a
    exact mem_sep.mp (first o (A := I.sep fun i => pair i x ∈ F) sep_subset
      ⟨i,mem_sep.mpr ⟨b,k⟩⟩).1
  apply emb_of_fn m hx (q := f) (by unfold f firstIn; model) (fun _ a => (t _ a).1)
  intro x a y b e
  exact u (t _ a).2 (e.symm ▸ (t _ b).2)

theorem graph_ext (f : IsFunc I X F) (g : IsFunc I Y G)
    (h : ∀ i ∈ I, ev F i = ev G i) : F = G := by
  ext z
  constructor
  · intro a
    obtain ⟨i,b,x,_,rfl⟩ := mem_prod.mp (f.1 a)
    rw [← ev_eq (isFunc_iff.mp f).2.1 a,h _ b]
    exact entry g b
  intro a
  obtain ⟨i,b,x,_,rfl⟩ := mem_prod.mp (g.1 a)
  rw [← ev_eq (isFunc_iff.mp g).2.1 a,← h _ b]
  exact entry f b

theorem image_onto : ImageOf D X Y ↔ ∃ F ∈ D, Onto X Y F := by
  refine ⟨?_,?_⟩
  · rintro ⟨F,hf,f,s⟩
    refine ⟨F,hf,f,?_⟩
    intro y a
    obtain ⟨x,b,rfl⟩ := s _ a
    exact ⟨_,b,entry f b⟩
  rintro ⟨F,hf,f,s⟩
  refine ⟨F,hf,f,?_⟩
  intro y a
  obtain ⟨x,b,k⟩ := s _ a
  exact ⟨_,b,ev_eq (isFunc_iff.mp f).2.1 k⟩

end
end UniversalDet.Cutoffs
