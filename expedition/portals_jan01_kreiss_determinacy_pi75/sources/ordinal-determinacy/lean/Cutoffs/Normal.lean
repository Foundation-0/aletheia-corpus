import Cutoffs.Normalize

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

theorem normal_of_hit (m : ModelsZF D) (o : I.IsOrdinal) (u : IsMeasure D I U)
    (w : Intrinsic.Witness D I U I (graphOn I id)) : OrdNormal D I U := by
  have hi := dom u
  refine ⟨u,?_,?_⟩
  · intro x a
    have hx := m.trans _ hi a
    exact ((w.cover x a).mono u fun i b => by rw [ev_graph b]; exact id).closed m u (by model)
  intro F hf f
  let bad (i : Z) := i.sep fun x => i ∉ ev F x
  have small : ¬ AE U (fun i => ∃ x ∈ bad i, x = x) := by
    intro t
    obtain ⟨x,a,e⟩ := w.use m u (f := bad) (by unfold bad; model)
      (fun _ b => by rw [ev_graph b]; exact sep_subset)
      (t.mono u fun _ _ ⟨_,k,_⟩ => ⟨_,k⟩)
    obtain ⟨i,_,b,c⟩ := (e.and u (.of_mem (value f a))).get u
    exact (mem_sep.mp b).2 c
  have h := AE.other small m u (by unfold bad; model)
  have hu := u.internal
  apply AE.closed (p := fun i => ∀ x ∈ i, ∃ A ∈ U, pair x A ∈ F ∧ i ∈ A) _ m u (by model)
  refine h.mono u fun i a t x b =>
    ⟨_,value f (o.mem_trans b a),entry f (o.mem_trans b a),?_⟩
  exact Classical.byContradiction fun k => t ⟨_,mem_sep.mpr ⟨b,k⟩,rfl⟩

theorem normalization (m : ModelsZF D) (dc : DC D) (o : I.IsOrdinal)
    (u : IsMeasure D I U) (np : ∀ x ∈ I, ({x} : Z) ∉ U) (complete : CompleteBelow D I U) :
    ∃ F ∈ D, IsFunc I I F ∧ ¬ ConstantOn U (ev F) ∧
      (∀ G ∈ D, IsFunc I I G → (AE U fun i => ev G i ∈ ev F i) → ConstantOn U (ev G)) ∧
      let L := push D I U (ev F)
      OrdNormal D I L ∧ Intrinsic.Witness D I L I (graphOn I id) := by
  obtain ⟨F,f,n,min,l,w⟩ := Normalize.normalized m dc o u np complete
  obtain ⟨hf,r⟩ := Normalize.mapping.mp f
  refine ⟨_,hf,r,n,?_,normal_of_hit m o l w,w⟩
  intro G hg g h
  exact min G (Normalize.mapping.mpr ⟨hg,g⟩) h

end
end UniversalDet.Cutoffs
