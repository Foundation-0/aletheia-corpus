import Intrinsic.Hit
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}


theorem Witness.image (h : Witness D I U X F) (m : ModelsZF D) (u : IsMeasure D I U)
    (_hx : X ∈ D) (_hy : Y ∈ D) (hg : G ∈ D) (g : Onto X Y G) :
    Witness D I U Y (graphOn I fun i => im (ev F i) (ev G)) := by
  have a := h.internal
  have fn : Fn D (fun i => im (ev F i) (ev G)) := by
    apply Tm.image (q := fun _ => ev G) m <;> model
  refine makeWitness m u fn ?_ ?_ ?_
  · intro i k y b
    obtain ⟨x,e,rfl⟩ := im_iff.mp b
    exact value g.1 ((h.parts k).2 e)
  · intro y b
    obtain ⟨x,e,k⟩ := g.2 y b
    exact (h.cover x e).mono u fun _ _ l =>
      im_iff.mpr ⟨x,l,ev_eq (isFunc_iff.mp g.1).2.1 k⟩
  intro A b _ sub large
  let r i := (ev F i).sep fun x => ev G x ∈ ev A i
  have e : AE U fun i => (r i).Nonempty := by
    apply large.mono u
    rintro i k ⟨y,l⟩
    obtain ⟨x,t,rfl⟩ := im_iff.mp (sub i k l)
    exact ⟨_,mem_sep.mpr ⟨t,l⟩⟩
  obtain ⟨x,k,w⟩ := h.use m u (f := r) (by unfold r; model) (fun _ _ => sep_subset) e
  exact ⟨_,value g.1 k,w.mono u fun _ _ l => (mem_sep.mp l).2⟩

theorem R.image (h : R D I U X) (m : ModelsZF D) (u : IsMeasure D I U)
    (hx : X ∈ D) (hy : Y ∈ D) (hf : F ∈ D) (f : Onto X Y F) : R D I U Y := by
  obtain ⟨_,w⟩ := h
  exact ⟨_,w.image m u hx hy hf f⟩

theorem Witness.square (h : Witness D I U Y F) (m : ModelsZF D) (u : IsMeasure D I U)
    (hy : Y ∈ D) : Witness D I U (prod Y Y) (graphOn I fun i => prod (ev F i) (ev F i)) := by
  have a := h.internal
  refine makeWitness m u (by model) ?_ ?_ ?_
  · intro i k z b
    obtain ⟨x,e,y,t,rfl⟩ := mem_prod.mp b
    exact pair_mem_prod.mpr ⟨(h.parts k).2 e,(h.parts k).2 t⟩
  · intro z b
    obtain ⟨x,e,y,t,rfl⟩ := mem_prod.mp b
    exact ((h.cover x e).and u (h.cover y t)).mono u fun _ _ l => pair_mem_prod.mpr l
  intro A b _ sub large
  let r i := (ev F i).sep fun x => ∃ y ∈ ev F i, pair x y ∈ ev A i
  have e : AE U fun i => (r i).Nonempty := by
    apply large.mono u
    rintro i k ⟨z,l⟩
    obtain ⟨x,t,y,p,rfl⟩ := mem_prod.mp (sub i k l)
    exact ⟨_,mem_sep.mpr ⟨t,y,p,l⟩⟩
  obtain ⟨x,k,w⟩ := h.use m u (f := r) (by unfold r; model) (fun _ _ => sep_subset) e
  have hx := m.trans _ hy k
  let q i := (ev F i).sep fun y => pair x y ∈ ev A i
  have f : AE U fun i => (q i).Nonempty := by
    apply w.mono u
    intro i _ l
    obtain ⟨y,t,p⟩ := (mem_sep.mp l).2
    exact ⟨_,mem_sep.mpr ⟨t,p⟩⟩
  obtain ⟨y,t,p⟩ := h.use m u (f := q) (by unfold q; model) (fun _ _ => sep_subset) f
  exact ⟨_,pair_mem_prod.mpr ⟨k,t⟩,p.mono u fun _ _ l => (mem_sep.mp l).2⟩

theorem R.square (h : R D I U Y) (m : ModelsZF D) (u : IsMeasure D I U) (hy : Y ∈ D) :
    R D I U (prod Y Y) := by
  obtain ⟨_,w⟩ := h
  exact ⟨_,w.square m u hy⟩

theorem R.empty (m : ModelsZF D) (u : IsMeasure D I U) : R D I U ∅ := by
  have e := m.empty
  refine ⟨_,makeWitness m u (f := fun _ => ∅) (by model) (fun _ _ _ h => h)
    (fun _ b => (notMem_empty _ b).elim) ?_⟩
  intro A _ _ s k
  obtain ⟨_,i,_,h⟩ := k.get u
  exact (notMem_empty _ (s _ i h)).elim

end
end UniversalDet.Intrinsic
