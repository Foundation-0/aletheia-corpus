import Literature.Collection
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback


/-- The image of the factor map contains every class taking values in
a ground set with an internal ordinal index. -/
theorem descend_index (h : Source D I U P G) (l : L ∈ D) (k : K ∈ D) (d : F ∈ D)
    (idx : Index L K F) (a : Unary D) (good : AE G fun x => a x ∈ L) :
    ∃ H ∈ D, IsFunc I L H ∧ AE G fun x => a x = ev H (ev P x) := by
  have m := h.zf
  have v := h.base
  have t := a.code
  obtain ⟨A,u,w⟩ := good
  obtain ⟨z,hz⟩ := h.hits u
  have z' := w _ hz
  have old := m.trans _ l z'
  let r := fun x => if a x ∈ L then ev F (a x) else ev F (a z)
  have g : Fn D r := by unfold r; model
  have s (x) (_ : x ∈ Cantor D) : r x ∈ K := by
    unfold r
    split
    · exact value idx.fn ‹_›
    exact value idx.fn z'
  obtain ⟨Y,y,f,B,b,e⟩ := lift m v h.old h.fn h.gen k idx.ord g s
  have q := idx.decode_fn (I := I) (isFunc_iff.mp f).2.1 z'
  obtain ⟨C,c,j,j'⟩ := h.gen.directed _ u _ b
  refine ⟨_,decode_in m (dom v) l k d y old,q,_,c,?_⟩
  intro x hx
  have z := w _ (j hx)
  have b := value h.fn ((h.parts c).2 hx)
  apply Eq.symm
  apply ev_eq (isFunc_iff.mp q).2.1
  apply decode_value b z
  have eq := e _ (j' hx)
  unfold r at eq
  simp only [show a x ∈ L from z,ite_true] at eq
  exact ⟨_,value idx.fn z,by rw [eq]; exact entry f b,entry idx.fn z⟩

theorem descend_measures (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (i : I ∈ K) (h : Source D I U P G)
    (a : Unary D) (good : AE G fun x => IsMeasure D I (a x)) :
    ∃ H, Family D I I H ∧ AE G fun x => a x = ev H (ev P x) := by
  obtain ⟨_,_,_,k,_,d,idx,_⟩ := Reduction.indices w lr ad t i (h.base.nonempty h.base.unit)
  obtain ⟨A,r,s⟩ := good
  obtain ⟨H,y,f,g⟩ := descend_index h (measures_internal h.zf (dom h.base))
    k d idx a ⟨_,r,fun _ j => measures_iff.mpr (s _ j)⟩
  exact ⟨H,⟨y,f⟩,g⟩

end Pullback

end
end UniversalDet.Literature
