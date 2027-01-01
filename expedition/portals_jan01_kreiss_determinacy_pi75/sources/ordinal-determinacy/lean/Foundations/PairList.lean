import Foundations.RankTag

/-! A single partial enumeration in the inner model of all pairs
of an index and a measure. There is no global ordinal agreement
assumption and the enumeration need not be unique. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Limit.Packing

theorem liftList (n : ModelsZF J) (hi : I ∈ J) (hx : X ∈ J) (hb : B ∈ J) (hf : F ∈ J)
    (f : Onto X B F) : Lists J (prod I X) (prod I B) := by
  let L := filterPairs (prod (prod I X) (prod I B)) fun p q =>
    ∃ a ∈ I, ∃ x ∈ X, ∃ b ∈ B, p = pair a x ∧ q = pair a b ∧ pair x b ∈ F
  have hl : L ∈ J := by
    let k := fun j : Fin 4 => some (some (some j))
    have p : Expressible (fun _ (v : Option (Option (Option (Fin 4))) → Z) =>
        ∃ a ∈ v (k 0), ∃ x ∈ v (k 1), ∃ b ∈ v (k 2),
          v (some none) = pair a x ∧ v none = pair a b ∧ pair x b ∈ v (k 3)) := by firstOrder
    obtain ⟨φ,hφ⟩ := p
    have hv : InModel J ![I,X,B,F] := by intro w; fin_cases w; exact hi; exact hx; exact hb; exact hf
    have r := n.product (n.product hi hx) (n.product hi hb)
    apply n.filter r _ _ hv φ
    intro x a y b z h
    exact hφ _ n.trans _ (bindVar y (bindVar x (bindVar z ![I,X,B,F])))
      (((hv.cons (n.trans _ r h)).cons a).cons b)
  refine ⟨L,hl,?_,?_⟩
  · intro p q r h k
    obtain ⟨_,a,_,x,_,b,_,e,rfl,t⟩ := pair_filterPairs.mp h
    obtain ⟨_,c,_,y,_,d,_,g,rfl,u⟩ := pair_filterPairs.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (e.symm.trans g)
    exact pair_inj.mpr ⟨rfl,isFunc_unique f.1 t u⟩
  · intro p hp
    obtain ⟨a,ha,b,h,rfl⟩ := mem_prod.mp hp
    obtain ⟨x,k,w⟩ := f.2 _ h
    have ax := pair_mem_prod.mpr ⟨ha,k⟩
    exact ⟨_,ax,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ax,hp⟩,a,ha,x,k,b,h,rfl,rfl,w⟩⟩

theorem pairList {α β : Ord} (n : ModelsZF J) (ha : α.toZFSet ∈ J) (ht : β.toZFSet ∈ J)
    (hb : B ∈ J) (hf : F ∈ J) (f : Onto β.toZFSet B F) :
    ∃ γ : Ord, γ.toZFSet ∈ J ∧ Lists J γ.toZFSet (prod α.toZFSet B) := by
  let γ := max (max α β) Ordinal.omega0
  have hc : (max α β).toZFSet ∈ J := by
    rcases le_total α β with l|l
    · rwa [max_eq_right l]
    · rwa [max_eq_left l]
  have hg : γ.toZFSet ∈ J := by
    unfold γ
    rcases le_total (max α β) Ordinal.omega0 with l|l
    · rw [max_eq_right l]
      exact n.omega_mem
    · rwa [max_eq_left l]
  have l : Lists J γ.toZFSet (prod γ.toZFSet γ.toZFSet) :=
    Limit.Packing.square n hg (le_max_right _ _)
  refine ⟨γ,hg,(l.adjust (fun _ a => a) ?_).chain (liftList n ha ht hb hf f)
    n hg (n.product ha ht) (n.product ha hb)⟩
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
  exact pair_mem_prod.mpr ⟨Limit.Packing.sub ((le_max_left _ _).trans (le_max_left _ _)) hx,
    Limit.Packing.sub ((le_max_right _ _).trans (le_max_left _ _)) hy⟩

end
end UniversalDet.Foundations.Extender
