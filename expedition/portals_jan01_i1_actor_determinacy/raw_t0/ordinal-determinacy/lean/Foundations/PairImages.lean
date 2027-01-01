import Foundations.PairOrder

/-! The graph of the list is fixed as soon as ordinal images are fixed. -/
namespace UniversalDet.Foundations.Join
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Iteration
variable {M V K D F : Z} {δ : Ord} {s : OrdinaryTower M δ}

theorem product_image (m : ModelsZF M) (zfc : ChoiceIn M) (j : Image M) (hk : K ∈ M) :
    j.map (prod K K) = prod (j.map K) (j.map K) := by
  have c : Expressible (fun W (v : Fin 2 → Z) =>
      ∀ z ∈ W, z ∈ v 1 ↔ ∃ a ∈ v 0, ∃ b ∈ v 0, z = pair a b) := by firstOrder
  have h : ∀ z ∈ j.target, z ∈ j.map (prod K K) ↔
      ∃ a ∈ j.map K, ∃ b ∈ j.map K, z = pair a b :=
    (c.transfer j.elem m.trans j.trans ![K,prod K K]
      (by intro i; fin_cases i; exact hk; exact m.product hk hk)).mp (fun _ _ => mem_prod)
  ext z
  constructor
  · exact fun k => mem_prod.mpr ((h _ (j.trans _ (j.elem.maps (m.product hk hk)) k)).mp k)
  intro k
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp k
  have u := (target_model ⟨m,zfc⟩ j).1
  exact (h _ (u.ordered (u.trans _ (j.elem.maps hk) hx) (u.trans _ (j.elem.maps hk) hy))).mpr
    ⟨_,hx,_,hy,rfl⟩

theorem Ordered.up (sub : V ⊆ M) (h : Ordered V K (prod K K) D F) :
    Ordered M K (prod K K) D F := by
  refine ⟨h.1,?_⟩
  intro i hi
  obtain ⟨A,ha,u⟩ := h.2 i hi
  exact ⟨_,sub ha,u⟩

theorem Ordered.image (m : ModelsZFC M) (j : Image M) (hk : K ∈ M) (hd : D ∈ M)
    (hf : F ∈ M) (h : Ordered M K (prod K K) D F) :
    Ordered j.target (j.map K) (prod (j.map K) (j.map K)) (j.map D) (j.map F) := by
  rw [← product_image m.1 m.2 j hk]
  exact ((ordered_code (ι := Fin 4) 0 1 2 3).transfer j.elem m.1.trans j.trans ![K,prod K K,D,F]
    (by intro i; fin_cases i; exact hk; exact m.1.product hk hk; exact hd; exact hf)).mp h

theorem fixed (m : ModelsZFC M) (hk : K ∈ M) (hd : D ∈ M) (od : D.IsOrdinal)
    (hf : F ∈ M) (h : Ordered M K (prod K K) D F) (fk : Fixed s K) (fd : Fixed s D) :
    Fixed s F := by
  intro i j
  have a := h.image m (s.images i) hk hd hf
  have b := h.image m (s.images j) hk hd hf
  rw [fk i j,fd i j] at a
  exact canonical (maps_ordinal (s.images j).elem m.1.trans (s.images j).trans hd od) a b

end
end UniversalDet.Foundations.Join
