import Foundations.PovedaFocus

/-! Combine requests on a reflecting range. A small ground set can
be included in its entirety by requesting its enumeration. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def Requested (M : Z) (κ : Ord) (S : Z) :=
  ∃ v ∈ M, ∀ η ζ, ∀ w : Focus M κ η ζ, w.Hit v → ∀ x ∈ S, w.Hit x

theorem Requested.point (h : x ∈ M) : Requested M κ {x} :=
  ⟨_,h,fun _ _ _ k _ e => (mem_singleton.mp e).symm ▸ k⟩

theorem Requested.both (m : ModelsZF M) (h : Requested M κ S) (k : Requested M κ T) :
    Requested M κ (S ∪ T) := by
  obtain ⟨x,hx,l⟩ := h
  obtain ⟨y,hy,r⟩ := k
  refine ⟨_,m.ordered hx hy,?_⟩
  intro η ζ w e z hz
  exact (mem_union.mp hz).elim (l _ _ w (w.split e).1 _) (r _ _ w (w.split e).2 _)

theorem Requested.count (m : ModelsZF M) (h : D ∈ CountableIn M U) (hu : U ∈ M) :
    Requested M κ D := by
  refine ⟨_,m.ordered hu (countable_parts h).1,?_⟩
  intro η ζ w v x hx
  obtain ⟨⟨Y,hy,rfl⟩,b,hb,rfl⟩ := w.split v
  have a : b ∈ CountableIn (rankIn M η) Y :=
    (w.e.mem hb (countable_in w.d hy)).mpr (by rw [w.count hy]; exact h)
  have eq : w.j b = imageSupport w.j b := countable_image w.d w.image a
  rw [eq] at hx
  obtain ⟨i,rfl⟩ := mem_range.mp hx
  exact ⟨_,w.d.trans _ hb i.property,rfl⟩

theorem SmallSet.request (m : ModelsZF M) (hs : S ∈ M) (h : SmallSet M (rankIn M κ) S) :
    Requested M κ S := by
  obtain ⟨X,hx,f,hf,k⟩ := h
  refine ⟨_,m.ordered (low hx) (m.ordered hs hf),?_⟩
  intro η ζ w v x h
  obtain ⟨i,hi,l⟩ := k.2 _ h
  obtain ⟨a,b⟩ := w.split v
  obtain ⟨xm,e⟩ := w.down a hx
  obtain ⟨⟨Y,hy,rfl⟩,F,hF,rfl⟩ := w.split b
  have c : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
  have u : IsFunc X Y F :=
    (c.transfer w.e w.d.trans w.v.trans ![X,Y,F] (by
      intro i; fin_cases i; exact xm; exact hy; exact hF)).mpr (by
        change IsFunc (w.j X) (w.j Y) (w.j F)
        rw [e]; exact k.1)
  obtain ⟨y,g,_⟩ := u.2 _ hi
  have a' := w.e.entry w.d.trans w.v.trans hF g
  have ii := w.d.trans _ xm hi
  have ik : w.j i ∈ rankIn M κ :=
    rankIn_trans m.trans κ _ hx (by rw [← e]; exact (w.e.mem ii xm).mp hi)
  rw [w.back _ ii ik] at a'
  exact ⟨_,w.d.trans _ hy (pair_mem_prod.mp (u.1 g)).2,isFunc_unique k.1 a' l⟩

theorem Focus.club (w : Focus M κ η ζ) (hx : X ∈ rankIn M η) (hc : C ∈ rankIn M η)
    (l : ClosedUnbounded M (w.j X) (w.j C)) : ClosedUnbounded M X C := by
  have t := same_club w.v low (fun _ h => h) (old w.v) (fun _ _ _ h => h)
    (w.e.maps hx) l (w.e.maps hc)
  have k := (ClubCode.club_code (0 : Fin 3) 1 2).transfer w.e w.d.trans w.v.trans
    ![omegaZ,X,C] (by intro i; fin_cases i; exact w.d.omega_mem; exact hx; exact hc)
  have d := (ClubCode.club w.d hx hc).mp (k.mpr (by
    change ClubCode.Club (rankIn M ζ) (w.j omegaZ) (w.j X) (w.j C)
    rw [w.omega]
    exact (ClubCode.club w.v (w.e.maps hx) (w.e.maps hc)).mpr t))
  exact same_club w.d (fun _ h => h) low (fun _ _ _ h => h) (old w.d) hx d (low hc)

end
end UniversalDet.Foundations.Poveda
