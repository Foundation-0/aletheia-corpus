import Foundations.PovedaLayers

/-! Projecting simultaneous choices through a small elementary
embedding. The source rank and its image need not have equal height. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

theorem small_abs (m : ModelsZF (rankIn M ζ)) (hk : K ∈ rankIn M ζ) (hs : S ∈ rankIn M ζ) :
    SmallSet (rankIn M ζ) K S ↔ SmallSet M K S := by
  constructor
  · exact fun ⟨_,x,_,y,p⟩ => ⟨_,x,_,low y,p⟩
  rintro ⟨_,x,_,y,p⟩
  exact ⟨_,x,_,Cross.subset_in (m.product (m.trans _ hk x) hs) y p.1.1,p⟩

namespace Focus
variable (w : Focus M κ η ζ)
include w

theorem seed_small (hk : K ∈ rankIn M η) (e : w.j K = rankIn M κ)
    (hu : U ∈ rankIn M η) :
    imageSupport w.j U ∈ rankIn M ζ ∧
      SmallSet (rankIn M ζ) (w.j K) (imageSupport w.j U) := by
  have u := w.e.maps hu
  have a := w.graph_in hu
  obtain ⟨h,s⟩ := direct_mem w.m (low hu) (low u) a (w.acts hu)
  have l : U ∈ w.j K := by rw [e]; exact Magidor.rise w.small.le hu
  have x := w.v.trans _ (w.e.maps hk) l
  exact ⟨Cross.subset_in u h s,_,l,_,Cross.subset_in (w.v.product x u) a (w.acts hu).1,
    direct_onto _ _⟩

theorem small_image (hk : K ∈ rankIn M η) (e : w.j K = rankIn M κ)
    (hs : S ∈ rankIn M η) (t : SmallSet (rankIn M η) K S) :
    w.j S = imageSupport w.j S := by
  obtain ⟨X,hx,f,hf,p⟩ := t
  have x := w.d.trans _ hk hx
  have y : w.j X ∈ rankIn M κ := by rw [← e]; exact (w.e.mem x hk).mp hx
  have z := w.back _ x y
  have c : Expressible (fun _ (v : Fin 3 → Z) => Onto (v 0) (v 1) (v 2)) := by
    unfold Onto
    firstOrder
  have q : Onto (w.j X) (w.j S) (w.j f) :=
    (c.transfer w.e w.d.trans w.v.trans ![X,S,f] (by
      intro j; fin_cases j; exact x; exact hs; exact hf)).mp p
  ext a
  refine ⟨?_,fun h => Persist.seed_in w.d w.image hs h⟩
  intro h
  obtain ⟨i,hi,b⟩ := q.2 _ h
  have l : i ∈ X := z ▸ hi
  have k := w.d.trans _ x l
  obtain ⟨u,o,_⟩ := p.1.2 _ l
  have j := w.e.entry w.d.trans w.v.trans hf o
  have h' : w.j i ∈ rankIn M κ := rankIn_trans w.m.trans κ _ y ((w.e.mem k x).mp l)
  rw [w.back _ k h'] at j
  exact mem_range.mpr ⟨⟨_,(pair_mem_prod.mp (p.1.1 o)).2⟩,isFunc_unique q.1 j b⟩

end Focus
end
end UniversalDet.Foundations.Poveda
