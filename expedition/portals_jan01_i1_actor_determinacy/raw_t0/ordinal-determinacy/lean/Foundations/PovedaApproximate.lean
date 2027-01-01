import Foundations.PovedaPredict

/-! Simultaneous prediction from the small-embedding formulation of
supercompactness, without taking a measure as additional input. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

theorem predicts_up (v : ModelsZF (rankIn M ζ)) (hk : K ∈ rankIn M ζ)
    (hu : U ∈ rankIn M ζ) (hi : I ∈ rankIn M ζ) (p : Predicts (rankIn M ζ) K U I F L) :
    Predicts M K U I F L := by
  refine ⟨p.1,?_⟩
  intro X hx ix sx Y hy iy sy
  have x := Cross.subset_in hi hx (fun _ h => ix _ h)
  have y := Cross.subset_in hu hy (fun _ h => iy _ h)
  obtain ⟨_,h,s,k,o,b,q⟩ := p.2 _ x ix ((small_abs v hk x).mpr sx) _ y iy ((small_abs v hk y).mpr sy)
  exact ⟨_,low h,s,(small_abs v hk h).mp k,o,b,q⟩

theorem prediction (m : ModelsZF M) (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hu : U ∈ M) (s : rankIn M κ ⊆ U) (hi : I ∈ M) (hf : F ∈ M) (u : UniqueValues F) :
    ∃ L ∈ M, Predicts M (rankIn M κ) U I F L := by
  have hk := m.rank_mem sk.2.1.1
  obtain ⟨η,ζ,w,_,_,h⟩ := Focus.make m sk unb (Magidor.cut m sk).empty
    (m.ordered (m.ordered hk hu) (m.ordered hi hf))
  obtain ⟨a,b⟩ := w.split h
  obtain ⟨⟨K,k,e⟩,X,x,rfl⟩ := w.split a
  obtain ⟨⟨Y,y,rfl⟩,G,g,rfl⟩ := w.split b
  obtain ⟨L,l,p⟩ := w.predict k e x s y g u
  have q : Predicts (rankIn M ζ) (w.j K) (w.j X) (w.j Y) (w.j G) (w.j L) :=
    ((predicts_code (0 : Fin 5) 1 2 3 4).transfer w.e w.d.trans w.v.trans ![K,X,Y,G,L] (by
      intro j; fin_cases j; exact k; exact x; exact y; exact g; exact l)).mp p
  rw [← e]
  exact ⟨_,low (w.e.maps l),predicts_up w.v (w.e.maps k) (w.e.maps x) (w.e.maps y) q⟩

end
end UniversalDet.Foundations.Poveda
