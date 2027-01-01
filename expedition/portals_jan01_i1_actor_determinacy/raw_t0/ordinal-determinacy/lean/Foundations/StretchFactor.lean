import Foundations.StretchCofinal

/-! For each already selected initial segment, reflect the whole
graph once more. This yields maps in the height cut with arbitrarily
high targets and agreement on the larger initial segment. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}

theorem factor (m : ModelsZF M) (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (i : I ∈ rankIn M δ) (a : A ∈ rankIn M δ) (b : B ∈ M)
    (h : Maps M omegaZ I A (rankIn M δ) B) (lt : β < δ) :
    ∃ α > β, α < δ ∧ Maps (rankIn M δ) omegaZ I A (rankIn M α) (B ∩ rankIn M α) ∧
      Maps M omegaZ (rankIn M α) (B ∩ rankIn M α) (rankIn M δ) B := by
  obtain ⟨l,d,r,X,hx,Y,hy,G,hg,u,v,c,f,p,q⟩ := h
  obtain rfl := (Poveda.power_iff m hx).mp u
  obtain rfl := (Poveda.power_iff m hy).mp v
  obtain ⟨α,z,η,ζ,j,w,t,ht,e⟩ := view m unb sc
    (max_lt lt (max_lt (rankIn_iff.mp i).2 (rankIn_iff.mp a).2)) (m.ordered b hg)
  obtain ⟨⟨C,hc,rfl⟩,_,hj,rfl⟩ := Magidor.unpack w.elem w.src.trans w.dst.trans ht e
  obtain ⟨ba,k⟩ := max_lt_iff.mp z
  have it := rankIn_iff.mpr ⟨Preserve.low i,(max_lt_iff.mp k).1⟩
  have at' := rankIn_iff.mpr ⟨Preserve.low a,(max_lt_iff.mp k).2⟩
  have iz := Magidor.rise w.low.le it
  have az := Magidor.rise w.low.le at'
  have h := maps_down w.dst (Magidor.rise w.high.le i) w.above (w.elem.maps hj) l
    (fun _ t => d _ t : A ⊆ I) (fun _ t => r _ t : j C ⊆ rankIn M δ) c f p q
  have s : j C ⊆ rankIn M δ := fun _ t => r _ t
  have e' : Maps (rankIn M η) omegaZ I A (rankIn M α) C := by
    apply ((maps_code (0 : Fin 5) 1 2 3 4).transfer w.elem w.src.trans w.dst.trans
      ![omegaZ,I,A,rankIn M α,C] (by
        intro n; fin_cases n; exact w.src.omega_mem; exact iz; exact az; exact w.member; exact hc)).mpr
    change Maps (rankIn M ζ) (j omegaZ) (j I) (j A) (j (rankIn M α)) (j C)
    rw [w.omega,w.fixed _ it,w.fixed _ at',w.image]
    exact h
  refine ⟨_,ba,w.low.trans w.small,?_⟩
  rw [← w.part hc s]
  exact ⟨maps_up w.src (Magidor.cut m sc) w.small.le iz w.member e',w.maps hc s⟩

end
end UniversalDet.Foundations.Stretch
