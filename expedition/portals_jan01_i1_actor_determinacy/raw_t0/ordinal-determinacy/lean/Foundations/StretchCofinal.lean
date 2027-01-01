import Foundations.StretchRank

/-! Arbitrarily high initial segments of an arbitrary subset of
the rank at δ admit full maps back to that subset. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}

namespace View
variable (w : View M δ α η ζ j)
include w

theorem above : rankIn M δ ∈ rankIn M ζ := w.image ▸ w.elem.maps w.member

theorem inner : rankIn M α ∈ rankIn M δ := Magidor.rise w.small.le w.member

theorem pull (a : A ∈ rankIn M η) (s : j A ⊆ rankIn M δ) : A ⊆ rankIn M α := by
  intro x h
  have u := w.src.trans _ a h
  exact (w.elem.mem u w.member).mpr (by rw [w.image]; exact s ((w.elem.mem u a).mp h))

theorem maps (a : A ∈ rankIn M η) (s : j A ⊆ rankIn M δ) :
    Maps M omegaZ (rankIn M α) A (rankIn M δ) (j A) := by
  have x := power w.src w.member
  have y := power w.dst w.above
  have c : Expressible (fun W (r : Fin 2 → Z) => Poveda.PowerStep W (r 0) (r 1)) := by
    unfold Poveda.PowerStep; firstOrder
  have p := (c.transfer w.elem w.src.trans w.dst.trans ![rankIn M α,ambient M (rankIn M α)]
    (by intro i; fin_cases i; exact w.member; exact x)).mp
    ((Poveda.power_iff w.src x).mpr (Simulation.power_eq w.member).symm)
  have e : j (ambient M (rankIn M α)) = ambient M (rankIn M δ) := by
    have r := (Poveda.power_iff w.dst (w.elem.maps x)).mp p
    exact r.trans ((Simulation.power_eq (w.elem.maps w.member)).trans (congrArg (ambient M) w.image))
  refine ⟨w.inner,fun _ h => w.pull a s h,fun _ h => s h,_,Preserve.low x,_,Preserve.low y,_,w.graph,
    (Poveda.power_iff w.model (Preserve.low x)).mpr rfl,(Poveda.power_iff w.model (Preserve.low y)).mpr rfl,
    fun _ h => pair_graphOn.mpr ⟨w.src.trans _ w.member h,(w.fixed _ h).symm⟩,
    pair_graphOn.mpr ⟨w.member,w.image.symm⟩,pair_graphOn.mpr ⟨a,rfl⟩,?_⟩
  rw [← e]
  exact Simulation.ambient w.model w.src w.dst (w.small.trans w.high).le w.elem w.nat x

theorem part (a : A ∈ rankIn M η) (s : j A ⊆ rankIn M δ) :
    A = j A ∩ rankIn M α :=
  trace w.model (Preserve.low w.member) (Preserve.low a) (Preserve.low w.above)
    (Preserve.low (w.elem.maps a)) (rankIn_trans w.model.trans _) (rankIn_trans w.model.trans _)
    (w.maps a s)

end View

theorem cofinal (m : ModelsZF M) (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (b : B ∈ M) (s : B ⊆ rankIn M δ) (lt : β < δ) :
    ∃ α > β, α < δ ∧ Maps M omegaZ (rankIn M α) (B ∩ rankIn M α) (rankIn M δ) B := by
  obtain ⟨α,l,η,ζ,j,w,A,a,rfl⟩ := view m unb sc lt b
  exact ⟨_,l,w.low.trans w.small,by rw [← w.part a s]; exact w.maps a s⟩

end
end UniversalDet.Foundations.Stretch
