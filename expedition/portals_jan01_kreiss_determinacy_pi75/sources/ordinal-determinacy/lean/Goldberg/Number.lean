import Goldberg.Markers

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}

theorem point_marker (m : ModelsZF D) (j : i ∈ omegaZ) :
    ∃ y ∈ Cantor D, y.Nonempty ∧ firstIn y = i := by
  have o := (natural_bound m).ord
  have d := m.trans _ m.omega_mem j
  have h : ({i} : Z) ⊆ omegaZ := by intro z e; rwa [mem_singleton.mp e]
  have t : ({i} : Z).Nonempty := ⟨i,mem_singleton.mpr rfl⟩
  exact ⟨_,mem_powers.mpr ⟨(show Fn D (fun z => ({z} : Z)) by model).val d,h⟩,t,mem_singleton.mp (Heights.minimum o h t).1⟩

theorem some_number (m : ModelsZF D)
    (a : On D (indexed D A₀) (fun x => p₂ (arg D x) (idx D x))) :
    On D A₀ (fun x => ∃ i ∈ omegaZ, p₂ x i) := by
  have q : On D (extend D A₀) (fun x => (param D x).Nonempty ∧
      p₂ (arg D x) (firstIn (param D x))) :=
    Positive.iff a (by intro x _; exact and_assoc)
  apply On.iff (some_real m (p₂ := fun x y => y.Nonempty ∧ p₂ x (firstIn y)) q)
  intro x _ _
  constructor
  · rintro ⟨y,i,n,t⟩
    have b := (mem_powers.mp i).2
    exact ⟨_,b (Heights.minimum (natural_bound m).ord b n).1,t⟩
  rintro ⟨i,j,t⟩
  obtain ⟨y,l,n,e⟩ := point_marker m j
  exact ⟨_,l,n,by rwa [e]⟩

theorem all_numbers (m : ModelsZF D) (dc : DC D) (ad : AD D) (h : Positive D A₀)
    (a : On D (indexed D A₀) (fun x => p₂ (arg D x) (idx D x))) :
    On D A₀ (fun x => ∀ i ∈ omegaZ, p₂ x i) := by
  have q : On D (extend D A₀) (fun x => (param D x).Nonempty →
      p₂ (arg D x) (firstIn (param D x))) := by
    apply Positive.iff (Positive.or m (zero_index m h) a)
    intro x _
    unfold indexed idx
    tauto
  apply On.iff (all_real m dc ad (p₂ := fun x y => y.Nonempty → p₂ x (firstIn y)) q)
  intro x _ _
  constructor
  · intro u i j
    obtain ⟨y,l,n,e⟩ := point_marker m j
    rw [← e]
    exact u _ l n
  intro u y j n
  have b := (mem_powers.mp j).2
  exact u _ (b (Heights.minimum (natural_bound m).ord b n).1)

end
end VerificationMaster.Goldberg
