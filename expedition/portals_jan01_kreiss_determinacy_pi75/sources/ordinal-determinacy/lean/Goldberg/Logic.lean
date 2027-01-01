import Goldberg.Analytic

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}

theorem DecideOn.iff (a : DecideOn D A₀ p₀) (h : ∀ x ∈ Cantor D, A₀ x → (p₀ x ↔ q₀ x)) :
    DecideOn D A₀ q₀ :=
  ⟨a.1.iff h,a.2.iff (fun x j r => (h x j r).not)⟩

theorem DecideOn.neg (a : DecideOn D A₀ p₀) : DecideOn D A₀ fun x => ¬ p₀ x :=
  ⟨a.2,a.1.iff (fun _ _ _ => not_not.symm)⟩

theorem DecideOn.and (m : ModelsZF D) (a : DecideOn D A₀ p₀) (b : DecideOn D A₀ q₀) :
    DecideOn D A₀ fun x => p₀ x ∧ q₀ x :=
  ⟨a.1.and m b.1,(a.2.or m b.2).iff (by intro _ _ _; tauto)⟩

theorem DecideOn.or (m : ModelsZF D) (a : DecideOn D A₀ p₀) (b : DecideOn D A₀ q₀) :
    DecideOn D A₀ fun x => p₀ x ∨ q₀ x :=
  ⟨a.1.or m b.1,(a.2.and m b.2).iff (by intro _ _ _; tauto)⟩

theorem DecideOn.imp (m : ModelsZF D) (a : DecideOn D A₀ p₀) (b : DecideOn D A₀ q₀) :
    DecideOn D A₀ fun x => p₀ x → q₀ x :=
  (a.neg.or m b).iff (by intro _ _ _; tauto)

theorem decide_eq (m : ModelsZF D) (a : Positive D A₀) (u : ContinuousAt D A₀ f)
    (v : ContinuousAt D A₀ g) : DecideOn D A₀ fun x => f x = g x :=
  ⟨equality m a u v,unequal m a u v⟩

theorem decide_some (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (a : DecideOn D (extend D A₀) (fun x => p₂ (arg D x) (param D x))) :
    DecideOn D A₀ fun x => ∃ y ∈ Cantor D, p₂ x y := by
  refine ⟨some_real m a.1,?_⟩
  apply On.iff (all_real m dc ad (p₂ := fun x y => ¬ p₂ x y) a.2)
  intro x _ _
  simp

theorem decide_all (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (a : DecideOn D (extend D A₀) (fun x => p₂ (arg D x) (param D x))) :
    DecideOn D A₀ fun x => ∀ y ∈ Cantor D, p₂ x y := by
  refine ⟨all_real m dc ad a.1,?_⟩
  apply On.iff (some_real m (p₂ := fun x y => ¬ p₂ x y) a.2)
  intro x _ _
  simp

theorem num_some (m : ModelsZF D) (dc : DC D) (ad : AD D) (q : Positive D A₀)
    (a : DecideOn D (indexed D A₀) (fun x => p₂ (arg D x) (idx D x))) :
    DecideOn D A₀ fun x => ∃ y ∈ omegaZ, p₂ x y := by
  refine ⟨some_number m a.1,?_⟩
  apply On.iff (all_numbers m dc ad q (p₂ := fun x y => ¬ p₂ x y) a.2)
  intro x _ _
  simp

theorem num_all (m : ModelsZF D) (dc : DC D) (ad : AD D) (q : Positive D A₀)
    (a : DecideOn D (indexed D A₀) (fun x => p₂ (arg D x) (idx D x))) :
    DecideOn D A₀ fun x => ∀ y ∈ omegaZ, p₂ x y := by
  refine ⟨all_numbers m dc ad q a.1,?_⟩
  apply On.iff (some_number m (p₂ := fun x y => ¬ p₂ x y) a.2)
  intro x _ _
  simp

end
end VerificationMaster.Goldberg
