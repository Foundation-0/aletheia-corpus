import Goldberg.Accessible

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
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

theorem Accessible.truth (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (t : Accessible D X F) {α : Type} (φ : Form α) (v : α → Z → Z)
    (a : Positive D A₀) (u : ∀ i, ContinuousAt D A₀ (v i)) :
    DecideOn D A₀ fun x => Holds X φ (fun i => ev F (v i x)) := by
  induction φ generalizing A₀ with
  | eq i j => exact Cross.pull (p₂ := fun a b => ev F a = ev F b) m t.eq a (u i) (u j)
  | mem i j => exact Cross.pull (p₂ := fun a b => ev F a ∈ ev F b) m t.mem a (u i) (u j)
  | pred i =>
    exact ((decide_eq m a (u i) (u i)).neg).iff fun _ _ _ => iff_of_false (not_not.mpr rfl) id
  | neg _ ih => exact (ih v a u).neg
  | conj _ _ h k => exact (h v a u).and m (k v a u)
  | @ex β ψ ih =>
    let w : Option β → Z → Z := fun i => Option.elim i (param D) (fun j => v j ∘ arg D)
    have h : ∀ i, ContinuousAt D (extend D A₀) (w i) := by
      rintro (_|i)
      · exact param_cont m
      exact (u i).shift m
    apply exists_cover m dc ad t.covers
      (p₂ := fun x y => Holds X ψ (bindVar y fun i => ev F (v i x)))
    apply DecideOn.iff (ih w (extend_pos m a) h)
    intro x _ _
    have e : (fun i => ev F (w i x)) =
        bindVar (ev F (param D x)) (fun i => ev F (v i (arg D x))) := by
      funext i
      cases i <;> rfl
    rw [e]

def hereditary (D : Z) := objects D omegaZ

theorem hereditary_image (m : ModelsZF D) :
    x ∈ hereditary D ↔ ∃ B ∈ D, B.IsTransitive ∧ ImageOf D omegaZ B ∧ x ∈ B :=
  object_image m m.omega_mem

theorem hereditary_truth (m : ModelsZF D) (dc : DC D) (ad : AD D) :
    ∃ F, Accessible D (hereditary D) F ∧ ∀ (α : Type) (φ : Form α) (v : α → Z → Z)
      (A : Z → Prop), Positive D A → (∀ i, ContinuousAt D A (v i)) →
      DecideOn D A fun x => Holds (hereditary D) φ (fun i => ev F (v i x)) := by
  obtain ⟨F,t⟩ := present_objects m dc ad m.omega_mem (natural_bound m).ord (countable m)
  exact ⟨F,t,fun _ φ v _ q => t.truth m dc ad φ v q⟩

end
end VerificationMaster.Goldberg
