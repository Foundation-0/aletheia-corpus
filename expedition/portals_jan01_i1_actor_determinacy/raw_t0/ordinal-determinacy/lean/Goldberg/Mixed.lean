import Goldberg.Inputs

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

theorem mixed_truth (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (t : Accessible D (hereditary D) F) {α : Type} (φ : Form α) (v : α → Z → Z)
    (a : Positive D A₀) (u : ∀ i, InputAt D F A₀ (v i)) :
    DecideOn D A₀ fun x => Holds (hereditary D) φ (fun i => v i x) := by
  induction φ generalizing A₀ with
  | eq i j => exact (u i).binary m dc ad t a (u j) (p₂ := Eq) t.eq
  | mem i j => exact (u i).binary m dc ad t a (u j) (p₂ := fun a b => a ∈ b) t.mem
  | pred i =>
    have e := identity_real D A₀
    exact ((decide_eq m a e e).neg).iff fun _ _ _ => iff_of_false (not_not.mpr rfl) id
  | neg _ ih => exact (ih v a u).neg
  | conj _ _ h k => exact (h v a u).and m (k v a u)
  | @ex β ψ ih =>
    let w : Option β → Z → Z := fun i =>
      Option.elim i (fun x => ev F (param D x)) (fun j => v j ∘ arg D)
    have h : ∀ i, InputAt D F (extend D A₀) (w i) := by
      rintro (_|i)
      · exact .inr ⟨_,param_cont m,fun _ => rfl⟩
      exact (u i).shift m
    apply exists_cover m dc ad t.covers
      (p₂ := fun x y => Holds (hereditary D) ψ (bindVar y fun i => v i x))
    apply DecideOn.iff (ih w (extend_pos m a) h)
    intro x _ _
    have e : (fun i => w i x) =
        bindVar (ev F (param D x)) (fun i => v i (arg D x)) := by
      funext i
      cases i <;> rfl
    rw [e]

theorem mixed_predicate (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (t : Accessible D (hereditary D) F) {α : Type} {P : Z → (α → Z) → Prop}
    (p : Expressible P) (v : α → Z → Z)
    (a : Positive D A₀) (u : ∀ i, InputAt D F A₀ (v i)) :
    DecideOn D A₀ fun x => P (hereditary D) (fun i => v i x) := by
  obtain ⟨φ,r⟩ := p
  apply (mixed_truth m dc ad t φ v a u).iff
  intro x j h
  exact r _ (objects_trans m m.omega_mem) _ _ (fun i => (u i).in_hc m t j h)

theorem hc_project (m : ModelsZF D) (dc : DC D) (ad : AD D)
    {α : Type} {P : Z → (α → Z) → Prop} (p : Expressible P)
    (v : α → Z → Z) (a : Positive D A₀) (u : ∀ i, ContinuousAt D A₀ (v i)) :
    DecideOn D A₀ fun x => P (hereditary D) (fun i => v i x) := by
  obtain ⟨_,e,_⟩ := hereditary_truth m dc ad
  exact mixed_predicate m dc ad e p v a fun i => .inl (u i)

end
end VerificationMaster.Goldberg
