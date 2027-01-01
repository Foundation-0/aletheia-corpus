import Goldberg.FirstCheck

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}

theorem named_base (r : M.IsTransitive) {p : Z → (α → Z) → Prop} (h : Expressible p) :
    Predicate M R₀ (p M) := by
  obtain ⟨ψ,e⟩ := h
  refine ⟨Empty,inferInstance,Empty.elim,rename Sum.inl ψ,fun i => i.elim,fun i => i.elim,?_⟩
  intro v i
  unfold Holds
  rw [sat_rename]
  exact e _ r _ v i

theorem named_lift (h : Predicate M R₀ p₀) (f : α → β) :
    Predicate M R₀ (fun v => p₀ (v ∘ f)) := by
  obtain ⟨γ,i,c,ψ,a,b,d⟩ := h
  refine ⟨γ,i,c,rename (Sum.map f id) ψ,a,b,?_⟩
  intro v t
  have e : Sum.elim v c ∘ Sum.map f id = Sum.elim (v ∘ f) c := by
    funext j; cases j <;> rfl
  unfold Holds
  rw [sat_rename,e]
  exact d _ (fun _ => t _)

theorem named_and (h : Predicate M R₀ p₀) (k : Predicate M R₀ q₀) :
    Predicate M R₀ (fun v => p₀ v ∧ q₀ v) := by
  obtain ⟨β,i,b,ψ,g,u,l⟩ := h
  obtain ⟨γ,j,c,χ,r,t,w⟩ := k
  refine ⟨β ⊕ γ,inferInstance,Sum.elim b c,
    .conj (rename (Sum.map id Sum.inl) ψ) (rename (Sum.map id Sum.inr) χ),?_,?_,?_⟩
  · rintro (y|y); exact g y; exact r y
  · rintro (y|y); exact u y; exact t y
  intro v a
  have x : Sum.elim v (Sum.elim b c) ∘ Sum.map id Sum.inl = Sum.elim v b := by
    funext y; cases y <;> rfl
  have y : Sum.elim v (Sum.elim b c) ∘ Sum.map id Sum.inr = Sum.elim v c := by
    funext z; cases z <;> rfl
  unfold Holds
  rw [Form.sat,sat_rename,sat_rename,x,y]
  exact and_congr (l v a) (w v a)

theorem named_neg (h : Predicate M R₀ p₀) : Predicate M R₀ (fun v => ¬p₀ v) := by
  obtain ⟨β,i,b,ψ,g,u,l⟩ := h
  exact ⟨β,i,b,.neg ψ,g,u,fun v t => not_congr (l v t)⟩

theorem named_ex {p : Z → (α → Z) → Prop}
    (h : Predicate M R₀ (fun v : Option α → Z => p (v none) (v ∘ some))) :
    Predicate M R₀ (fun v => ∃ x ∈ M, p x v) := by
  obtain ⟨β,i,b,ψ,g,u,l⟩ := h
  let t : Option α ⊕ β → Option (α ⊕ β) := Sum.elim (Option.map Sum.inl) (some ∘ Sum.inr)
  refine ⟨β,i,b,.ex (rename t ψ),g,u,?_⟩
  intro v d
  unfold Holds
  rw [Form.sat]
  apply exists_congr
  intro x
  apply and_congr_right
  intro a
  have e : bindVar x (Sum.elim v b) ∘ t = Sum.elim (bindVar x v) b := by
    funext j; rcases j with ((_|_)|_) <;> rfl
  rw [sat_rename,e]
  exact l _ (Limit.in_bind a d)

end
end VerificationMaster.Goldberg
