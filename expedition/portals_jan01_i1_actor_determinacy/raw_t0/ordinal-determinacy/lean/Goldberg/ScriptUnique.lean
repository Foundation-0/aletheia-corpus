import Goldberg.ScriptTruth

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

theorem serial_rename (ψ : Form α) (f : α → β) (g : β → ℕ) (n : ℕ) :
    serial (Search.Code.rename f ψ) g n = serial ψ (g ∘ f) n := by
  induction ψ generalizing β n with
  | eq i j => rfl
  | mem i j => rfl
  | pred i => rfl
  | neg ψ ih => simp only [Search.Code.rename,serial,ih]
  | conj ψ θ ih jh => simp only [Search.Code.rename,serial,ih,jh]
  | ex ψ ih =>
    simp only [Search.Code.rename,serial,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem option_injection (f : α → ℕ) (t : Function.Injective f)
    (b : ∀ i, f i < n) :
    Function.Injective (fun i => Option.elim i n f) := by
  rintro (_|i) (_|j) h
  · rfl
  · exact ((b j).ne h.symm).elim
  · exact ((b i).ne h).elim
  exact congrArg some (t h)

theorem serial_injective (ψ θ : Form α) (f : α → ℕ) (t : Function.Injective f)
    (b : ∀ i, f i < n) (e : serial ψ f n = serial θ f n) : ψ = θ := by
  induction ψ generalizing n with
  | eq i j =>
    cases θ <;> simp [serial,token_inj] at e
    rw [t e.1,t e.2]
  | mem i j =>
    cases θ <;> simp [serial,token_inj] at e
    rw [t e.1,t e.2]
  | pred i =>
    cases θ <;> simp [serial,token_inj] at e
    rw [t e]
  | neg ψ ih =>
    cases θ <;> simp [serial,token_inj] at e
    rw [ih _ f t b e]
  | conj ψ θ ih jh =>
    cases θ <;> simp [serial,token_inj] at e
    rw [ih _ f t b e.1,jh _ f t b e.2]
  | ex ψ ih =>
    cases θ <;> simp [serial,token_inj] at e
    exact congrArg Form.ex (ih _ _ (option_injection _ t b)
      (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt (b i)) e)

theorem serial_last (ψ : Form (Fin (n+1))) :
    serial (Search.Code.rename lastVar ψ) (fun i => Option.elim i n Fin.val) (n+1) =
      serial ψ Fin.val (n+1) := by
  rw [serial_rename]
  congr 1
  funext i
  induction i using Fin.lastCases <;> simp [lastVar]
end
end VerificationMaster.Goldberg
