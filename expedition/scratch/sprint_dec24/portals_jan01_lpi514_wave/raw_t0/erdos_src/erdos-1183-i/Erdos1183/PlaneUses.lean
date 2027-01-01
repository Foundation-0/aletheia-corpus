import Erdos1183.PlaneLot
import Erdos1183.Tensor

/-! Count observed vector components by the requesting keys. The
sum of the widths, including final coins, is exact for every T. -/
namespace Erdos1183.Near.Remote.Plane
open Finset Law Growth Schedule
open scoped Classical
noncomputable section

variable {W : Type} {D G Ω : Type*} {Λ : G → Type*} {J n : ℕ}
  [Fintype G] [Fintype W] [DecidableEq W] {p : Plane W G Λ D J n}
variable [DecidableEq G] [∀ g, DecidableEq (Λ g)] [∀ g, Fintype (Λ g)]
variable (p : Plane W G Λ D J n) (T : Finset W)

def watch := T.biUnion p.points

def slice (z : Index W Λ) := T.filter (fun w => z ∈ p.points w)

def Uses {β : Type*} (F : Draws W Λ → β) :=
  ∀ x y, (∀ w ∈ T, ∀ j, p.test w j x = p.test w j y) → F x = F y

theorem total_width :
    (∑ z, (p.slice T z).card) = T.card * (Fintype.card G + 1) := by
  calc
    _ = ∑ z : Index W Λ, ∑ w ∈ T, if z ∈ p.points w then 1 else 0 := by
      apply sum_congr rfl
      intro z _
      simp only [← sum_filter,sum_const_zero,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,slice]
    _ = ∑ w ∈ T, (p.points w).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [← sum_filter]
      have h : univ.filter (fun z => z ∈ p.points w) = p.points w := by ext; simp
      simp [h]
    _ = _ := by simp only [count,sum_const,nsmul_eq_mul,Nat.cast_id]

theorem watch_size : (p.watch T).card ≤ T.card*(Fintype.card G+1) :=
  card_biUnion_le.trans_eq (by simp only [count,sum_const,nsmul_eq_mul,Nat.cast_id])

variable {p T} {F : Draws W Λ → ℝ} {β : Type*}

theorem Uses.read {f : Draws W Λ → β} (h : p.Uses T f) :
    Reads (κ := Letter W Λ) (p.watch T) f := by
  intro a b he
  apply h
  intro w hw j
  have hi := he (p.point w j) (mem_biUnion.mpr ⟨w,hw,mem_image_of_mem _ (mem_univ j)⟩)
  cases j with
  | none => exact hi
  | some g => exact congrFun hi w

theorem Uses.letter {f : Draws W Λ → β} (h : p.Uses T f) (z : Sigma Λ) (x : Draws W Λ) :
    Reads (κ := fun _ => Bool) (p.slice T (.inr z)) (fun v : W → Bool =>
      f (Function.update x (.inr z) v)) := by
  intro a b he
  apply h
  intro w hw j
  cases j with
  | none =>
    have hn : (Sum.inl w : Index W Λ) ≠ .inr z := by simp
    exact (Function.update_of_ne hn a x).trans (Function.update_of_ne hn b x).symm
  | some g =>
    change Function.update x (.inr z) a (.inr (p.loc w g)) w =
      Function.update x (.inr z) b (.inr (p.loc w g)) w
    by_cases hh : p.loc w g = z
    · subst z
      have h₁ := Function.update_self (Sum.inr (p.loc w g) : Index W Λ) a x
      have h₂ := Function.update_self (Sum.inr (p.loc w g) : Index W Λ) b x
      exact (congrArg (fun v : W → Bool => v w) h₁).trans
        ((he _ (mem_filter.mpr ⟨hw,mem_image.mpr ⟨some g,mem_univ _,rfl⟩⟩)).trans
          (congrArg (fun v : W → Bool => v w) h₂).symm)
    have hn : (Sum.inr (p.loc w g) : Index W Λ) ≠ .inr z := fun e => hh (Sum.inr.inj e)
    exact congrArg (fun v : W → Bool => v w)
      ((Function.update_of_ne hn a x).trans (Function.update_of_ne hn b x).symm)

end
end Erdos1183.Near.Remote.Plane
