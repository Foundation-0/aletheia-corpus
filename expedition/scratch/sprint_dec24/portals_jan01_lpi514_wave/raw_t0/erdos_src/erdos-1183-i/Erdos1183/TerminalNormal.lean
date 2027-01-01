import Erdos1183.FiniteLaw
import Mathlib.Data.Fintype.Option

/-! Normalize a finite measure of mass at most c by placing its
unused mass at one extra point. -/

namespace Erdos1183.Terminal.Run
open Finset Law
open scoped Classical
noncomputable section

variable {Ω α : Type} [Fintype Ω] {μ : Law Ω} {B E : Set Ω}
variable {c p : ℝ}

def lifted (E : Set Ω) : Set (Option Ω) := {z | ∃ x ∈ E, z = some x}

omit [Fintype Ω] in
@[simp] theorem lift_some {x : Ω} : some x ∈ lifted E ↔ x ∈ E := by simp [lifted]

def liftedX (X : Ω → Finset ℕ) : Option Ω → Finset ℕ
  | none => ∅
  | some x => X x

def normalize (μ : Law Ω) (E : Set Ω) (hc : 0 < c) (he : μ.P E ≤ c) :
    Law (Option Ω) where
  mass
    | none => 1 - μ.P E / c
    | some x => μ.mass x * ind E x / c
  nonneg
    | none => sub_nonneg.mpr (div_le_one_of_le₀ he hc.le)
    | some x => div_nonneg (mul_nonneg (μ.nonneg x) (ind_nn _ _)) hc.le
  total := by
    rw [Fintype.sum_option]
    change 1-μ.P E/c+(∑ x, μ.mass x*ind E x/c) = 1
    simp only [div_eq_mul_inv,← sum_mul]
    exact sub_add_cancel _ _

theorem normal_price (hc : 0 < c) (he : μ.P E ≤ c) (hb : B ⊆ E) :
    (normalize μ E hc he).P (lifted B) = μ.P B/c := by
  unfold Law.P Law.E
  rw [Fintype.sum_option,ind_of_notMem (show (none:Option Ω) ∉ lifted B by simp [lifted]),
    mul_zero,zero_add,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl ?_
  intro x _
  rw [← div_eq_mul_inv]
  by_cases hx : x ∈ B
  · rw [ind_of_mem (show some x ∈ lifted B from lift_some.mpr hx),ind_of_mem hx,mul_one,mul_one]
    change μ.mass x*ind E x/c = _
    rw [ind_of_mem (hb hx),mul_one]
  rw [ind_of_notMem (show some x ∉ lifted B from mt lift_some.mp hx),ind_of_notMem hx,mul_zero,mul_zero,zero_div]

def StableBill (sites : α → Finset ℕ) (fee : α → ℝ) (X : Ω → Finset ℕ)
    (E : Set Ω) (p : ℝ) :=
  ∀ B ⊆ E, ∀ ν : Law (Option Ω),
    (∀ a, ν.P {ω | ω ∈ lifted B ∧ sites a ⊆ liftedX X ω} ≤ fee a) →
    ν.P (lifted B) ≤ p

theorem StableBill.apply {sites : α → Finset ℕ} {fee : α → ℝ} {X : Ω → Finset ℕ}
    (h : StableBill sites fee X E p) (he : μ.P E ≤ c)
    (hr : ∀ a, μ.P {ω | ω ∈ E ∧ sites a ⊆ X ω} ≤ c*fee a) :
    μ.P E ≤ c*p := by
  rcases lt_or_ge 0 c with hc|hc
  · have hp := h E (Set.Subset.refl _) (normalize μ E hc he)
    rw [mul_comm,← div_le_iff₀ hc,← normal_price hc he (Set.Subset.refl E)]
    apply hp
    intro a
    have hb : {ω | ω ∈ lifted E ∧ sites a ⊆ liftedX X ω} =
        lifted {ω | ω ∈ E ∧ sites a ⊆ X ω} := by
      ext x
      cases x <;> simp [lifted,liftedX]
    rw [hb,normal_price (B := {ω | ω ∈ E ∧ sites a ⊆ X ω}) hc he (fun _ hx => hx.1),div_le_iff₀ hc,mul_comm]
    exact hr a
  rw [le_antisymm hc ((μ.P_nn _).trans he),zero_mul]
  exact he.trans hc

end
end Erdos1183.Terminal.Run
