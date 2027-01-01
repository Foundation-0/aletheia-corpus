import Erdos1183.CleanCorrect

/-!
Positive support and nonnegative query bounds under finite deterministic
postprocessing. Several old histories may yield the same stored record.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]

def transport (μ : Law Ω) (f : Ω → Ξ) : Law Ξ where
  mass y := ∑ x, if f x = y then μ.mass x else 0
  nonneg y := sum_nonneg fun x _ => by split; exact μ.nonneg _; exact le_rfl
  total := by
    rw [sum_comm]
    simpa using μ.total

theorem transport_E (μ : Law Ω) (f : Ω → Ξ) (g : Ξ → ℝ) :
    (transport μ f).E g = μ.E (fun x => g (f x)) := by
  simp only [E,transport,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem transport_preimage {μ : Law Ω} {f : Ω → Ξ} {y : Ξ}
    (h : 0 < (transport μ f).mass y) : ∃ x, 0 < μ.mass x ∧ f x = y := by
  by_contra! hn
  apply (not_le.mpr h)
  apply sum_nonpos
  intro x _
  split
  · next he => exact le_of_not_gt fun hp => hn x hp he
  · exact le_rfl

theorem supported (μ : Law Ω) : ∃ x, 0 < μ.mass x := by
  by_contra! hn
  have h : ∑ x, μ.mass x ≤ 0 := sum_nonpos fun x _ => hn x
  rw [μ.total] at h
  exact not_le.mpr zero_lt_one h

end
end Erdos1183.Near
