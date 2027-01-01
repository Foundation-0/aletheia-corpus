import Erdos1183.Rank
import Mathlib.Analysis.Asymptotics.Theta

namespace Erdos1183
open Asymptotics Filter

def erdos_1183.parts.i.answer : ℕ → ℝ := fun n => n

/-- The lower asymptotic direction holds unconditionally. -/
theorem lower_asymptotic :
    erdos_1183.parts.i.answer =O[atTop] (fun n : ℕ => (f n : ℝ)) := by
  apply IsBigO.of_bound 2
  exact Eventually.of_forall (fun n => by
    change ‖(n : ℝ)‖ ≤ 2 * ‖(f n : ℝ)‖
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h : n ≤ 2 * f n := le_trans (Nat.le_succ _) (double_f n)
    exact_mod_cast h)

/-- This implication isolates the uniform upper bound as the only remaining target. -/
theorem theta_of_linear (h : ∃ C : ℕ, ∀ n, f n ≤ C * (n+1)) :
    (fun n : ℕ => (f n : ℝ)) =Θ[atTop] erdos_1183.parts.i.answer := by
  obtain ⟨C,hC⟩ := h
  refine ⟨IsBigO.of_bound (↑(C * 2) : ℝ) ?_,lower_asymptotic⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change ‖(f n : ℝ)‖ ≤ (↑(C*2) : ℝ) * ‖(n : ℝ)‖
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h' : f n ≤ C * 2 * n := by
    rw [Nat.mul_assoc]
    exact (hC n).trans (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast h'

theorem theta_of_words (h : LinearWords) :
    (fun n : ℕ => (f n : ℝ)) =Θ[atTop] erdos_1183.parts.i.answer :=
  theta_of_linear (linear_of_words h)

end Erdos1183
