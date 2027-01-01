import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A uniform finite gain after summing all choices of active primes.
Choosing exactly 3^r auxiliary bins lets the powerset identity do the sum.
-/
namespace Erdos1183.Fast
open Finset
noncomputable section

def phaseBins (S : Finset ℕ) : ℕ := 3 ^ S.card

def inactive (S A : Finset ℕ) : ℕ := ∏ p ∈ S \ A, p

def factor (S A : Finset ℕ) : ℝ :=
  min 1 (phaseBins S / (4 : ℝ) ^ A.card) / min (phaseBins S : ℝ) (inactive S A)

theorem inactive_pos {S : Finset ℕ} (hS : ∀ p ∈ S, 64 ≤ p) (A : Finset ℕ) :
    0 < inactive S A := by
  exact Finset.prod_pos fun p hp => lt_of_lt_of_le (by decide) (hS p (mem_sdiff.mp hp).1)

theorem factor_nn {S : Finset ℕ} (hS : ∀ p ∈ S, 64 ≤ p) (A : Finset ℕ) :
    0 ≤ factor S A := by
  have hg : 0 < (inactive S A : ℝ) := by exact_mod_cast inactive_pos hS A
  have hm : 0 < (phaseBins S : ℝ) := by unfold phaseBins; positivity
  unfold factor
  positivity

theorem factor_le {S : Finset ℕ} (hS : ∀ p ∈ S, 64 ≤ p) (A : Finset ℕ) :
    factor S A ≤ 1 / (3 : ℝ) ^ S.card +
       (3 : ℝ) ^ S.card * ((∏ _ ∈ A, (1 : ℝ)/4) * ∏ p ∈ S \ A, (p : ℝ)⁻¹) := by
  have hg : 0 < (inactive S A : ℝ) := by exact_mod_cast inactive_pos hS A
  have hp : (∏ p ∈ S \ A, (p : ℝ)⁻¹) = (inactive S A : ℝ)⁻¹ := by
    rw [prod_inv_distrib]
    simp [inactive]
  have hm : (phaseBins S : ℝ) = (3 : ℝ) ^ S.card := by simp [phaseBins]
  have hM : 0 < (3 : ℝ) ^ S.card := by positivity
  unfold factor
  rw [hm, prod_const, hp, div_pow, one_pow]
  rcases le_total ((3 : ℝ)^S.card) (inactive S A : ℝ) with h|h
  · rw [min_eq_left h]
    exact (div_le_div_of_nonneg_right (min_le_left _ _) hM.le).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right h]
    refine (div_le_div_of_nonneg_right (min_le_right _ _) hg.le).trans ?_
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_of_eq
    ring

theorem sum_factor_le {S : Finset ℕ} (hS : ∀ p ∈ S, 64 ≤ p) :
    ∑ A ∈ S.powerset, factor S A ≤ 2 * ((4 : ℝ)/5) ^ S.card := by
  have hprod : (∏ p ∈ S, ((1 : ℝ)/4 + (p : ℝ)⁻¹)) ≤ ((4 : ℝ)/15)^S.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
    intro p hp
    have h : (64 : ℝ) ≤ p := by exact_mod_cast hS p hp
    have ht := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) h
    rw [one_div] at ht
    linarith
  refine (sum_le_sum fun A _ => factor_le hS A).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_powerset,
    ← mul_sum, ← prod_add (fun _ : ℕ => (1 : ℝ)/4) (fun p => (p : ℝ)⁻¹)]
  push_cast
  rw [two_mul]
  apply add_le_add
  · rw [← mul_div_assoc, mul_one, ← div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (3 : ℝ)^S.card)).trans ?_
    rw [← mul_pow]
    norm_num

theorem weighted_sum_le {S : Finset ℕ} (hS : ∀ p ∈ S, 64 ≤ p)
    {n : ℕ} (w : Fin n → Finset ℕ → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hw : ∀ k A, A ⊆ S → w k A ≤ C * factor S A) :
    ∑ k, ∑ A ∈ S.powerset, w k A ≤ n * C * (2 * ((4 : ℝ)/5)^S.card) := by
  calc
    _ ≤ ∑ _ : Fin n, C * (2 * ((4 : ℝ)/5)^S.card) := by
      apply sum_le_sum
      intro k _
      refine (sum_le_sum fun A h => hw k A (mem_powerset.mp h)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_factor_le hS) hc
    _ = _ := by simp [mul_assoc]

end
end Erdos1183.Fast
