import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One prefix bound for a family of spectral multipliers

All lists below end at index n, inclusive. The estimates hold for
arbitrary normed targets. They apply to paths as well as spatial tests.
-/

noncomputable section
open Finset
open scoped BigOperators
namespace CutoffEvents

def variation (a : ℕ → ℝ) (n : ℕ) := |a n| + ∑ j ∈ range n, |a (j+1) - a j|

theorem variation_nonneg (a : ℕ → ℝ) (n : ℕ) : 0 ≤ variation a n :=
  add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem entry (a : ℕ → ℝ) {j n : ℕ} (hj : j ≤ n) : |a j| ≤ variation a n := by
  induction n with
  | zero =>
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [this, variation]
  | succ n ih =>
    by_cases he : j = n + 1
    · rw [he]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
    have lt : j < n + 1 := lt_of_le_of_ne hj he
    refine (ih (Nat.le_of_lt_succ lt)).trans ?_
    have b : |a n| ≤ |a (n+1)| + |a (n+1) - a n| := by
      simpa using abs_sub (a (n+1)) (a (n+1) - a n)
    unfold variation
    rw [sum_range_succ]
    linarith

theorem product (a b : ℕ → ℝ) (n : ℕ) :
    variation (fun j => a j * b j) n ≤ 2 * variation a n * variation b n := by
  let A := variation a n
  let B := variation b n
  have term : ∀ i ∈ range n, |a (i+1) * b (i+1) - a i * b i| ≤
      A * |b (i+1) - b i| + |a (i+1) - a i| * B := by
    intro i hi
    have h := mem_range.mp hi
    rw [show a (i+1) * b (i+1) - a i * b i =
        a (i+1) * (b (i+1) - b i) + (a (i+1) - a i) * b i by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (entry a h) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (entry b h.le) (abs_nonneg _))
  have s := sum_le_sum term
  rw [sum_add_distrib, ← mul_sum, ← sum_mul] at s
  have e := mul_le_mul_of_nonneg_right (entry a (le_refl n)) (abs_nonneg (b n))
  have f := mul_nonneg (abs_nonneg (a n)) (variation_nonneg b n)
  dsimp [A,B,variation] at s e f ⊢
  rw [abs_mul]
  linarith only [s,e,f]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weighted (a : ℕ → ℝ) (x : ℕ → E) (n : ℕ) (C : ℝ)
    (h : ∀ j ≤ n, ‖∑ i ∈ range (j+1), x i‖ ≤ C) :
    ‖∑ i ∈ range (n+1), a i • x i‖ ≤ variation a n * C := by
  rw [sum_range_by_parts, Nat.add_sub_cancel, variation, add_mul, sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h n le_rfl) (abs_nonneg _)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi).le) (abs_nonneg _)

theorem all_weights (x : ℕ → E) (n : ℕ) (C : ℝ)
    (h : ∀ j ≤ n, ‖∑ i ∈ range (j+1), x i‖ ≤ C) :
    ∀ a b : ℕ → ℝ, variation a n ≤ 1 →
    ‖∑ i ∈ range (n+1), (a i * b i) • x i‖ ≤ 2 * variation b n * C := by
  intro a b ha
  have C0 := (norm_nonneg _).trans (h n le_rfl)
  have hprod : variation (fun j => a j * b j) n ≤ 2 * variation b n := by
    apply (product a b n).trans
    linarith only [mul_le_mul_of_nonneg_right ha (variation_nonneg b n)]
  exact (weighted (fun i => a i * b i) x n C h).trans
    (mul_le_mul_of_nonneg_right hprod C0)

#print axioms variation_nonneg
#print axioms entry
#print axioms product
#print axioms weighted
#print axioms all_weights
end CutoffEvents
