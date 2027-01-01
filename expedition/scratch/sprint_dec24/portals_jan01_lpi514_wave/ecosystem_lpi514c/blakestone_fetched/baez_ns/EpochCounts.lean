import ControlCost
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-!
# Counts on shrinking spatial scales

Finite and limiting implications in the paper on the initial trace.
The smallness test and uniform integrability of the rescaled energies
are analytic inputs. The matrix need not be a convolution.
-/

open Filter Topology
open scoped BigOperators
noncomputable section
namespace EpochCounts
variable {ι : Type*}

def step (a : ℝ) := max 0 (3*a/2-1)

theorem five_steps (a : ℝ) (ha : a ≤ 5/3) :
    step (step (step (step (step a)))) = 0 := by
  have m {x y : ℝ} (h : x ≤ y) : step x ≤ step y :=
    max_le_max le_rfl (by linarith)
  have top := m (m (m (m (m ha))))
  have e : step (step (step (step (step (5/3))))) = 0 := by norm_num [step]
  exact le_antisymm (top.trans e.le) (le_max_left _ _)

theorem slack (a : ℝ) (ha : a ≤ 7/4) :
    step (step (step (step (step (step a))))) = 0 := by
  apply five_steps
  unfold step
  exact max_le (by norm_num) (by linarith)

theorem step_bounds (a : ℝ) (ha : 0 ≤ a) :
    a-8/5 ≤ step a ∧ a-2 ≤ step a ∧ 3*a/2-1 ≤ step a := by
  have h : 3*a/2-1 ≤ step a := le_max_right _ _
  exact ⟨by linarith, by linarith, h⟩

def tail (b x : ℝ) := if b < x then x else 0

theorem tail_le (b x : ℝ) (hb : 0 ≤ b) :
    x ≤ b + tail b x := by
  unfold tail
  split <;> linarith

/-- Discard small entries once before estimating the column sum. -/
theorem truncation (source obs : Finset ι) (k : ι → ι → ℝ) (x : ι → ℝ)
    (b K ε : ℝ) (hb : 0 ≤ b) (hsmall : K*b ≤ ε/2)
    (sign : ∀ i ∈ obs, ∀ j ∈ source, 0 ≤ k i j)
    (row : ∀ i ∈ obs, ∑ j ∈ source, k i j ≤ K)
    (col : ∀ j ∈ source, ∑ i ∈ obs, k i j ≤ K)
    (test : ∀ i ∈ obs, ε ≤ ∑ j ∈ source, k i j*x j) :
    (obs.card : ℝ)*(ε/2) ≤ K * ∑ j ∈ source, tail b (x j) := by
  have point : ∀ i ∈ obs, ε/2 ≤ ∑ j ∈ source, k i j * tail b (x j) := by
    intro i hi
    have d : ∑ j ∈ source, k i j * x j ≤
        ∑ j ∈ source, k i j * (b + tail b (x j)) :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (tail_le b (x j) hb) (sign i hi j hj)
    simp_rw [mul_add] at d
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at d
    linarith only [test i hi, d, mul_le_mul_of_nonneg_right (row i hi) hb, hsmall]
  have total := Finset.sum_le_sum point
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at total
  apply total.trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (col j hj) (by unfold tail; split <;> linarith)

/-- The scaled number of observations goes to zero even with a
different finite matrix and a different observed set at each level. -/
theorem upper (source obs : ℕ → Finset ι) (k : ℕ → ι → ι → ℝ)
    (x : ℕ → ι → ℝ) (r : ℕ → ℝ) (b K ε : ℝ)
    (hb : 0 ≤ b) (hε : 0 < ε) (hr : ∀ n, 0 ≤ r n)
    (hsmall : K*b ≤ ε/2)
    (sign : ∀ n, ∀ i ∈ obs n, ∀ j ∈ source n, 0 ≤ k n i j)
    (row : ∀ n, ∀ i ∈ obs n, ∑ j ∈ source n, k n i j ≤ K)
    (col : ∀ n, ∀ j ∈ source n, ∑ i ∈ obs n, k n i j ≤ K)
    (test : ∀ n, ∀ i ∈ obs n, ε ≤ ∑ j ∈ source n, k n i j*x n j)
    (mass : Tendsto (fun n => r n * ∑ j ∈ source n, tail b (x n j)) atTop (𝓝 0)) :
    Tendsto (fun n => r n * ((obs n).card:ℝ)) atTop (𝓝 0) := by
  have limit : Tendsto (fun n => (2*K/ε) * (r n * ∑ j ∈ source n, tail b (x n j)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using mass.const_mul (2*K/ε)
  apply squeeze_zero (fun n => mul_nonneg (hr n) (Nat.cast_nonneg _)) _ limit
  intro n
  have p := truncation (source n) (obs n) (k n) (x n) b K ε hb hsmall
    (sign n) (row n) (col n) (test n)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith only [mul_le_mul_of_nonneg_left p (hr n)]

/-- The dyadic midpoint numerators cannot agree across different levels. -/
theorem different_levels (a b d : ℕ) (hd : 0 < d) :
    (2*a + 1)*2^d ≠ 2*b + 1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ, ← mul_assoc]
  omega

/-- A small average number of lost centers implies simultaneous
retention within every one of the prescribed labels. -/
theorem retain [DecidableEq ι] (label lost : Finset ι) (H : ℕ)
    (small : lost.card ≤ H) (many : 2*H ≤ label.card) :
    H ≤ (label \ lost).card := by
  have cover : label ⊆ (label \ lost) ∪ lost := by
    intro i hi
    by_cases h : i ∈ lost
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have c := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  omega

#print axioms five_steps
#print axioms slack
#print axioms step_bounds
#print axioms tail_le
#print axioms truncation
#print axioms upper
#print axioms different_levels
#print axioms retain
end EpochCounts
