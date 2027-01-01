import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Control costs after observing a finite random launch

These deterministic implications are uniform over all admissible
choices of the large cells and forcing. The quantities here are in
the scaled variables. The analytic estimates in the paper supply
the budget inequalities and the implication from a surviving match.
-/

noncomputable section
open scoped BigOperators
namespace ControlCost
variable {ι : Type*}

/-- Normalized initial energy on any union of cells. -/
theorem initial (S : Finset ι) (x : ι → ℝ) (b : ℝ) (pos : ∀ i ∈ S, 0 ≤ x i) :
    (∑ i ∈ S, (x i)^2) ≤ 2*(S.card:ℝ)*b^2 +
      2*(∑ i ∈ S, (max (x i - b) 0)^2) := by
  have term : ∀ i ∈ S, (x i)^2 ≤ 2*b^2 + 2*(max (x i - b) 0)^2 := by
    intro i hi
    let y := max (x i - b) 0
    have bd : x i ≤ b + y := by
      unfold y
      linarith [le_max_left (x i - b) (0:ℝ)]
    have sq := pow_le_pow_left₀ (pos i hi) bd 2
    change x i ^ 2 ≤ 2*b^2 + 2*y^2
    linarith only [sq, sq_nonneg (b - y)]
  have g := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at g
  linarith only [g]

/-- Sum the alternatives in the one-cell obstruction. No restriction
is imposed on the relation between the charge and the matches. -/
theorem cover [DecidableEq ι] (hits bad : Finset ι) (k : ι → ι → ℝ)
    (X g : ι → ℝ) (K I Q : ℝ) (hI : 0 ≤ I)
    (hx : ∀ j ∈ bad, 0 ≤ X j) (hg : ∀ i ∈ hits, 0 ≤ g i)
    (hk : ∀ i ∈ hits, ∀ j ∈ bad, 0 ≤ k i j)
    (col : ∀ j ∈ bad, ∑ i ∈ hits, k i j ≤ K)
    (total : ∑ i ∈ hits, g i ≤ Q)
    (protect : ∀ i ∈ hits, i ∉ bad → (∑ j ∈ bad, k i j * X j) ≤ 1 → 1 ≤ I * g i) :
    (hits.card : ℝ) ≤ (bad.card : ℝ) + K*(∑ j ∈ bad, X j) + I*Q := by
  have term : ∀ i ∈ hits, (1:ℝ) ≤ (if i ∈ bad then 1 else 0) +
      (∑ j ∈ bad, k i j * X j) + I*g i := by
    intro i hi
    have g0 := mul_nonneg hI (hg i hi)
    have sum0 : 0 ≤ ∑ j ∈ bad, k i j * X j :=
      Finset.sum_nonneg fun j hj => mul_nonneg (hk i hi j hj) (hx j hj)
    by_cases hb : i ∈ bad
    · rw [if_pos hb]
      linarith
    rw [if_neg hb]
    by_cases h : (∑ j ∈ bad, k i j * X j) ≤ 1
    · linarith [protect i hi hb h]
    · linarith
  have bill := Finset.sum_le_sum term
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_boole, ← Finset.mul_sum] at bill
  have incl : hits.filter (fun i => i ∈ bad) ⊆ bad :=
    fun _ h => (Finset.mem_filter.mp h).2
  have card : ((hits.filter (fun i => i ∈ bad)).card : ℝ) ≤ bad.card :=
    Nat.cast_le.mpr (Finset.card_le_card incl)
  have pressure : (∑ i ∈ hits, ∑ j ∈ bad, k i j * X j) ≤ K*(∑ j ∈ bad, X j) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (col j hj) (hx j hj)
  exact bill.trans (add_le_add (add_le_add card pressure)
    (mul_le_mul_of_nonneg_left total hI))

/-- A sufficient amount of force is necessary for any regular history
whose selected cells satisfy the normalized pressure and energy bounds.
The initial allowance and the visit inequality may depend on that history. -/
theorem necessary [DecidableEq ι] (hits bad : Finset ι) (k : ι → ι → ℝ)
    (X g : ι → ℝ) (K I Q J C m Z W : ℝ) (hI : 0 ≤ I) (hK : 0 ≤ K)
    (hx : ∀ j ∈ bad, 0 ≤ X j) (hg : ∀ i ∈ hits, 0 ≤ g i)
    (hk : ∀ i ∈ hits, ∀ j ∈ bad, 0 ≤ k i j)
    (col : ∀ j ∈ bad, ∑ i ∈ hits, k i j ≤ K)
    (total : ∑ i ∈ hits, g i ≤ Q)
    (protect : ∀ i ∈ hits, i ∉ bad → (∑ j ∈ bad, k i j * X j) ≤ 1 → 1 ≤ I * g i)
    (history : (bad.card : ℝ) + (∑ j ∈ bad, X j) ≤ J)
    (budget : J ≤ C*m + C*Q + J/4 + W)
    (allowance : C*m ≤ J/4 + C*Z^2) :
    (hits.card : ℝ) - 2*(1 + K)*(C*Z^2 + W) ≤ (2*(1 + K)*C + I)*Q := by
  have a := cover hits bad k X g K I Q hI hx hg hk col total protect
  have b : J ≤ 2*(C*Z^2 + W + C*Q) := by linarith only [budget, allowance]
  have c : (bad.card : ℝ) + K*(∑ j ∈ bad, X j) ≤ (1+K)*J := by
    have card : 0 ≤ (bad.card : ℝ) := Nat.cast_nonneg _
    have mx := mul_le_mul_of_nonneg_left history hK
    linarith only [mx, history, mul_nonneg hK card, Finset.sum_nonneg hx]
  have d := mul_le_mul_of_nonneg_left b (add_nonneg zero_le_one hK)
  linarith only [a, c, d]

/-- Four successive interior energy estimates with truncation at zero. -/
def step (a : ℝ) := max 0 (3*a/2 - 1)

theorem shrink (a : ℝ) (h : a ≤ 3/2) : step (step (step (step a))) = 0 := by
  have mono {x y : ℝ} (u : x ≤ y) : step x ≤ step y :=
    max_le_max le_rfl (by linarith)
  have upper := mono (mono (mono (mono h)))
  have value : step (step (step (step (3/2)))) = 0 := by
    norm_num [step]
  exact le_antisymm (upper.trans value.le) (le_max_left _ _)

/-- The local mixed norm interpolation leaves a strictly summable margin. -/
theorem annulus_exponent :
    (9:ℝ)/10*(2*(19/40)-1) + 1/10*(3/5) = 3/200 ∧
      0 < (3:ℝ)/200 ∧ (19:ℝ)/40 < 1/2 := by norm_num

/-- Normalized row sums control the bandwise interaction of squared sizes. -/
theorem bands (S : Finset ι) (a : ι → ℝ) (k : ι → ι → ℝ) (C : ℝ)
    (pos : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ k i j)
    (symm : ∀ i j, k i j = k j i)
    (row : ∀ i ∈ S, ∑ j ∈ S, k i j ≤ C) :
    (∑ i ∈ S, ∑ j ∈ S, k i j * a i * a j) ≤ C * ∑ i ∈ S, (a i)^2 := by
  have first : (∑ i ∈ S, ∑ j ∈ S, k i j * (a i)^2) ≤ C * ∑ i ∈ S, (a i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row i hi) (sq_nonneg _)
  have second : (∑ i ∈ S, ∑ j ∈ S, k i j * (a j)^2) ≤ C * ∑ i ∈ S, (a i)^2 := by
    rw [Finset.sum_comm]
    simpa only [symm] using first
  have both : 2 * (∑ i ∈ S, ∑ j ∈ S, k i j * a i * a j) ≤
      (∑ i ∈ S, ∑ j ∈ S, k i j * (a i)^2) + ∑ i ∈ S, ∑ j ∈ S, k i j * (a j)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    linarith only [mul_nonneg (pos i hi j hj) (sq_nonneg (a i - a j))]
  linarith only [first, second, both]

#print axioms initial
#print axioms cover
#print axioms necessary
#print axioms shrink
#print axioms annulus_exponent
#print axioms bands
end ControlCost
