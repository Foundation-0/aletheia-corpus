import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite estimates for the interval of singular viscosities

The cell energies, pressure bounds and local return are analytical inputs.
The proofs here cover the maximum over disjoint collections, absorption
of the exceptional energy budget and the final selection after the flow.
No finiteness or independence assumption on time is used.
-/
noncomputable section
open scoped BigOperators
namespace CellSelection

variable {ι : Type*}

/-- Difference of two Euclidean lengths on the same finite index set. -/
theorem length_diff (S : Finset ι) (x y : ι → ℝ) :
    (Real.sqrt (∑ i ∈ S, x i ^ 2) - Real.sqrt (∑ i ∈ S, y i ^ 2)) ^ 2 ≤
      ∑ i ∈ S, (x i - y i) ^ 2 := by
  have hx : Real.sqrt (∑ i ∈ S, x i ^ 2) ^ 2 = ∑ i ∈ S, x i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hy : Real.sqrt (∑ i ∈ S, y i ^ 2) ^ 2 = ∑ i ∈ S, y i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have dot : ∑ i ∈ S, x i * y i ≤
      Real.sqrt (∑ i ∈ S, x i ^ 2) * Real.sqrt (∑ i ∈ S, y i ^ 2) := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_pow, hx, hy]
    exact Finset.sum_mul_sq_le_sq_mul_sq S x y
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  linarith

/-- Componentwise excess above a prescribed allowance. -/
def excess (S : Finset ι) (b x : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i ∈ S, (max (x i - b i) 0) ^ 2)

theorem excess_sq (S : Finset ι) (b x : ι → ℝ) :
    excess S b x ^ 2 = ∑ i ∈ S, (max (x i - b i) 0) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem excess_diff (S : Finset ι) (b x y : ι → ℝ) :
    (excess S b x - excess S b y) ^ 2 ≤ ∑ i ∈ S, (x i - y i) ^ 2 := by
  refine (length_diff S (fun i => max (x i - b i) 0)
    (fun i => max (y i - b i) 0)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  have h := abs_max_sub_max_le_abs (x i - b i) (y i - b i) 0
  rw [sub_sub_sub_cancel_right] at h
  exact sq_le_sq.mpr h

/-- F is a finite menu of permitted collections. In the paper the indices
are connected sets, and disjointness supplies the separate quadratic bounds. -/
theorem max_excess_diff (F : Finset (Finset ι)) (hF : F.Nonempty) (b x y : ι → ℝ)
    (D : ℝ) (hD : 0 ≤ D)
    (disjoint : ∀ S ∈ F, ∑ i ∈ S, (x i - y i) ^ 2 ≤ D ^ 2) :
    |F.sup' hF (fun S => excess S b x) - F.sup' hF (fun S => excess S b y)| ≤ D := by
  have bound (S) (h : S ∈ F) : |excess S b x - excess S b y| ≤ D := by
    apply le_of_sq_le_sq _ hD
    rw [sq_abs]
    exact (excess_diff S b x y).trans (disjoint S h)
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    apply Finset.sup'_le
    intro S h
    have a := Finset.le_sup' (fun T => excess T b y) h
    exact (sub_le_iff_le_add'.mp (abs_le.mp (bound S h)).2).trans (add_le_add a le_rfl)
  · rw [sub_le_iff_le_add']
    apply Finset.sup'_le
    intro S h
    have a := Finset.le_sup' (fun T => excess T b x) h
    have g := bound S h
    rw [abs_sub_comm] at g
    exact (sub_le_iff_le_add'.mp (abs_le.mp g).2).trans (add_le_add a le_rfl)

theorem allowance (S : Finset ι) (b x : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i) (Z : ℝ)
    (hz : excess S b x ≤ Z) :
    ∑ i ∈ S, x i ^ 2 ≤ 2 * (∑ i ∈ S, b i ^ 2) + 2 * Z ^ 2 := by
  have sq : excess S b x ^ 2 ≤ Z ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
  rw [excess_sq] at sq
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left sq (by norm_num : (0:ℝ) ≤ 2)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let e := max (x i - b i) 0
  have he : x i ≤ b i + e := by
    unfold e
    linarith [le_max_left (x i - b i) (0:ℝ)]
  have hp := pow_le_pow_left₀ (hx i hi) he 2
  change x i ^ 2 ≤ 2 * b i ^ 2 + 2 * e ^ 2
  nlinarith [sq_nonneg (b i - e)]

/-- Normalized version of the two inequalities at the end of Proposition 4.2.
After choosing the thresholds, the visits and the component count are
absorbed simultaneously. The term E includes the wall cost. -/
theorem exceptional_budget (C J m B P Z E : ℝ)
    (hc : 1 ≤ C) (hm : 0 ≤ m) (hb : 0 ≤ B) (he : 0 ≤ E)
    (flow : J ≤ C*m + J/4 + E)
    (components : C*P ≤ 2*C*B + (J+m)/8)
    (initial : C*m ≤ J/8 + C*P + 2*C*Z^2) :
    J ≤ 5*C*(B+Z^2)+3*E := by
  have c0 : 0 ≤ C := le_trans zero_le_one hc
  have upper : 7*(C*m)/8 ≤ J/4 + 2*C*(B+Z^2) := by
    linarith only [initial, components, mul_le_mul_of_nonneg_right hc hm]
  linarith only [flow, upper, he, mul_nonneg c0 (add_nonneg hb (sq_nonneg Z))]

/-- The column sum estimate for pressure influence. -/
theorem column_bound (S T : Finset ι) (k : ι → ι → ℝ) (X : ι → ℝ)
    (K : ℝ) (hx : ∀ j ∈ T, 0 ≤ X j)
    (col : ∀ j ∈ T, ∑ i ∈ S, k i j ≤ K) :
    ∑ i ∈ S, ∑ j ∈ T, k i j * X j ≤ K * ∑ j ∈ T, X j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (col j hj) (hx j hj)

/-- At least one match avoids the exceptional cells and has small
incoming weight. The sets may both depend on the coefficient draw. -/
theorem surviving_cell [DecidableEq ι] (hits bad : Finset ι) (k : ι → ι → ℝ)
    (X : ι → ℝ) (K : ℝ) (hx : ∀ j ∈ bad, 0 ≤ X j)
    (hk : ∀ i ∈ hits, ∀ j ∈ bad, 0 ≤ k i j)
    (col : ∀ j ∈ bad, ∑ i ∈ hits, k i j ≤ K)
    (room : (bad.card : ℝ) + K * (∑ j ∈ bad, X j) < (hits.card : ℝ)) :
    ∃ i ∈ hits, i ∉ bad ∧ ∑ j ∈ bad, k i j * X j ≤ 1 := by
  by_contra! h
  have h1 : ∀ i ∈ hits, (1:ℝ) ≤ (if i ∈ bad then 1 else 0) + ∑ j ∈ bad, k i j * X j := by
    intro i hi
    by_cases H : i ∈ bad
    · rw [if_pos H]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j hj =>
          mul_nonneg (hk i hi j hj) (hx j hj))
    · rw [if_neg H, zero_add]
      exact (h i hi H).le
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
      Finset.sum_boole] at h2
  have incl : hits.filter (fun i => i ∈ bad) ⊆ bad :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  have h3 : ((hits.filter fun i => i ∈ bad).card : ℝ) ≤ (bad.card : ℝ) := by
    exact_mod_cast Finset.card_le_card incl
  exact (not_le.mpr room) (h2.trans (add_le_add h3 (column_bound hits bad k X K hx col)))

#print axioms length_diff
#print axioms excess_sq
#print axioms excess_diff
#print axioms max_excess_diff
#print axioms allowance
#print axioms exceptional_budget
#print axioms column_bound
#print axioms surviving_cell

end CellSelection
end
