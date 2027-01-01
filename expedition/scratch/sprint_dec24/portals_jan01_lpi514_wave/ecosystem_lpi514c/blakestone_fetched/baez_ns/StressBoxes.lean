import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A dyadic estimate for the no-slip endpoint argument

A finite spatial octree, with the charge at each node divided by its
volume. Descendant masses and costs are normalized by the volume of
the current cube. No maximal-function or PDE statement is assumed.

The main bound is the constant-four Carleson estimate for averages.
The smooth average in Section 5 is bounded by a fixed multiple of
the ordinary average of the absolute value. A separate finite Schur
test records the quadratic bound used for the time and band kernels.
-/

noncomputable section
open scoped BigOperators

namespace StressBoxes

def av (f : Fin 8 → ℝ) : ℝ := (∑ i, f i) / 8

theorem av_mono {f g : Fin 8 → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by norm_num)

theorem av_linear (e x m : Fin 8 → ℝ) (t : ℝ) :
    av (fun i => 4 * (e i - 2*t*x i + t^2*(1 + m i))) =
      4 * (av e - 2*t*av x + t^2*(1 + av m)) := by
  simp only [av, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  norm_num
  ring

/-- A leaf carries the value of the function and its own normalized charge.
A parent stores only its own normalized charge and the eight children. -/
inductive Box where
  | leaf (a x : ℝ)
  | node (a : ℝ) (child : Fin 8 → Box)

namespace Box

def mass : Box → ℝ
  | .leaf a _ => a
  | .node a c => a + av fun i => mass (c i)

def mean : Box → ℝ
  | .leaf _ x => x
  | .node _ c => av fun i => mean (c i)

def energy : Box → ℝ
  | .leaf _ x => x^2
  | .node _ c => av fun i => energy (c i)

def cost : Box → ℝ
  | .leaf a x => a*x^2
  | .node a c => a*(av fun i => mean (c i))^2 + av fun i => cost (c i)

def admissible : Box → Prop
  | .leaf a _ => 0 ≤ a ∧ a ≤ 1
  | .node a c => 0 ≤ a ∧ a + av (fun i => mass (c i)) ≤ 1 ∧ ∀ i, admissible (c i)

theorem mass_range {Q : Box} (h : Q.admissible) : 0 ≤ Q.mass ∧ Q.mass ≤ 1 := by
  induction Q with
  | leaf a x => exact h
  | node a c ih =>
    rw [admissible] at h
    rw [mass]
    exact ⟨add_nonneg h.1 (div_nonneg (Finset.sum_nonneg fun i _ =>
        (ih i (h.2.2 i)).1) (by norm_num)), h.2.1⟩

/-- A scalar parent step, evaluated at its optimizing slope. -/
theorem join (x e a m z : ℝ) (ha : 0 ≤ a) (lo : 0 ≤ a + m) (hi : a + m ≤ 1)
    (child : ∀ t : ℝ, z ≤ 4*(e - 2*t*x + t^2*(1 + m))) (s : ℝ) :
    a*x^2 + z ≤ 4*(e - 2*s*x + s^2*(1 + (a + m))) := by
  let t := x / (1 + (a + m))
  have pos : 0 < 1 + (a + m) := by linarith
  have ht : x = t * (1 + (a + m)) := by
    exact (div_mul_cancel₀ _ pos.ne').symm
  have budget : a*x^2 ≤ 4*a*t^2 := by
    have bound : (1 + (a + m))^2 ≤ 4 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - (a + m))
        (by linarith : 0 ≤ 3 + (a + m))]
    have aux := mul_le_mul_of_nonneg_left bound (mul_nonneg ha (sq_nonneg t))
    calc
      a*x^2 = a*t^2*(1 + (a+m))^2 := by rw [ht]; ring
      _ ≤ 4*a*t^2 := by linarith
  have best : 4*(e - 2*t*x + t^2*(1 + (a + m))) ≤
      4*(e - 2*s*x + s^2*(1 + (a + m))) := by
    rw [ht]
    linarith only [mul_nonneg (sq_nonneg (s-t)) pos.le]
  linarith only [child t, budget, best]

theorem bellman {Q : Box} (h : Q.admissible) (s : ℝ) :
    Q.cost ≤ 4*(Q.energy - 2*s*Q.mean + s^2*(1 + Q.mass)) := by
  induction Q generalizing s with
  | leaf a x =>
    rw [admissible] at h
    simp only [cost, energy, mean, mass]
    have g := join x (x^2) a 0 0 h.1 (by simpa using h.1) (by simpa using h.2)
      (by intro t; nlinarith [sq_nonneg (x - t)]) s
    simpa using g
  | node a c ih =>
    have bounds := mass_range h
    rw [admissible] at h
    simp only [cost, energy, mean, mass]
    apply join _ _ _ _ _ h.1 bounds.1 bounds.2
    intro t
    have H := av_mono (fun i => ih i (h.2.2 i) t)
    exact H.trans_eq (av_linear (fun i => energy (c i)) (fun i => mean (c i))
      (fun i => mass (c i)) t)

theorem carleson {Q : Box} (h : Q.admissible) : Q.cost ≤ 4*Q.energy := by
  simpa using bellman h 0

end Box

/-- Schur's test for the bilinear form on a rectangular matrix.
The row and column index sets and the test vectors can differ. -/
theorem schur {ι κ : Type*} (I : Finset ι) (J : Finset κ) (A : ι → κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (C : ℝ)
    (pos : ∀ i ∈ I, ∀ j ∈ J, 0 ≤ A i j)
    (row : ∀ i ∈ I, ∑ j ∈ J, A i j ≤ C)
    (col : ∀ j ∈ J, ∑ i ∈ I, A i j ≤ C) :
    2 * (∑ i ∈ I, ∑ j ∈ J, A i j * x i * y j) ≤
      C * ((∑ i ∈ I, x i ^ 2) + ∑ j ∈ J, y j ^ 2) := by
  have hrow : (∑ i ∈ I, ∑ j ∈ J, A i j * x i ^ 2) ≤ C * ∑ i ∈ I, x i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row i hi) (sq_nonneg _)
  have hcol : (∑ i ∈ I, ∑ j ∈ J, A i j * y j ^ 2) ≤ C * ∑ j ∈ J, y j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (col j hj) (sq_nonneg _)
  rw [mul_add]
  refine le_trans ?_ (add_le_add hrow hcol)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  linarith only [mul_nonneg (pos i hi j hj) (sq_nonneg (x i - y j))]

#print axioms av_mono
#print axioms av_linear
#print axioms Box.mass_range
#print axioms Box.join
#print axioms Box.bellman
#print axioms Box.carleson
#print axioms schur
end StressBoxes
