/- Reading edition
Shows linear maps vanish to first order, propagates first-order commutator expansions
through polynomial evaluation, and proves commutator identities for sums of orthogonal
projectors and weight-shifting operators.
-/

import Mathlib

set_option autoImplicit false

open Filter Topology Asymptotics Polynomial

namespace ProjectiveVarieties2.OperatorModel.ProjectorCommutatorCalculus
variable {B A : Type} [NormedAddCommGroup B] [NormedRing A] [NormedAlgebra ℂ A]

theorem isBigO_linear_sub [NormedSpace ℂ B] [FiniteDimensional ℂ B] (θ : B →ₗ[ℂ] A) (s : B) : (fun t => θ (t - s)) =O[𝓝 s] fun t => t - s :=
  θ.toContinuousLinearMap.isBigO_sub _ _

theorem isBigO_antilinear_sub [NormedSpace ℂ B] [FiniteDimensional ℂ B] (θ : B →ₗ⋆[ℂ] A) (s : B) : (fun t => θ (t - s)) =O[𝓝 s] fun t => t - s := by
  let L : B →ₗ[ℝ] A :=
    { toFun := θ
      map_add' := θ.map_add
      map_smul' := fun r v => by
        rw [← Complex.coe_smul, θ.map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]
        rfl }
  exact L.toContinuousLinearMap.isBigO_sub _ _

theorem aeval_first_order_expansion {N Z : B → A} {s : B} (hDataZ : Z =O[𝓝 s] fun t => t - s)
    (h : (fun t => N t - N s - (Z t * N s - N s * Z t)) =o[𝓝 s] fun t => t - s) (p : ℂ[X]) :
    (fun t => aeval (N t) p - aeval (N s) p - (Z t * aeval (N s) p - aeval (N s) p * Z t)) =o[𝓝 s] fun t => t - s := by
  have c : ∀ a : A, (fun t => Z t * a - a * Z t) =O[𝓝 s] fun t => ‖t - s‖ := fun a => by
    have h1 := hDataZ.norm_right.mul (isBigO_const_one ℝ a (𝓝 s))
    simp only [mul_one] at h1
    exact h1.sub (hDataZ.norm_right.const_mul_left a)
  have u : (fun t => ‖t - s‖) =o[𝓝 s] fun _ => (1 : ℝ) := (isLittleO_one_iff ℝ).2 (tendsto_norm_sub_self s)
  have n1 : (fun t => N t - N s) =o[𝓝 s] fun _ => (1 : ℝ) :=
    ((h.norm_right.isBigO.add (c (N s))).trans_isLittleO u).congr_left fun t => sub_add_cancel _ _
  have hFirstBound4 : N =O[𝓝 s] fun _ => (1 : ℝ) := (n1.isBigO.add (isBigO_const_one ℝ (N s) (𝓝 s))).congr_left fun t => sub_add_cancel _ _
  induction p using Polynomial.induction_on with
  | C a => exact (isLittleO_zero _ _).congr_left fun t => by rw [aeval_C, aeval_C, Algebra.commutes, sub_self, sub_self, sub_self]
  | add p q hp hq =>
    refine (hp.add hq).congr_left fun t => ?_
    simp only [map_add]
    noncomm_ring
  | monomial n a ih =>
    have h1 := ih.norm_right.mul_isBigO hFirstBound4
    have h2 := (c (aeval (N s) (C a * X ^ n))).mul_isLittleO n1
    simp only [mul_one] at h1 h2
    refine ((h1.add h2).add (h.norm_right.const_mul_left (aeval (N s) (C a * X ^ n)))).of_norm_right.congr_left fun t => ?_
    rw [pow_succ, ← mul_assoc (C a), map_mul (aeval (N t)) _ X, map_mul (aeval (N s)) _ X, aeval_X, aeval_X]
    noncomm_ring

theorem commutator_partial_projection_sum {A : Type} [Ring A] (p : ℕ → A) (X Y : A) (o : ∀ j k, p j * p k = if j = k then p k else 0) (x0 : p 0 * X = 0) (x1 : ∀ k, p (k + 1) * X = X * p k)
    (hYpZero : Y * p 0 = 0) (hShift25 : ∀ k, Y * p (k + 1) = p k * Y) (k : ℕ) {P : A} (hP : P = ∑ j ∈ Finset.range k, p j) :
    (X - Y) * P - P * (X - Y) = (1 - P) * X * P + P * Y * (1 - P) := by
  have h : P * X * P = P * X ∧ P * Y * P = Y * P := by
    cases k with
    | zero => simp [hP]
    | succ k =>
      have e1 : P * X = X * ∑ j ∈ Finset.range k, p j := by
        rw [hP, Finset.sum_range_succ', add_mul, x0, add_zero, Finset.sum_mul, Finset.mul_sum]
        simp only [x1]
      have e2 : Y * P = (∑ j ∈ Finset.range k, p j) * Y := by
        rw [hP, Finset.sum_range_succ', mul_add, hYpZero, add_zero, Finset.sum_mul, Finset.mul_sum]
        simp only [hShift25]
      have e3 : ∀ j ∈ Finset.range k, p j * P = p j ∧ P * p j = p j := fun j hj => by
        have : j < k + 1 := (Finset.mem_range.1 hj).trans k.lt_succ_self
        simp [hP, Finset.mul_sum, Finset.sum_mul, o, this]
      rw [mul_assoc P Y, e1, e2, mul_assoc, ← mul_assoc P, Finset.sum_mul _ _ P, Finset.mul_sum _ _ P, Finset.sum_congr rfl fun j hj => (e3 j hj).1,
        Finset.sum_congr rfl fun j hj => (e3 j hj).2]
      exact ⟨rfl, rfl⟩
  simp only [sub_mul, mul_sub, one_mul, mul_one, h.1, h.2]
  abel

theorem wt {T X Y : A} (h : T * X - X * T = (-2 : ℂ) • X) (h' : T * Y - Y * T = (2 : ℂ) • Y) : (2 : ℂ) • (X + Y) = (X - Y) * T - T * (X - Y) := by
  rw [smul_add, ← h', ← neg_neg (2 : ℂ), neg_smul, ← h]
  noncomm_ring

end ProjectiveVarieties2.OperatorModel.ProjectorCommutatorCalculus
