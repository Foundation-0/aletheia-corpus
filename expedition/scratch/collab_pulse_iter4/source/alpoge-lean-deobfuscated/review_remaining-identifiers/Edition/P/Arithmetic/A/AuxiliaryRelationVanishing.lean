/- Reading edition
Evaluates the auxiliary variables and power products explicitly, then checks that all
seven relation polynomials vanish under the resulting assignment.
-/

import P.Arithmetic.A.AuxiliaryRelationDataAndBounds

noncomputable section
namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination MvPolynomial
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

namespace AuxiliaryArithmeticData
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxiliaryArithmeticData F r)

theorem cast_m_one_eq_product : (R.M₁ : 𝓞 F) = (R.aScale : 𝓞 F) ^ r * (R.differenceScale : 𝓞 F) ^ r * R.hInPolar * R.nb * R.hNormHeight2 := by
  simp only [M₁]; push_cast; ring

theorem cast_mu_eq_mul : (R.μ : 𝓞 F) = (R.M₀ : 𝓞 F) * R.M₁ := by
  simp only [μ]; push_cast; ring

theorem requiredDegree : R.α ^ r * (R.U * R.a₁) = (R.M₁ : 𝓞 F) * R.a := by
  have hARelation : (R.hInPolar : 𝓞 F) * R.a = R.U * R.a₂ := R.hARelation
  have hz : R.ζ ^ r * R.α ^ r = (R.aScale : 𝓞 F) ^ r := by rw [← mul_pow, R.eα]
  rw [cast_m_one_eq_product]; simp only [a₁]
  linear_combination (R.U * (R.differenceScale : 𝓞 F) ^ r * R.nb * R.hNormHeight2 * R.a₂) * hz -
    ((R.aScale : 𝓞 F) ^ r * (R.differenceScale : 𝓞 F) ^ r * R.nb * R.hNormHeight2) * hARelation

theorem hB10 : R.β ^ r * (R.V * R.b₁) = (R.M₁ : 𝓞 F) * (R.c - R.a) := by
  have expansionSize : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.expansionSize
  have hx : R.ξ ^ r * R.β ^ r = (R.differenceScale : 𝓞 F) ^ r := by rw [← mul_pow, R.eβ]
  rw [cast_m_one_eq_product]; simp only [b₁]
  linear_combination (R.V * (R.aScale : 𝓞 F) ^ r * R.hInPolar * R.hNormHeight2 * R.b₂) * hx -
    ((R.aScale : 𝓞 F) ^ r * (R.differenceScale : 𝓞 F) ^ r * R.hInPolar * R.hNormHeight2) * expansionSize

theorem mul_c_one_eq_scaled_c : R.W * R.c₁ = (R.M₁ : 𝓞 F) * R.c := by
  have hCRelation : (R.hNormHeight2 : 𝓞 F) * R.c = R.W * R.c₂ := R.hCRelation
  rw [cast_m_one_eq_product]; simp only [c₁]
  linear_combination -((R.aScale : 𝓞 F) ^ r * (R.differenceScale : 𝓞 F) ^ r * R.hInPolar * R.nb) * hCRelation

end AuxiliaryArithmeticData

section
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (R : AuxiliaryArithmeticData F r)

theorem assignment_unit_a : auxVarValues R AuxVar2.unitA = R.α := rfl
theorem assignment_unit_b : auxVarValues R AuxVar2.unitB = R.β := rfl
theorem assignment_prod_a : auxVarValues R AuxVar2.prodA = (R.μ : 𝓞 F) * R.U * R.a₁ := rfl
theorem assignment_prod_b : auxVarValues R AuxVar2.base_specialization = (R.μ : 𝓞 F) * R.V * R.b₁ := rfl
theorem assignment_a : auxVarValues R AuxVar2.a = (R.μ : 𝓞 F) * R.M₁ * R.a := rfl
theorem assignment_b : auxVarValues R AuxVar2.b = (R.μ : 𝓞 F) * R.M₁ * (R.c - R.a) := rfl
theorem assignment_c : auxVarValues R AuxVar2.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
theorem assignment_m : auxVarValues R AuxVar2.m = (R.μ : 𝓞 F) ^ 2 := rfl
theorem assignment_s : auxVarValues R AuxVar2.s = R.t₀ := rfl
theorem assignment_t : auxVarValues R AuxVar2.t = R.s₀ + R.t₀ := rfl
theorem assignment_phi : auxVarValues R AuxVar2.energy = R.φ := rfl
theorem assignment_q_zero : auxVarValues R (AuxVar2.q 0) = R.t' * R.c₁ := rfl
theorem assignment_q_one : auxVarValues R (AuxVar2.q 1) = R.s' * R.c₁ := rfl
theorem assignment_q_two : auxVarValues R (AuxVar2.q 2) = R.t' * R.a₁ - R.s' * R.b₁ := rfl

theorem aeval_tensor_pow_eq_u : aeval (auxVarValues R) (scale2 r 0) = R.U := by
  simp only [scale2, map_prod, map_pow, aeval_X]; rfl
theorem aeval_tensor_pow_eq_v : aeval (auxVarValues R) (scale2 r 1) = R.V := by
  simp only [scale2, map_prod, map_pow, aeval_X]; rfl
theorem aeval_tensor_pow_eq_w : aeval (auxVarValues R) (scale2 r 2) = R.W := by
  simp only [scale2, map_prod, map_pow, aeval_X]; rfl
theorem aeval_auxiliary_product_eq_phi : aeval (auxVarValues R) (uReducedPowerProduct r) = R.φ := by
  simp only [uReducedPowerProduct, Fin.prod_univ_three, map_mul, map_prod, map_pow, aeval_X]; rfl

theorem aeval_prod_a_relation_eq_zero : aeval (auxVarValues R) (rel r 0) = 0 := by
  have e : rel r 0 = X AuxVar2.prodA - scale2 r 0 * (scale2 r 2 * X (AuxVar2.q 1) + X AuxVar2.unitB ^ r * scale2 r 1 * X (AuxVar2.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_tensor_pow_eq_u, aeval_tensor_pow_eq_v, aeval_tensor_pow_eq_w, assignment_prod_a, assignment_q_one,
    assignment_q_two, assignment_unit_b, AuxiliaryArithmeticData.s', AuxiliaryArithmeticData.t']
  linear_combination (R.U * R.a₁) * R.cast_mu_eq_mul - (R.U * R.a₁ * (R.M₁ : 𝓞 F)) * R.hBezout3 -
    (R.U * ((R.s₀ + R.t₀) * R.a₁)) * R.mul_c_one_eq_scaled_c + (R.U * ((R.s₀ + R.t₀) * R.a₁) - R.U * R.t₀ * R.a₁) * R.hB10

theorem aeval_prod_b_relation_eq_zero : aeval (auxVarValues R) (rel r 1) = 0 := by
  have e : rel r 1 = X AuxVar2.base_specialization - scale2 r 1 * (scale2 r 2 * X (AuxVar2.q 0) - X AuxVar2.unitA ^ r * scale2 r 0 * X (AuxVar2.q 2)) := rfl
  rw [e]
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, aeval_tensor_pow_eq_u, aeval_tensor_pow_eq_v, aeval_tensor_pow_eq_w, assignment_prod_b, assignment_q_zero,
    assignment_q_two, assignment_unit_a, AuxiliaryArithmeticData.s', AuxiliaryArithmeticData.t']
  linear_combination (R.V * R.b₁) * R.cast_mu_eq_mul - (R.V * R.b₁ * (R.M₁ : 𝓞 F)) * R.hBezout3 -
    (R.V * R.t₀ * R.b₁) * R.mul_c_one_eq_scaled_c + (R.V * R.t₀ * R.b₁ - R.V * (R.s₀ + R.t₀) * R.b₁) * R.requiredDegree

theorem aeval_a_power_relation_eq_zero : aeval (auxVarValues R) (rel r 2) = 0 := by
  have e : rel r 2 = X AuxVar2.a - X AuxVar2.unitA ^ r * X AuxVar2.prodA := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, assignment_a, assignment_unit_a, assignment_prod_a]
  linear_combination (-(R.μ : 𝓞 F)) * R.requiredDegree

theorem aeval_b_power_relation_eq_zero : aeval (auxVarValues R) (rel r 3) = 0 := by
  have e : rel r 3 = X AuxVar2.b - X AuxVar2.unitB ^ r * X AuxVar2.base_specialization := rfl
  rw [e]
  simp only [map_sub, map_mul, map_pow, aeval_X, assignment_b, assignment_unit_b, assignment_prod_b]
  linear_combination (-(R.μ : 𝓞 F)) * R.hB10

theorem aeval_additive_relation_eq_zero : aeval (auxVarValues R) (rel r 4) = 0 := by
  have e : rel r 4 = X AuxVar2.c - (X AuxVar2.a + X AuxVar2.b) := rfl
  rw [e]
  simp only [map_sub, map_add, aeval_X, assignment_a, assignment_b, assignment_c]
  ring

theorem aeval_bezout_relation_eq_zero : aeval (auxVarValues R) (rel r 5) = 0 := by
  have e : rel r 5 = X AuxVar2.m - (X AuxVar2.s * X AuxVar2.b + X AuxVar2.t * X AuxVar2.a) := rfl
  rw [e]
  simp only [map_sub, map_add, map_mul, aeval_X, assignment_m, assignment_s, assignment_t, assignment_a, assignment_b]
  linear_combination (R.μ : 𝓞 F) * R.cast_mu_eq_mul - ((R.μ : 𝓞 F) * R.M₁) * R.hBezout3

theorem aeval_phi_relation_eq_zero : aeval (auxVarValues R) (rel r 6) = 0 := by
  have e : rel r 6 = X AuxVar2.energy - uReducedPowerProduct r := rfl
  rw [e]
  simp only [map_sub, aeval_X, assignment_phi, aeval_auxiliary_product_eq_phi, sub_self]

end

theorem relation_assignment_vanishes : RelationAssignmentVanishes := by
  intro F _ _ r R i
  fin_cases i
  exacts [aeval_prod_a_relation_eq_zero R, aeval_prod_b_relation_eq_zero R, aeval_a_power_relation_eq_zero R, aeval_b_power_relation_eq_zero R, aeval_additive_relation_eq_zero R, aeval_bezout_relation_eq_zero R, aeval_phi_relation_eq_zero R]

end ArithmeticCore.F
