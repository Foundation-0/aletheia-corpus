/- Reading edition
Establishes closure properties of paired polynomial congruences using the product rule and
vanishing of derivatives of pth powers in characteristic p.
-/

import P.Arithmetic.E.ExplicitCurveCongruenceWitnesses

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open ArithmeticCore.D hiding CurveDifferentialHypotheses Condition k1_2 wittDen pairedCongruenceClosure differentialNondivisibility CurveDifferentialRankLowerBound existsBoundedNondivisiblePair existsPointwiseNonvanishingPair boundedCongruenceRepresentatives
open Polynomial

section
variable {K : Type} [Field K]

private theorem coeff_coefficient_derivative2 (u : K[X][X]) (n : ℕ) : (coeffwiseDerivative2 u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [coeffwiseDerivative2, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

private theorem coefficient_derivative_add (u v : K[X][X]) : coeffwiseDerivative2 (u + v) = coeffwiseDerivative2 u + coeffwiseDerivative2 v :=
  Polynomial.ext fun n => by simp only [coeff_coefficient_derivative2, coeff_add, derivative_add]

private theorem coeffDeriv_sub (u v : K[X][X]) : coeffwiseDerivative2 (u - v) = coeffwiseDerivative2 u - coeffwiseDerivative2 v :=
  Polynomial.ext fun n => by simp only [coeff_coefficient_derivative2, coeff_sub, derivative_sub]

private theorem coeffDeriv_mul (u v : K[X][X]) : coeffwiseDerivative2 (u * v) = coeffwiseDerivative2 u * v + u * coeffwiseDerivative2 v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, coeff_coefficient_derivative2, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem curveDeriv_add (G u v : K[X][X]) : jacobianDeterminant G (u + v) = jacobianDeterminant G u + jacobianDeterminant G v := by
  simp only [jacobianDeterminant, coefficient_derivative_add, derivative_add]; ring

private theorem curveDeriv_sub (G u v : K[X][X]) : jacobianDeterminant G (u - v) = jacobianDeterminant G u - jacobianDeterminant G v := by
  simp only [jacobianDeterminant, coeffDeriv_sub, derivative_sub]; ring

private theorem curveDeriv_mul (G u v : K[X][X]) : jacobianDeterminant G (u * v) = jacobianDeterminant G u * v + u * jacobianDeterminant G v := by
  simp only [jacobianDeterminant, coeffDeriv_mul, derivative_mul]; ring

private theorem curveDeriv_self (G : K[X][X]) : jacobianDeterminant G G = 0 := by
  simp only [jacobianDeterminant]; ring

private theorem curve_derivation_pow_succ (G u : K[X][X]) (n : ℕ) :
    jacobianDeterminant G (u ^ (n + 1)) = ((n : K[X][X]) + 1) * u ^ n * jacobianDeterminant G u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, curveDeriv_mul, ih]; push_cast; ring

private theorem curveDeriv_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : jacobianDeterminant G (u ^ p) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have hp : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
  rw [hn] at hp
  push_cast at hp
  rw [hn, curve_derivation_pow_succ, hp, zero_mul, zero_mul]

private theorem dvd_curveDeriv_of_dvd {G x : K[X][X]} (h : G ∣ x) : G ∣ jacobianDeterminant G x := by
  obtain ⟨y, rfl⟩ := h
  rw [curveDeriv_mul, curveDeriv_self, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem paired_congruence_closure : pairedCongruenceClosure := by
  intro K _ p _ _ a N G b c Δ h
  have hDeltaPow : jacobianDeterminant G (C (Δ ^ p)) = 0 := by rw [map_pow]; exact curveDeriv_pow_char p G _
  have hBPow : jacobianDeterminant G (b ^ p) = 0 := curveDeriv_pow_char p G b
  have hgp : jacobianDeterminant G (coeffwiseDerivative2 G ^ p) = 0 := curveDeriv_pow_char p G (coeffwiseDerivative2 G)
  have hc : jacobianDeterminant G c = derivative G * coeffwiseDerivative2 G ^ p * htPos2 p - coeffwiseDerivative2 G * derivative G ^ p * X ^ (p - 1) := by
    simp only [jacobianDeterminant, h.cs, h.height_bound_of_offdiag]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    have e : C (Δ ^ p) - b ^ p * derivative G ^ p = (C Δ - b * derivative G) ^ p := by
      rw [sub_pow_char, mul_pow, map_pow]
    rw [e]
    exact dvd_pow h.hb (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q qs qDouble R R' ⟨hA, hB⟩
    constructor
    · have h1 := dvd_curveDeriv_of_dvd hA
      have e1 : jacobianDeterminant G (C (Δ ^ p) * q - b ^ p * c * qs - R) =
          C (Δ ^ p) * jacobianDeterminant G q - b ^ p * (jacobianDeterminant G c * qs + c * jacobianDeterminant G qs) - jacobianDeterminant G R := by
        simp only [curveDeriv_sub, curveDeriv_mul, hDeltaPow, hBPow]; ring
      have key : C (Δ ^ p) * (jacobianDeterminant G q - derivative G * htPos2 p * qDouble + coeffwiseDerivative2 G * X ^ (p - 1) * qs) -
          b ^ p * c * jacobianDeterminant G qs - (jacobianDeterminant G R - derivative G * htPos2 p * R') =
          jacobianDeterminant G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
            derivative G * htPos2 p * (C (Δ ^ p) * qDouble - b ^ p * coeffwiseDerivative2 G ^ p * qs - R') +
            coeffwiseDerivative2 G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
        rw [e1, hc]; ring
      rw [key]
      exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right hF _)
    · have h2 := dvd_curveDeriv_of_dvd hB
      have e2 : jacobianDeterminant G (C (Δ ^ p) * qDouble - b ^ p * coeffwiseDerivative2 G ^ p * qs - R') =
          C (Δ ^ p) * jacobianDeterminant G qDouble - b ^ p * coeffwiseDerivative2 G ^ p * jacobianDeterminant G qs - jacobianDeterminant G R' := by
        simp only [curveDeriv_sub, curveDeriv_mul, hDeltaPow, hBPow, hgp]; ring
      rwa [e2] at h2
  · rintro w q qs qDouble R R' ⟨hA, hB⟩
    constructor
    · convert dvd_mul_of_dvd_right hA w using 1; ring
    · convert dvd_mul_of_dvd_right hB w using 1; ring
  · rintro q qs qDouble R R' q₂ hQ2Mem hQ2Prop R₂ R₂' ⟨hA, hB⟩ ⟨hA₂, hB₂⟩
    constructor
    · convert dvd_add hA hA₂ using 1; ring
    · convert dvd_add hB hB₂ using 1; ring
  · constructor <;> simp

end

end ArithmeticCore.EffectiveDiophantineBounds
