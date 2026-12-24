/- Reading edition
Factors fourth-power differences in a local normal form and bounds a mixed fifth-power
approximation error by the maximum of two explicit error terms.
-/

import P.Arithmetic.O.OcticPerturbationExpansions

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "A" => nuUnitBall K t
local notation "T" => tInUnitBall K t

variable {C : CurveData K t} {μ φ a δ : nuUnitBall K t}
namespace NormalForm2

theorem z_pow_four_sub_one_factor (N : NormalForm2 C μ φ a δ) : C.z ^ 4 - 1 =
    μ ^ 4 * (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4 : nuUnitBall K t) := by
  rw [N.hz]
  linear_combination (μ * a * (2 + μ ^ 4 * φ ^ 8) + 3 * μ ^ 2 * a ^ 2 + μ ^ 3 * a ^ 3 * (2 + μ ^ 4 * φ ^ 8)) * N.two

theorem fourth_pow_difference_factorization (N : NormalForm2 C μ φ a δ) : ∃ r, C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 =
    μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) := by
  obtain ⟨r, hr⟩ := quartic_gap_expansion μ (φ ^ 8) a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  exact ⟨r, by linear_combination hr + μ ^ 2 * r * N.two⟩

theorem hSlice (N : NormalForm2 C μ φ a δ) (k₀ : A) :
    unitBallNu (quarticPolynomial C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p)) ≤
      max (unitBallNu (μ ^ 8 * φ ^ 4)) (unitBallNu (C.p - k₀ * C.x * C.z)) := by
  obtain ⟨r, he⟩ := N.fourth_pow_difference_factorization
  have hP := N.z_pow_four_sub_one_factor
  have e1 : quarticPolynomial C.x C.z * C.p - k₀ * (T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5) - (T ^ 7 * -(T * C.p) + C.p) =
      μ ^ 8 * φ ^ 4 * ((δ ^ 4 + φ ^ 4 * μ ^ 2 * r) *
        (μ ^ 5 * φ ^ 16 * a + 3 * μ ^ 2 * φ ^ 8 * a ^ 2 + μ ^ 7 * φ ^ 16 * a ^ 3 + a ^ 4) * C.p) +
      (C.x ^ 4 * T ^ 4 - C.z ^ 4) * (C.p - k₀ * C.x * C.z) := by
    unfold quarticPolynomial
    linear_combination (C.z ^ 4 - 1) * C.p * he + μ ^ 4 * φ ^ 4 * (δ ^ 4 + φ ^ 4 * μ ^ 2 * r) * C.p * hP
  rw [e1]
  exact val_add_le2 ((size_mul_le_left _ _).trans (le_max_left _ _)) ((size_mul_le_right _ _).trans (le_max_right _ _))
end NormalForm2

end ArithmeticCore.GaussNorm
