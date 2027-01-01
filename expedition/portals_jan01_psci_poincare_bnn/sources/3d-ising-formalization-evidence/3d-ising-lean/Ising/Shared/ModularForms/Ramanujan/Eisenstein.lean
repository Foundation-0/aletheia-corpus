import Ising.Shared.ModularForms.Ramanujan.Definitions
import Ising.Shared.ModularForms.Ramanujan.QExpansion

/-!
# Ramanujan's identities for `E₂`, `E₄`, `E₆` as identities of formal power series over `ℂ`

Mathlib proves Ramanujan's formulas `D E₂ = (E₂² - E₄)/12`, `D E₄ = (E₂E₄ - E₆)/3`,
`D E₆ = (E₂E₆ - E₄²)/2` for the Eisenstein series as holomorphic functions on the upper
half-plane (`Derivative.normalizedDerivOfComplex_E₂` etc.), and the `q`-expansions
`E₂ = 1 - 24 Σ σ₁(n) qⁿ`, `E₄ = 1 + 240 Σ σ₃(n) qⁿ`, `E₆ = 1 - 504 Σ σ₅(n) qⁿ`.

Here the `q`-expansions are restated in the form `ramSysQExp` (`ramSysQExp_E2`,
`ramSysQExp_E4`, `ramSysQExp_E6`), and the dictionary of `RamSysQExp` turns the analytic
identities into identities of formal power series with complex coefficients
(`ramSys_E2_complex`, `ramSys_E4_complex`, `ramSys_E6_complex`).
-/

open PowerSeries Complex
open UpperHalfPlane hiding I
open scoped Real

namespace Ising3D

/-- The complexification of the formal `E₂`. -/
noncomputable def ramSysE2C : PowerSeries ℂ := ramSysE2.map (algebraMap ℚ ℂ)

/-- The complexification of the formal `E₄`. -/
noncomputable def ramSysE4C : PowerSeries ℂ := ramSysE4.map (algebraMap ℚ ℂ)

/-- The complexification of the formal `E₆`. -/
noncomputable def ramSysE6C : PowerSeries ℂ := ramSysE6.map (algebraMap ℚ ℂ)

/-- The `q`-expansion `E₂(τ) = 1 - 24 Σ σ₁(n) qⁿ` of the weight-two Eisenstein series. -/
theorem ramSysQExp_E2 : ramSysQExp ramSysE2C EisensteinSeries.E2 := by
  intro τ
  have h := EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  convert h using 2 with m
  simp only [ramSysE2C, ramSysE2, coeff_map, coeff_mk, ramSysNome, smul_eq_mul]
  split_ifs <;> simp

/-- The `q`-expansion `E₄(τ) = 1 + 240 Σ σ₃(n) qⁿ` of the weight-four Eisenstein series. -/
theorem ramSysQExp_E4 : ramSysQExp ramSysE4C (ModularForm.E₄ : ℍ → ℂ) := by
  intro τ
  have h := ModularForm.hasSum_qExpansion ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL τ
  convert h using 2 with m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩ m, bernoulli_four]
  simp only [ramSysE4C, ramSysE4, coeff_map, coeff_mk, ramSysNome, Function.Periodic.qParam]
  split_ifs <;> simp
  norm_num

/-- The `q`-expansion `E₆(τ) = 1 - 504 Σ σ₅(n) qⁿ` of the weight-six Eisenstein series. -/
theorem ramSysQExp_E6 : ramSysQExp ramSysE6C (ModularForm.E₆ : ℍ → ℂ) := by
  intro τ
  have h := ModularForm.hasSum_qExpansion ModularForm.E₆ one_pos
    one_mem_strictPeriods_SL τ
  convert h using 2 with m
  rw [EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩ m, bernoulli_six]
  simp only [ramSysE6C, ramSysE6, coeff_map, coeff_mk, ramSysNome, Function.Periodic.qParam]
  split_ifs <;> simp
  norm_num

/-- Ramanujan's identity `θE₂ = (E₂² - E₄)/12` for formal power series over `ℂ`. -/
theorem ramSys_E2_complex :
    X * derivative ramSysE2C = C (1 / 12 : ℂ) * (ramSysE2C ^ 2 - ramSysE4C) := by
  refine ramSysQExp_unique (ramSysQExp_theta ramSysQExp_E2) ?_
  rw [Derivative.normalizedDerivOfComplex_E₂, one_div, pow_two, pow_two]
  exact ramSysQExp_const_mul (12⁻¹ : ℂ)
    (ramSysQExp_sub (ramSysQExp_mul ramSysQExp_E2 ramSysQExp_E2) ramSysQExp_E4)

/-- Ramanujan's identity `θE₄ = (E₂E₄ - E₆)/3` for formal power series over `ℂ`. -/
theorem ramSys_E4_complex :
    X * derivative ramSysE4C = C (1 / 3 : ℂ) * (ramSysE2C * ramSysE4C - ramSysE6C) := by
  refine ramSysQExp_unique (ramSysQExp_theta ramSysQExp_E4) ?_
  rw [Derivative.normalizedDerivOfComplex_E₄, one_div]
  exact ramSysQExp_const_mul (3⁻¹ : ℂ)
    (ramSysQExp_sub (ramSysQExp_mul ramSysQExp_E2 ramSysQExp_E4) ramSysQExp_E6)

/-- Ramanujan's identity `θE₆ = (E₂E₆ - E₄²)/2` for formal power series over `ℂ`. -/
theorem ramSys_E6_complex :
    X * derivative ramSysE6C = C (1 / 2 : ℂ) * (ramSysE2C * ramSysE6C - ramSysE4C ^ 2) := by
  refine ramSysQExp_unique (ramSysQExp_theta ramSysQExp_E6) ?_
  rw [Derivative.normalizedDerivOfComplex_E₆, one_div, pow_two, pow_two]
  exact ramSysQExp_const_mul (2⁻¹ : ℂ)
    (ramSysQExp_sub (ramSysQExp_mul ramSysQExp_E2 ramSysQExp_E6)
      (ramSysQExp_mul ramSysQExp_E4 ramSysQExp_E4))

end Ising3D
