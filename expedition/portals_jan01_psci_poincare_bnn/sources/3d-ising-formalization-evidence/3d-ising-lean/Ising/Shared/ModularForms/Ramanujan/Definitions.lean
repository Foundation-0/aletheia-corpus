import Ising.Shared.Foundations.Prelude

/-!
# The Eisenstein series `E₂`, `E₄`, `E₆` as formal power series over `ℚ`

The normalised Eisenstein series of level one, as formal power series in the nome `q`:

* `ramSysE2 = 1 - 24 Σ_{n ≥ 1} σ₁(n) qⁿ`,
* `ramSysE4 = 1 + 240 Σ_{n ≥ 1} σ₃(n) qⁿ`,
* `ramSysE6 = 1 - 504 Σ_{n ≥ 1} σ₅(n) qⁿ`,

together with their constant and linear coefficients.
-/

open PowerSeries

namespace Ising3D

/-- `E₂ = 1 - 24 Σ_{n≥1} σ₁(n) qⁿ` -/
noncomputable def ramSysE2 : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℚ)

/-- `E₄ = 1 + 240 Σ_{n≥1} σ₃(n) qⁿ` -/
noncomputable def ramSysE4 : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℚ)

/-- `E₆ = 1 - 504 Σ_{n≥1} σ₅(n) qⁿ` -/
noncomputable def ramSysE6 : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℚ)

/-- The constant coefficient of `E₂` is `1`. -/
@[simp]
theorem ramSysE2_constantCoeff : constantCoeff ramSysE2 = 1 := by
  simp [ramSysE2, ← coeff_zero_eq_constantCoeff_apply]

/-- The constant coefficient of `E₄` is `1`. -/
@[simp]
theorem ramSysE4_constantCoeff : constantCoeff ramSysE4 = 1 := by
  simp [ramSysE4, ← coeff_zero_eq_constantCoeff_apply]

/-- The constant coefficient of `E₆` is `1`. -/
@[simp]
theorem ramSysE6_constantCoeff : constantCoeff ramSysE6 = 1 := by
  simp [ramSysE6, ← coeff_zero_eq_constantCoeff_apply]

/-- The coefficient of `q` in `E₂` is `-24`. -/
@[simp]
theorem ramSysE2_coeff_one : coeff 1 ramSysE2 = -24 := by
  simp [ramSysE2]

/-- The coefficient of `q` in `E₄` is `240`. -/
@[simp]
theorem ramSysE4_coeff_one : coeff 1 ramSysE4 = 240 := by
  simp [ramSysE4]

/-- The coefficient of `q` in `E₆` is `-504`. -/
@[simp]
theorem ramSysE6_coeff_one : coeff 1 ramSysE6 = -504 := by
  simp [ramSysE6]

end Ising3D
