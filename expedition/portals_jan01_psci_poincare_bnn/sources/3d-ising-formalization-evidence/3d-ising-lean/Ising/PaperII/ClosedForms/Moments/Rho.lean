import Ising.PaperII.ClosedForms.Moments.Definitions
import Ising.PaperII.MagneticField.Activity.Main
import Ising.Shared.DifferentialEquations.Linear.GenDegCriterion
import Ising.Shared.LowTemperature.DifferentialEquations.DegreeArgument

/-!
# Stage ExAS (shared facts): the series `G₁ = ζ - (1 + ζ) ρ` satisfies no differential equation

The question of the files `ExAR*`, `ExAS*`, `ExAT*`, `ExAU*` is whether the array
`a(n, k) = [y^k] B_n` has a closed form (`ExARDefs.lean`). Both routes of the disproof end at
the down-spin density `ρ(y, ζ)` of the model in a field. This file prepares that end point as
a two-variable complex series in the variable order of `ExARDefs.lean` (variable `0` is the
parameter `ζ`, variable `1` is `y`):

* `exAS_rho`: the density `ρ` with complex coefficients, `[ζ^a y^m] = [y^m ζ^a] exAO_rho`
  (the library's `exAO_rho` has the opposite variable order);
* `exAS_G1 = ζ - (1 + ζ) ρ`, the right-hand side of the density-back identity
  `(1 - ζ) Ã(ζ/(1+ζ)², y) = ζ - (1 + ζ) ρ(y, ζ)` (proved in `ExASBack.lean`);
* `exAS_G1_poly`: every coefficient `[y^m] G₁` is a polynomial in `ζ` (support law
  `27 n² ≤ r³` for `[y^r ζ^n] ρ`);
* `exAS_G1_superlinear`: the degrees of these polynomials are not bounded by a linear function
  of `m`: for odd `ℓ` the coefficient of `ζ^{ℓ³+1} y^{3ℓ²}` is minus the cube coefficient
  `[y^{3ℓ²} ζ^{ℓ³}] ρ`, which is odd, hence nonzero (only its parity is used);
* `exAS_rho_not_ADE`: `G₁` satisfies no algebraic differential equation in `y` over `ℂ(ζ, y)`,
  neither with the Euler derivative `y ∂/∂y` (`lowT_SatisfiesADEu`) nor with `∂/∂y`
  (`lowT_SatisfiesADEuOrd`).
-/

set_option autoImplicit false

namespace Ising3D

/-! ### Two-variable coefficient tools -/

/-- The coefficient of `ζ^{a+1} y^m` in `ζ F` is the coefficient of `ζ^a y^m` in `F`
(variable `0` is `ζ`). -/
theorem exAS_coeff_X_mul_succ (F : MvPowerSeries (Fin 2) ℂ) (a m : ℕ) :
    MvPowerSeries.coeff (lowT_mono (a + 1) m) (MvPowerSeries.X 0 * F) =
      MvPowerSeries.coeff (lowT_mono a m) F := by
  have h : lowT_mono (a + 1) m = Finsupp.single 0 1 + lowT_mono a m := by
    rw [lowT_mono, lowT_mono, Finsupp.single_add]
    abel
  rw [h, MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul, one_mul]

/-- The coefficient of `ζ^0 y^m` in `ζ F` vanishes. -/
theorem exAS_coeff_X_mul_zero (F : MvPowerSeries (Fin 2) ℂ) (m : ℕ) :
    MvPowerSeries.coeff (lowT_mono 0 m) (MvPowerSeries.X 0 * F) = 0 :=
  MvPowerSeries.X_dvd_iff.1 (dvd_mul_right _ _) _ (lowTM_mono_zero 0 m)

/-- The coefficient of `ζ^a y^m` in the series `ζ`. -/
theorem exAS_coeff_X (a m : ℕ) :
    MvPowerSeries.coeff (lowT_mono a m) (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) =
      if a = 1 ∧ m = 0 then 1 else 0 := by
  have h : (Finsupp.single 0 1 : Fin 2 →₀ ℕ) = lowT_mono 1 0 := by
    rw [lowT_mono, Finsupp.single_zero, add_zero]
  rw [MvPowerSeries.coeff_X, h]
  simp only [lowTM_mono_inj]

/-! ### The density and `G₁` -/

/-- The down-spin density `ρ` of the model in a field as a two-variable complex series in the
variable order of `ExARDefs.lean`: variable `0` is `ζ = e^{-2h}`, variable `1` is
`y = e^{-4K}`. Its coefficient of `ζ^a y^m` is the integer `[y^m ζ^a] exAO_rho`. -/
noncomputable def exAS_rho : MvPowerSeries (Fin 2) ℂ :=
  fun e ↦ ((MvPowerSeries.coeff (lowT_mono (e 1) (e 0)) exAO_rho : ℤ) : ℂ)

/-- The series `G₁(ζ, y) = ζ - (1 + ζ) ρ(y, ζ)`: variable `0` is `ζ`, variable `1` is `y`. By
the density-back identity it equals `(1 - ζ) Ã(ζ/(1+ζ)², y)` (`exAS_density_back`). -/
noncomputable def exAS_G1 : MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.X 0 - (1 + MvPowerSeries.X 0) * exAS_rho

/-- The coefficients of `exAS_rho` are those of `exAO_rho` with the two variables exchanged. -/
theorem exAS_rho_coeff (a m : ℕ) :
    MvPowerSeries.coeff (lowT_mono a m) exAS_rho =
      ((MvPowerSeries.coeff (lowT_mono m a) exAO_rho : ℤ) : ℂ) := by
  rw [MvPowerSeries.coeff_apply, exAS_rho, lowTM_mono_zero, lowTM_mono_one]

/-- The coefficients of the density are minus those of the moment polynomials:
`[ζ^a y^m] ρ = -[y^m] q_a`. -/
theorem exAS_rho_coeff_q (a m : ℕ) :
    MvPowerSeries.coeff (lowT_mono a m) exAS_rho = -(((exAE_q a).coeff m : ℤ) : ℂ) := by
  rw [exAS_rho_coeff, exAO_coeff_rho_q, Int.cast_neg]

/-- The support law for the density: `[ζ^a y^m] ρ = 0` if `a = 0` or `m³ < 27 a²`. -/
theorem exAS_rho_coeff_eq_zero (a m : ℕ) (h : a = 0 ∨ m ^ 3 < 27 * a ^ 2) :
    MvPowerSeries.coeff (lowT_mono a m) exAS_rho = 0 := by
  rw [exAS_rho_coeff, exAO_coeff_rho_eq_zero m a (by tauto), Int.cast_zero]

/-- The coefficients of `G₁` in the rows `a ≥ 1`:
`[ζ^{a+1} y^m] G₁ = [a = 0][m = 0] - [ζ^{a+1} y^m] ρ - [ζ^a y^m] ρ`. -/
theorem exAS_G1_coeff_succ (a m : ℕ) :
    MvPowerSeries.coeff (lowT_mono (a + 1) m) exAS_G1 =
      (if a = 0 ∧ m = 0 then 1 else 0) - MvPowerSeries.coeff (lowT_mono (a + 1) m) exAS_rho -
        MvPowerSeries.coeff (lowT_mono a m) exAS_rho := by
  rw [exAS_G1, add_mul, one_mul, map_sub, map_add, exAS_coeff_X_mul_succ, exAS_coeff_X]
  simp only [Nat.add_eq_right]
  ring

/-- The row `a = 0` of `G₁` vanishes: `[ζ^0 y^m] G₁ = 0`. -/
theorem exAS_G1_coeff_zero (m : ℕ) : MvPowerSeries.coeff (lowT_mono 0 m) exAS_G1 = 0 := by
  rw [exAS_G1, add_mul, one_mul, map_sub, map_add, exAS_coeff_X_mul_zero, exAS_coeff_X,
    exAS_rho_coeff_eq_zero 0 m (Or.inl rfl)]
  simp

/-! ### Polynomial coefficients of superlinear degree -/

/-- **The coefficients of `G₁` are polynomials in `ζ`:** `[ζ^a y^m] G₁ = 0` for
`a > m³ + 1`, by the support law of the density. -/
theorem exAS_G1_coeff_eq_zero (a m : ℕ) (h : m ^ 3 + 1 < a) :
    MvPowerSeries.coeff (lowT_mono a m) exAS_G1 = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hb : m ^ 3 < b := by omega
  have hb2 : b ≤ b ^ 2 := Nat.le_self_pow (by norm_num) b
  have hb3 : b + 1 ≤ (b + 1) ^ 2 := Nat.le_self_pow (by norm_num) (b + 1)
  rw [exAS_G1_coeff_succ, exAS_rho_coeff_eq_zero (b + 1) m (Or.inr (by omega)),
    exAS_rho_coeff_eq_zero b m (Or.inr (by omega))]
  have hb0 : ¬(b = 0 ∧ m = 0) := by omega
  simp only [hb0, ↓reduceIte, sub_zero]

/-- The hypothesis `hpoly` of the degree criterion for `G₁`: for every `m` the coefficient of
`y^m` is a polynomial in `ζ`. -/
theorem exAS_G1_poly (m : ℕ) :
    ∃ D : ℕ, ∀ a : ℕ, D < a → MvPowerSeries.coeff (lowT_mono a m) exAS_G1 = 0 :=
  ⟨m ^ 3 + 1, fun a ha ↦ exAS_G1_coeff_eq_zero a m ha⟩

/-- The cube coefficient of the density is nonzero for odd side `ℓ`: `[y^{3ℓ²} ζ^{ℓ³}] ρ ≠ 0`
(it is odd, `exAO_exposed_odd`; its value is not used). -/
theorem exAS_cube_coeff_ne_zero (l : ℕ) (hl : Odd l) :
    MvPowerSeries.coeff (lowT_mono (3 * l ^ 2) (l ^ 3)) exAO_rho ≠ 0 := by
  intro h0
  have h := exAO_exposed_odd l hl
  rw [show 6 * l ^ 2 = 2 * (3 * l ^ 2) by ring, exAO_c_two_mul, h0, Int.cast_zero] at h
  exact zero_ne_one h

/-- The top coefficients of `G₁` along cubes: for odd `ℓ`,
`[ζ^{ℓ³+1} y^{3ℓ²}] G₁ = -[y^{3ℓ²} ζ^{ℓ³}] ρ ≠ 0`. -/
theorem exAS_G1_cube_coeff_ne_zero (l : ℕ) (hl : Odd l) :
    MvPowerSeries.coeff (lowT_mono (l ^ 3 + 1) (3 * l ^ 2)) exAS_G1 ≠ 0 := by
  have hpos : 0 < l := hl.pos
  have hl3 : 0 < l ^ 3 := pow_pos hpos 3
  have h1 : (3 * l ^ 2) ^ 3 < 27 * (l ^ 3 + 1) ^ 2 := by nlinarith
  have h0 : ¬(l ^ 3 = 0 ∧ 3 * l ^ 2 = 0) := by omega
  rw [exAS_G1_coeff_succ, exAS_rho_coeff_eq_zero (l ^ 3 + 1) (3 * l ^ 2) (Or.inr h1),
    exAS_rho_coeff]
  simp only [h0, ↓reduceIte, sub_zero, zero_sub, ne_eq, neg_eq_zero, Int.cast_eq_zero]
  exact exAS_cube_coeff_ne_zero l hl

/-- **Superlinear degrees.** The hypothesis `hsup` of the degree criterion for `G₁`: for every
`A` there are `a, m` with `a > A (m + 1)` and `[ζ^a y^m] G₁ ≠ 0`, namely
`(a, m) = (ℓ³ + 1, 3ℓ²)` with `ℓ = 6A + 3`. -/
theorem exAS_G1_superlinear (A : ℕ) :
    ∃ a m : ℕ, A * (m + 1) < a ∧ MvPowerSeries.coeff (lowT_mono a m) exAS_G1 ≠ 0 := by
  refine ⟨(6 * A + 3) ^ 3 + 1, 3 * (6 * A + 3) ^ 2, ?_,
    exAS_G1_cube_coeff_ne_zero (6 * A + 3) ⟨3 * A + 1, by ring⟩⟩
  nlinarith [Nat.zero_le A, sq_nonneg A]

/-! ### No differential equation in `y` -/

/-- `G₁ = ζ - (1 + ζ) ρ` satisfies no algebraic differential equation in `y` over `ℂ(ζ, y)`
with the Euler derivative `y ∂/∂y`. -/
theorem exAS_G1_not_ADEu : ¬ lowT_SatisfiesADEu exAS_G1 :=
  genDeg_not_ADEu_of_superlinear exAS_G1 exAS_G1_poly exAS_G1_superlinear

/-- `G₁ = ζ - (1 + ζ) ρ` satisfies no algebraic differential equation in `y` over `ℂ(ζ, y)`
with the ordinary derivative `∂/∂y`. -/
theorem exAS_G1_not_ADEuOrd : ¬ lowT_SatisfiesADEuOrd exAS_G1 :=
  fun h ↦ exAS_G1_not_ADEu (lowT_ADEu_of_ADEuOrd exAS_G1 h)

/-- **The density satisfies no algebraic differential equation in `y`.** The series
`G₁(ζ, y) = ζ - (1 + ζ) ρ(y, ζ)` (variable `0` is `ζ`, variable `1` is `y`) has polynomial
coefficients in `ζ` and satisfies no algebraic differential equation in `y` over `ℂ(ζ, y)`,
with either convention for the derivative. -/
theorem exAS_rho_not_ADE :
    (∀ m : ℕ, ∃ D : ℕ, ∀ a : ℕ, D < a → MvPowerSeries.coeff (lowT_mono a m) exAS_G1 = 0) ∧
      ¬ lowT_SatisfiesADEu exAS_G1 ∧ ¬ lowT_SatisfiesADEuOrd exAS_G1 :=
  ⟨exAS_G1_poly, exAS_G1_not_ADEu, exAS_G1_not_ADEuOrd⟩

end Ising3D
