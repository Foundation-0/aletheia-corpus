import Ising.PaperII.ClosedForms.Onsager.Definitions

/-!
# Stage NoGoH, part 1: the logarithm of Onsager's symbol, coefficient by coefficient

Onsager's symbol for a dispersion `a` (a Laurent polynomial in the angles) is

`P = noGoH_sym a = (1 + z²)² - 2z(1 - z²) a = 1 - 2a z + 2 z² + 2a z³ + z⁴` (`noGoH_coe_sym`).

By the logarithmic-derivative identity `P · δ(log P) = δ P` of the Onsager files
(`onsager_lg_mul_euler_log`; `δ = z d/dz`) the coefficients `λ_j = [z^j] δ(log P)`
(`noGoH_lam a j`; `λ_j = j [z^j] log P`, `noGoH_lam_eq`) satisfy the recursion
(`noGoH_lam_rec`)

`λ_j - 2a λ_{j-1} + 2 λ_{j-2} + 2a λ_{j-3} + λ_{j-4} = j [z^j] P`,

in which every coefficient is an integer. Solving it step by step gives `λ_1, …, λ_12` as
explicit polynomials in `a` with integer coefficients (`noGoH_lam_one`, …,
`noGoH_lam_twelve`):

`λ_1 = -2a`, `λ_2 = 4 - 4a²`, `λ_3 = 18a - 8a³`, `λ_4 = -4 + 48a² - 16a⁴`, …

These are the coefficients of `2 δ log(1 + z²) - Σ_{n ≥ 1} δ(Wⁿ) aⁿ / n` for
`W = 2z(1 - z²)/(1 + z²)²` (checked with exact arithmetic,
`evidence/onsager_2026_12_03/check_NoGoH.py`); the series `W` itself is not needed. No
hypothesis on `a` is used in this file, and no coefficient of the Ising model.
-/

set_option autoImplicit false

namespace Ising3D

/-- Onsager's symbol has the value `1` at `z = 0`. -/
theorem noGoH_constantCoeff_sym {m : ℕ} (a : onsager_Angle m) :
    MvPolynomial.constantCoeff (noGoH_sym a) = 1 := by
  simp [noGoH_sym]

/-- Onsager's symbol as a series in `z`: `1 - 2a z + 2 z² + 2a z³ + z⁴`. -/
theorem noGoH_coe_sym {m : ℕ} (a : onsager_Angle m) :
    ((noGoH_sym a : MvPolynomial (Fin 1) (onsager_Angle m)) : onsager_Ser 1 m) =
      1 + MvPowerSeries.C (-(2 * a)) * MvPowerSeries.X 0 ^ 1 +
        MvPowerSeries.C 2 * MvPowerSeries.X 0 ^ 2 +
        MvPowerSeries.C (2 * a) * MvPowerSeries.X 0 ^ 3 +
        MvPowerSeries.C 1 * MvPowerSeries.X 0 ^ 4 := by
  have h : noGoH_sym a = 1 + MvPolynomial.C (-(2 * a)) * MvPolynomial.X 0 ^ 1 +
      MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (2 * a) * MvPolynomial.X 0 ^ 3 +
      MvPolynomial.C 1 * MvPolynomial.X 0 ^ 4 := by
    rw [noGoH_sym]
    simp only [map_mul, map_neg, map_ofNat, map_one]
    ring
  rw [h]
  simp only [MvPolynomial.coe_add, MvPolynomial.coe_mul,
    MvPolynomial.coe_pow, MvPolynomial.coe_one, MvPolynomial.coe_C, MvPolynomial.coe_X]

/-- The coefficient of `z^j` in `c z^i G` is `c [z^{j-i}] G` if `i ≤ j` and `0` otherwise. -/
theorem noGoH_coeff_C_mul_X_pow_mul {R : Type*} [CommSemiring R] (c : R) (i j : ℕ)
    (G : MvPowerSeries (Fin 1) R) :
    MvPowerSeries.coeff (Finsupp.single 0 j)
      (MvPowerSeries.C c * MvPowerSeries.X 0 ^ i * G) =
      if i ≤ j then c * MvPowerSeries.coeff (Finsupp.single 0 (j - i)) G else 0 := by
  classical
  rw [MvPowerSeries.X_pow_eq, ← MvPowerSeries.monomial_zero_eq_C_apply,
    MvPowerSeries.monomial_mul_monomial, zero_add, mul_one, MvPowerSeries.coeff_monomial_mul]
  simp only [Finsupp.single_le_single, Finsupp.single_tsub]

/-- The coefficient of `z^j` in the product of Onsager's symbol with a series `G`:
`g_j - 2a g_{j-1} + 2 g_{j-2} + 2a g_{j-3} + g_{j-4}` (terms with a negative index are
absent). -/
theorem noGoH_coeff_sym_mul {m : ℕ} (a : onsager_Angle m) (G : onsager_Ser 1 m) (j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 j)
      (((noGoH_sym a : MvPolynomial (Fin 1) (onsager_Angle m)) : onsager_Ser 1 m) * G) =
      MvPowerSeries.coeff (Finsupp.single 0 j) G +
        (if 1 ≤ j then -(2 * a) * MvPowerSeries.coeff (Finsupp.single 0 (j - 1)) G else 0) +
        (if 2 ≤ j then 2 * MvPowerSeries.coeff (Finsupp.single 0 (j - 2)) G else 0) +
        (if 3 ≤ j then 2 * a * MvPowerSeries.coeff (Finsupp.single 0 (j - 3)) G else 0) +
        (if 4 ≤ j then 1 * MvPowerSeries.coeff (Finsupp.single 0 (j - 4)) G else 0) := by
  rw [noGoH_coe_sym]
  simp only [add_mul, one_mul, map_add, noGoH_coeff_C_mul_X_pow_mul]

/-- The coefficients of Onsager's symbol: `1, -2a, 2, 2a, 1` at `z⁰, …, z⁴` and `0` beyond. -/
theorem noGoH_coeff_sym {m : ℕ} (a : onsager_Angle m) (j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 j)
      ((noGoH_sym a : MvPolynomial (Fin 1) (onsager_Angle m)) : onsager_Ser 1 m) =
      if j = 0 then 1 else if j = 1 then -(2 * a) else if j = 2 then 2 else
        if j = 3 then 2 * a else if j = 4 then 1 else 0 := by
  have h := noGoH_coeff_sym_mul a 1 j
  rw [mul_one] at h
  rw [h]
  simp only [MvPowerSeries.coeff_one, Finsupp.single_eq_zero]
  rcases j with _ | _ | _ | _ | _ | j
  all_goals simp

/-- The coefficient `λ_j = [z^j] δ(log P)` of the Euler derivative `δ = z d/dz` of the
logarithm of Onsager's symbol `P = noGoH_sym a`; a Laurent polynomial in the angles. -/
noncomputable def noGoH_lam {m : ℕ} (a : onsager_Angle m) (j : ℕ) : onsager_Angle m :=
  MvPowerSeries.coeff (Finsupp.single 0 j) (onsager_euler 0 (onsager_log (noGoH_sym a)))

/-- `λ_j = j [z^j] log P`. -/
theorem noGoH_lam_eq {m : ℕ} (a : onsager_Angle m) (j : ℕ) :
    noGoH_lam a j =
      (j : onsager_Angle m) *
        MvPowerSeries.coeff (Finsupp.single 0 j) (onsager_log (noGoH_sym a)) := by
  rw [noGoH_lam, onsager_lg_coeff_euler, Finsupp.single_eq_same]

/-- **The recursion for the logarithm of Onsager's symbol**, from `P · δ(log P) = δ P`:
`λ_j - 2a λ_{j-1} + 2 λ_{j-2} + 2a λ_{j-3} + λ_{j-4} = j [z^j] P`. -/
theorem noGoH_lam_rec {m : ℕ} (a : onsager_Angle m) (j : ℕ) :
    noGoH_lam a j +
        (if 1 ≤ j then -(2 * a) * noGoH_lam a (j - 1) else 0) +
        (if 2 ≤ j then 2 * noGoH_lam a (j - 2) else 0) +
        (if 3 ≤ j then 2 * a * noGoH_lam a (j - 3) else 0) +
        (if 4 ≤ j then 1 * noGoH_lam a (j - 4) else 0) =
      (j : onsager_Angle m) * (if j = 0 then 1 else if j = 1 then -(2 * a) else
        if j = 2 then 2 else if j = 3 then 2 * a else if j = 4 then 1 else 0) := by
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single 0 j))
    (onsager_lg_mul_euler_log 0 (noGoH_sym a) (noGoH_constantCoeff_sym a))
  have h2 : MvPowerSeries.coeff (Finsupp.single 0 j) (onsager_euler 0
      ((noGoH_sym a : MvPolynomial (Fin 1) (onsager_Angle m)) : onsager_Ser 1 m)) =
      (j : onsager_Angle m) * (if j = 0 then 1 else if j = 1 then -(2 * a) else
        if j = 2 then 2 else if j = 3 then 2 * a else if j = 4 then 1 else 0) := by
    rw [onsager_lg_coeff_euler, Finsupp.single_eq_same, noGoH_coeff_sym]
  rw [noGoH_coeff_sym_mul, h2] at h
  exact h

/-- `λ_0 = 0`. -/
theorem noGoH_lam_zero {m : ℕ} (a : onsager_Angle m) : noGoH_lam a 0 = 0 := by
  have h := noGoH_lam_rec a 0
  simpa using h

/-- `λ_1 = -2a`. -/
theorem noGoH_lam_one {m : ℕ} (a : onsager_Angle m) : noGoH_lam a 1 = -(2 * a) := by
  have h := noGoH_lam_rec a 1
  norm_num [noGoH_lam_zero] at h
  linear_combination h

/-- `λ_2 = 4 - 4a²`. -/
theorem noGoH_lam_two {m : ℕ} (a : onsager_Angle m) : noGoH_lam a 2 = 4 - 4 * a ^ 2 := by
  have h := noGoH_lam_rec a 2
  norm_num [noGoH_lam_zero, noGoH_lam_one] at h
  linear_combination h

/-- `λ_3 = 18a - 8a³`. -/
theorem noGoH_lam_three {m : ℕ} (a : onsager_Angle m) : noGoH_lam a 3 = 18 * a - 8 * a ^ 3 := by
  have h := noGoH_lam_rec a 3
  norm_num [noGoH_lam_zero, noGoH_lam_one, noGoH_lam_two] at h
  linear_combination h

/-- `λ_4 = -4 + 48a² - 16a⁴`. -/
theorem noGoH_lam_four {m : ℕ} (a : onsager_Angle m) :
    noGoH_lam a 4 = -4 + 48 * a ^ 2 - 16 * a ^ 4 := by
  have h := noGoH_lam_rec a 4
  norm_num [noGoH_lam_zero, noGoH_lam_one, noGoH_lam_two, noGoH_lam_three] at h
  linear_combination h

/-- `λ_5 = -50a + 120a³ - 32a⁵`. -/
theorem noGoH_lam_five {m : ℕ} (a : onsager_Angle m) :
    noGoH_lam a 5 = -(50 * a) + 120 * a ^ 3 - 32 * a ^ 5 := by
  have h := noGoH_lam_rec a 5
  norm_num [noGoH_lam_one, noGoH_lam_two, noGoH_lam_three, noGoH_lam_four] at h
  linear_combination h

/-- `λ_6 = 4 - 228a² + 288a⁴ - 64a⁶`. -/
theorem noGoH_lam_six {m : ℕ} (a : onsager_Angle m) :
    noGoH_lam a 6 = 4 - 228 * a ^ 2 + 288 * a ^ 4 - 64 * a ^ 6 := by
  have h := noGoH_lam_rec a 6
  norm_num [noGoH_lam_two, noGoH_lam_three, noGoH_lam_four, noGoH_lam_five] at h
  linear_combination h

/-- `λ_7 = 98a - 784a³ + 672a⁵ - 128a⁷`. -/
theorem noGoH_lam_seven {m : ℕ} (a : onsager_Angle m) :
    noGoH_lam a 7 = 98 * a - 784 * a ^ 3 + 672 * a ^ 5 - 128 * a ^ 7 := by
  have h := noGoH_lam_rec a 7
  norm_num [noGoH_lam_three, noGoH_lam_four, noGoH_lam_five, noGoH_lam_six] at h
  linear_combination h

/-- `λ_8 = -4 + 704a² - 2368a⁴ + 1536a⁶ - 256a⁸`. -/
theorem noGoH_lam_eight {m : ℕ} (a : onsager_Angle m) :
    noGoH_lam a 8 = -4 + 704 * a ^ 2 - 2368 * a ^ 4 + 1536 * a ^ 6 - 256 * a ^ 8 := by
  have h := noGoH_lam_rec a 8
  norm_num [noGoH_lam_four, noGoH_lam_five, noGoH_lam_six, noGoH_lam_seven] at h
  linear_combination h

/-- `λ_9 = -162a + 3312a³ - 6624a⁵ + 3456a⁷ - 512a⁹`. -/
theorem noGoH_lam_nine {m : ℕ} (a : onsager_Angle m) :
    noGoH_lam a 9 = -(162 * a) + 3312 * a ^ 3 - 6624 * a ^ 5 + 3456 * a ^ 7 - 512 * a ^ 9 := by
  have h := noGoH_lam_rec a 9
  norm_num [noGoH_lam_five, noGoH_lam_six, noGoH_lam_seven, noGoH_lam_eight] at h
  linear_combination h

/-- `λ_10 = 4 - 1700a² + 12640a⁴ - 17600a⁶ + 7680a⁸ - 1024a¹⁰`. -/
theorem noGoH_lam_ten {m : ℕ} (a : onsager_Angle m) :
    noGoH_lam a 10 =
      4 - 1700 * a ^ 2 + 12640 * a ^ 4 - 17600 * a ^ 6 + 7680 * a ^ 8 - 1024 * a ^ 10 := by
  have h := noGoH_lam_rec a 10
  norm_num [noGoH_lam_six, noGoH_lam_seven, noGoH_lam_eight, noGoH_lam_nine] at h
  linear_combination h

/-- `λ_11 = 242a - 10648a³ + 42592a⁵ - 45056a⁷ + 16896a⁹ - 2048a¹¹`. -/
theorem noGoH_lam_eleven {m : ℕ} (a : onsager_Angle m) :
    noGoH_lam a 11 =
      242 * a - 10648 * a ^ 3 + 42592 * a ^ 5 - 45056 * a ^ 7 + 16896 * a ^ 9 - 2048 * a ^ 11 := by
  have h := noGoH_lam_rec a 11
  norm_num [noGoH_lam_seven, noGoH_lam_eight, noGoH_lam_nine, noGoH_lam_ten] at h
  linear_combination h

/-- `λ_12 = -4 + 3504a² - 50832a⁴ + 132096a⁶ - 112128a⁸ + 36864a¹⁰ - 4096a¹²`. -/
theorem noGoH_lam_twelve {m : ℕ} (a : onsager_Angle m) :
    noGoH_lam a 12 =
      -4 + 3504 * a ^ 2 - 50832 * a ^ 4 + 132096 * a ^ 6 - 112128 * a ^ 8 + 36864 * a ^ 10 -
        4096 * a ^ 12 := by
  have h := noGoH_lam_rec a 12
  norm_num [noGoH_lam_eight, noGoH_lam_nine, noGoH_lam_ten, noGoH_lam_eleven] at h
  linear_combination h

end Ising3D
