import Ising.Shared.ModularForms.Ramanujan.Eisenstein
import Ising.Shared.ModularForms.Ramanujan.Subst

/-!
# Ramanujan's differential system for `E₂`, `E₄`, `E₆` over `ℚ`, and uniqueness

With `θ = X d/dX` on `ℚ⟦X⟧` and the formal Eisenstein series `ramSysE2`, `ramSysE4`, `ramSysE6`:

* `ramSys_E2`, `ramSys_E4`, `ramSys_E6`: Ramanujan's identities
  `θE₂ = (E₂² - E₄)/12`, `θE₄ = (E₂E₄ - E₆)/3`, `θE₆ = (E₂E₆ - E₄²)/2`
  as identities of formal power series over `ℚ` (descended from the identities over `ℂ` of
  `RamSysEisenstein`, which come from Mathlib's analytic Ramanujan formulas);
* `ramSys_theta_expand`: `θ (f(q^d)) = d (θ f)(q^d)`;
* `ramSys_unique`: a solution of the `d`-scaled system
  `θY₂ = ω (d/12)(Y₂² - Y₄)`, `θY₄ = ω (d/3)(Y₂Y₄ - Y₆)`, `θY₆ = ω (d/2)(Y₂Y₆ - Y₄²)`
  with constant coefficients `(1, 1, 1)` is determined by the coefficient of `X^d` of `Y₂`;
* `ramSys_expand_E2`, `ramSys_expand_E4`, `ramSys_expand_E6`, `ramSys_expand_constantCoeff`,
  `ramSys_expand_E2_coeff`, `ramSys_eq_expand`: the triple `E_k(q^d)` solves the `d`-scaled
  system with `ω = 1`, and is the only solution with constant coefficients `1` and coefficient
  `-24` of `X^d` in the first component;
* `ramSys_subst_E2`, `ramSys_subst_E4`, `ramSys_subst_E6`, `ramSys_subst_constantCoeff`,
  `ramSys_subst_E2_coeff`, `ramSys_eq_subst`: the same for the pulled-back triple `E_k(Q^d)`,
  where `Q` has no constant coefficient and `θQ = ωQ`.
-/

open PowerSeries

namespace Ising3D

/-! ### Ramanujan's identities over `ℚ` -/

/-- Ramanujan: `θE₂ = (E₂² - E₄)/12`, with `θ = q d/dq`, as formal power series over `ℚ`. -/
theorem ramSys_E2 : X * derivative ramSysE2 = C (1 / 12 : ℚ) * (ramSysE2 ^ 2 - ramSysE4) := by
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  have h := ramSys_E2_complex
  simp only [ramSysE2C, ramSysE4C] at h
  rw [map_mul, map_mul, map_sub, map_pow, map_X, map_C, ramSys_map_derivative, h]
  simp

/-- Ramanujan: `θE₄ = (E₂E₄ - E₆)/3`, with `θ = q d/dq`, as formal power series over `ℚ`. -/
theorem ramSys_E4 :
    X * derivative ramSysE4 = C (1 / 3 : ℚ) * (ramSysE2 * ramSysE4 - ramSysE6) := by
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  have h := ramSys_E4_complex
  simp only [ramSysE2C, ramSysE4C, ramSysE6C] at h
  rw [map_mul, map_mul, map_sub, map_mul, map_X, map_C, ramSys_map_derivative, h]
  simp

/-- Ramanujan: `θE₆ = (E₂E₆ - E₄²)/2`, with `θ = q d/dq`, as formal power series over `ℚ`. -/
theorem ramSys_E6 :
    X * derivative ramSysE6 = C (1 / 2 : ℚ) * (ramSysE2 * ramSysE6 - ramSysE4 ^ 2) := by
  apply PowerSeries.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  have h := ramSys_E6_complex
  simp only [ramSysE2C, ramSysE4C, ramSysE6C] at h
  rw [map_mul, map_mul, map_sub, map_mul, map_pow, map_X, map_C, ramSys_map_derivative, h]
  simp

/-! ### Scaling and uniqueness -/

/-- scaling `q ↦ q^d`: `θ (f(q^d)) = d · (θ f)(q^d)` -/
theorem ramSys_theta_expand (d : ℕ) (hd : d ≠ 0) (f : PowerSeries ℚ) :
    X * derivative (PowerSeries.expand d hd f) =
      C (d : ℚ) * PowerSeries.expand d hd (X * derivative f) :=
  ramSys_theta_expand_aux d hd f

/-- **Uniqueness.** Let `d ≥ 1` and `ω` a power series with constant coefficient `1`. Two triples
of power series with constant coefficients `(1, 1, 1)` that both solve
`θY₂ = ω·(d/12)(Y₂² - Y₄)`, `θY₄ = ω·(d/3)(Y₂Y₄ - Y₆)`, `θY₆ = ω·(d/2)(Y₂Y₆ - Y₄²)`
and have the same coefficient of `X^d` in the first component are equal. -/
theorem ramSys_unique (d : ℕ) (hd : 1 ≤ d) (ω : PowerSeries ℚ) (hω : constantCoeff ω = 1)
    (Y2 Y4 Y6 Z2 Z4 Z6 : PowerSeries ℚ)
    (hY0 : constantCoeff Y2 = 1 ∧ constantCoeff Y4 = 1 ∧ constantCoeff Y6 = 1)
    (hZ0 : constantCoeff Z2 = 1 ∧ constantCoeff Z4 = 1 ∧ constantCoeff Z6 = 1)
    (hY2 : X * derivative Y2 = ω * C ((d : ℚ) / 12) * (Y2 ^ 2 - Y4))
    (hY4 : X * derivative Y4 = ω * C ((d : ℚ) / 3) * (Y2 * Y4 - Y6))
    (hY6 : X * derivative Y6 = ω * C ((d : ℚ) / 2) * (Y2 * Y6 - Y4 ^ 2))
    (hZ2 : X * derivative Z2 = ω * C ((d : ℚ) / 12) * (Z2 ^ 2 - Z4))
    (hZ4 : X * derivative Z4 = ω * C ((d : ℚ) / 3) * (Z2 * Z4 - Z6))
    (hZ6 : X * derivative Z6 = ω * C ((d : ℚ) / 2) * (Z2 * Z6 - Z4 ^ 2))
    (hd2 : coeff d Y2 = coeff d Z2) : Y2 = Z2 ∧ Y4 = Z4 ∧ Y6 = Z6 :=
  ramSys_unique_aux d hd ω hω Y2 Y4 Y6 Z2 Z4 Z6 hY0 hZ0 hY2 hY4 hY6 hZ2 hZ4 hZ6 hd2

/-! ### The scaled triple `E_k(q^d)` -/

/-- The constant `d/c` splits as `d · (1/c)` in `ℚ⟦X⟧`. -/
theorem ramSys_C_div (d : ℕ) (c : ℚ) :
    (C ((d : ℚ) / c) : PowerSeries ℚ) = C (d : ℚ) * C (1 / c) := by
  rw [← map_mul, mul_one_div]

/-- The scaled series `E_k(q^d)` solve the first equation of the `d`-scaled system (`ω = 1`):
`θ E₂(q^d) = (d/12) (E₂(q^d)² - E₄(q^d))`. -/
theorem ramSys_expand_E2 (d : ℕ) (hd : d ≠ 0) :
    X * derivative (PowerSeries.expand d hd ramSysE2) =
      C ((d : ℚ) / 12) * ((PowerSeries.expand d hd ramSysE2) ^ 2
        - PowerSeries.expand d hd ramSysE4) := by
  rw [ramSys_theta_expand, ramSys_E2, map_mul, expand_C, map_sub, map_pow, ramSys_C_div]
  ring

/-- The scaled series `E_k(q^d)` solve the second equation of the `d`-scaled system (`ω = 1`):
`θ E₄(q^d) = (d/3) (E₂(q^d) E₄(q^d) - E₆(q^d))`. -/
theorem ramSys_expand_E4 (d : ℕ) (hd : d ≠ 0) :
    X * derivative (PowerSeries.expand d hd ramSysE4) =
      C ((d : ℚ) / 3) * (PowerSeries.expand d hd ramSysE2 * PowerSeries.expand d hd ramSysE4
        - PowerSeries.expand d hd ramSysE6) := by
  rw [ramSys_theta_expand, ramSys_E4, map_mul, expand_C, map_sub, map_mul, ramSys_C_div]
  ring

/-- The scaled series `E_k(q^d)` solve the third equation of the `d`-scaled system (`ω = 1`):
`θ E₆(q^d) = (d/2) (E₂(q^d) E₆(q^d) - E₄(q^d)²)`. -/
theorem ramSys_expand_E6 (d : ℕ) (hd : d ≠ 0) :
    X * derivative (PowerSeries.expand d hd ramSysE6) =
      C ((d : ℚ) / 2) * (PowerSeries.expand d hd ramSysE2 * PowerSeries.expand d hd ramSysE6
        - (PowerSeries.expand d hd ramSysE4) ^ 2) := by
  rw [ramSys_theta_expand, ramSys_E6, map_mul, expand_C, map_sub, map_mul, map_pow,
    ramSys_C_div]
  ring

/-- The scaled series `E_k(q^d)` have constant coefficient `1`. -/
theorem ramSys_expand_constantCoeff (d : ℕ) (hd : d ≠ 0) :
    constantCoeff (PowerSeries.expand d hd ramSysE2) = 1 ∧
      constantCoeff (PowerSeries.expand d hd ramSysE4) = 1 ∧
      constantCoeff (PowerSeries.expand d hd ramSysE6) = 1 := by
  simp

/-- The coefficient of `X^d` in `E₂(q^d)` is `-24`. -/
theorem ramSys_expand_E2_coeff (d : ℕ) (hd : d ≠ 0) :
    coeff d (PowerSeries.expand d hd ramSysE2) = -24 := by
  have h := coeff_expand_mul d hd ramSysE2 1
  rwa [mul_one, ramSysE2_coeff_one] at h

/-- **Characterisation of the scaled triple.** For `d ≥ 1`, a triple of power series with
constant coefficients `(1, 1, 1)` solving the `d`-scaled Ramanujan system (with `ω = 1`)
`θY₂ = (d/12)(Y₂² - Y₄)`, `θY₄ = (d/3)(Y₂Y₄ - Y₆)`, `θY₆ = (d/2)(Y₂Y₆ - Y₄²)`,
and with coefficient `-24` of `X^d` in `Y₂`, is `(E₂(q^d), E₄(q^d), E₆(q^d))`. -/
theorem ramSys_eq_expand (d : ℕ) (hd : d ≠ 0) (Y2 Y4 Y6 : PowerSeries ℚ)
    (hY0 : constantCoeff Y2 = 1 ∧ constantCoeff Y4 = 1 ∧ constantCoeff Y6 = 1)
    (hY2 : X * derivative Y2 = C ((d : ℚ) / 12) * (Y2 ^ 2 - Y4))
    (hY4 : X * derivative Y4 = C ((d : ℚ) / 3) * (Y2 * Y4 - Y6))
    (hY6 : X * derivative Y6 = C ((d : ℚ) / 2) * (Y2 * Y6 - Y4 ^ 2))
    (hd2 : coeff d Y2 = -24) :
    Y2 = PowerSeries.expand d hd ramSysE2 ∧ Y4 = PowerSeries.expand d hd ramSysE4 ∧
      Y6 = PowerSeries.expand d hd ramSysE6 := by
  refine ramSys_unique d (Nat.one_le_iff_ne_zero.mpr hd) 1 (map_one _) Y2 Y4 Y6 _ _ _ hY0
    (ramSys_expand_constantCoeff d hd) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [one_mul, hY2]
  · rw [one_mul, hY4]
  · rw [one_mul, hY6]
  · rw [one_mul, ramSys_expand_E2]
  · rw [one_mul, ramSys_expand_E4]
  · rw [one_mul, ramSys_expand_E6]
  · rw [hd2, ramSys_expand_E2_coeff]

/-! ### The pulled-back triple `E_k(Q^d)` -/

/-- Pull-back along `q = Q(h)^d`, first equation: if `Q` has no constant coefficient and
`θQ = ωQ`, then `θ E₂(Q^d) = ω (d/12) (E₂(Q^d)² - E₄(Q^d))`. -/
theorem ramSys_subst_E2 (d : ℕ) (hd : 1 ≤ d) (Q ω : PowerSeries ℚ) (hQ : constantCoeff Q = 0)
    (hθ : X * derivative Q = ω * Q) :
    X * derivative (ramSysE2.subst (Q ^ d)) =
      ω * C ((d : ℚ) / 12) * ((ramSysE2.subst (Q ^ d)) ^ 2 - ramSysE4.subst (Q ^ d)) := by
  have hs := ramSys_hasSubst_pow d hd Q hQ
  rw [ramSys_theta_subst d hd Q ω hQ hθ, ramSys_E2, ramSys_subst_C_mul d hd Q hQ, subst_sub hs,
    subst_pow hs, ramSys_C_div]
  ring

/-- Pull-back along `q = Q(h)^d`, second equation: if `Q` has no constant coefficient and
`θQ = ωQ`, then `θ E₄(Q^d) = ω (d/3) (E₂(Q^d) E₄(Q^d) - E₆(Q^d))`. -/
theorem ramSys_subst_E4 (d : ℕ) (hd : 1 ≤ d) (Q ω : PowerSeries ℚ) (hQ : constantCoeff Q = 0)
    (hθ : X * derivative Q = ω * Q) :
    X * derivative (ramSysE4.subst (Q ^ d)) =
      ω * C ((d : ℚ) / 3) * (ramSysE2.subst (Q ^ d) * ramSysE4.subst (Q ^ d)
        - ramSysE6.subst (Q ^ d)) := by
  have hs := ramSys_hasSubst_pow d hd Q hQ
  rw [ramSys_theta_subst d hd Q ω hQ hθ, ramSys_E4, ramSys_subst_C_mul d hd Q hQ, subst_sub hs,
    subst_mul hs, ramSys_C_div]
  ring

/-- Pull-back along `q = Q(h)^d`, third equation: if `Q` has no constant coefficient and
`θQ = ωQ`, then `θ E₆(Q^d) = ω (d/2) (E₂(Q^d) E₆(Q^d) - E₄(Q^d)²)`. -/
theorem ramSys_subst_E6 (d : ℕ) (hd : 1 ≤ d) (Q ω : PowerSeries ℚ) (hQ : constantCoeff Q = 0)
    (hθ : X * derivative Q = ω * Q) :
    X * derivative (ramSysE6.subst (Q ^ d)) =
      ω * C ((d : ℚ) / 2) * (ramSysE2.subst (Q ^ d) * ramSysE6.subst (Q ^ d)
        - (ramSysE4.subst (Q ^ d)) ^ 2) := by
  have hs := ramSys_hasSubst_pow d hd Q hQ
  rw [ramSys_theta_subst d hd Q ω hQ hθ, ramSys_E6, ramSys_subst_C_mul d hd Q hQ, subst_sub hs,
    subst_mul hs, subst_pow hs, ramSys_C_div]
  ring

/-- The pulled-back series `E_k(Q^d)` have constant coefficient `1`. -/
theorem ramSys_subst_constantCoeff (d : ℕ) (hd : 1 ≤ d) (Q : PowerSeries ℚ)
    (hQ : constantCoeff Q = 0) :
    constantCoeff (ramSysE2.subst (Q ^ d)) = 1 ∧ constantCoeff (ramSysE4.subst (Q ^ d)) = 1 ∧
      constantCoeff (ramSysE6.subst (Q ^ d)) = 1 := by
  simp [ramSys_constantCoeff_subst d hd Q hQ]

/-- The coefficient of `X^d` in `E₂(Q^d)` is `-24 Q₁^d`. -/
theorem ramSys_subst_E2_coeff (d : ℕ) (hd : 1 ≤ d) (Q : PowerSeries ℚ)
    (hQ : constantCoeff Q = 0) :
    coeff d (ramSysE2.subst (Q ^ d)) = -24 * (coeff 1 Q) ^ d := by
  rw [ramSys_coeff_subst_pow d hd Q hQ, ramSysE2_coeff_one]

/-- **Characterisation of the pulled-back triple.** Let `d ≥ 1`, let `Q` be a power series
without constant coefficient and `ω` a power series with constant coefficient `1` such that
`θQ = ωQ`. A triple of power series with constant coefficients `(1, 1, 1)` solving
`θY₂ = ω (d/12)(Y₂² - Y₄)`, `θY₄ = ω (d/3)(Y₂Y₄ - Y₆)`, `θY₆ = ω (d/2)(Y₂Y₆ - Y₄²)`,
and with coefficient `-24 Q₁^d` of `X^d` in `Y₂`, is `(E₂(Q^d), E₄(Q^d), E₆(Q^d))`. -/
theorem ramSys_eq_subst (d : ℕ) (hd : 1 ≤ d) (Q ω : PowerSeries ℚ) (hQ : constantCoeff Q = 0)
    (hω : constantCoeff ω = 1) (hθ : X * derivative Q = ω * Q) (Y2 Y4 Y6 : PowerSeries ℚ)
    (hY0 : constantCoeff Y2 = 1 ∧ constantCoeff Y4 = 1 ∧ constantCoeff Y6 = 1)
    (hY2 : X * derivative Y2 = ω * C ((d : ℚ) / 12) * (Y2 ^ 2 - Y4))
    (hY4 : X * derivative Y4 = ω * C ((d : ℚ) / 3) * (Y2 * Y4 - Y6))
    (hY6 : X * derivative Y6 = ω * C ((d : ℚ) / 2) * (Y2 * Y6 - Y4 ^ 2))
    (hd2 : coeff d Y2 = -24 * (coeff 1 Q) ^ d) :
    Y2 = ramSysE2.subst (Q ^ d) ∧ Y4 = ramSysE4.subst (Q ^ d) ∧
      Y6 = ramSysE6.subst (Q ^ d) :=
  ramSys_unique d hd ω hω Y2 Y4 Y6 _ _ _ hY0 (ramSys_subst_constantCoeff d hd Q hQ) hY2 hY4 hY6
    (ramSys_subst_E2 d hd Q ω hQ hθ) (ramSys_subst_E4 d hd Q ω hQ hθ)
    (ramSys_subst_E6 d hd Q ω hQ hθ) (by rw [hd2, ramSys_subst_E2_coeff d hd Q hQ])

end Ising3D
