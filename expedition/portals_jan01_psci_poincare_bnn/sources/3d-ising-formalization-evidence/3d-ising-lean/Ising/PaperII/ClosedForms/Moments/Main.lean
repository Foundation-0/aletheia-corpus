import Ising.PaperII.ClosedForms.Moments.Ade

/-!
# Stage ExAS: shared facts for the closed-form question — entry points

The question (files `ExAR*`, `ExAS*`, `ExAT*`, `ExAU*`): does the array `a(n, k) = [y^k] B_n`
(`exAR_arr`; its residues modulo `2^{9n}` are the `b_{n,k}` of `cubic_ising_onsager.tex`) have
a closed form, read as: is its generating function holonomic (`exAR_Holonomic exAR_gf`)?
This file collects the entry points of the shared stage; everything is proved.

* `exAS_main_row` (S1): the support law and the row formula, a closed form in `n` for fixed
  `k`;
* `exAS_main_not_auto` (S2): the array is not 2-automatic modulo `2^p`;
* `exAS_main_holonomic` (S3): the definition of holonomic is not vacuous (binomial array,
  zero, polynomials, rational series);
* `exAS_main_gf` (S4): the two generating functions `A` and `Ã` coefficientwise;
* `exAS_main_rho` (S5): `G₁ = ζ - (1 + ζ) ρ` has polynomial coefficients in `ζ`, satisfies no
  algebraic differential equation in `y`, equals `(1 - ζ) Ã(ζ/(1+ζ)², y)`, and `Ã` is not
  D-finite in `y` and satisfies no algebraic differential equation in `y`;
* `exAS_main_reduction_A`, `exAS_main_reduction_B`: what remains for each route to prove the
  anchor `¬ exAR_Holonomic exAR_gf`.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-- **S1, the row formula.** (i) Support law: `[y^r] q_m = 0` unless `27 m² ≤ r³`.
(ii) For every `n ≥ 1` and `k`:
`a(n, k) = Σ_{j=0}^{k} binom(n+j-1, j) ( [j = k] ½ binom(2n, n)
  + Σ_{1 ≤ m, 27 m² ≤ (k-j)³} binom(2n, n+m) [y^{k-j}] q_m )`,
a finite sum of products of binomial coefficients in `n` whose number of terms depends on `k`
only (the constants `[y^r] q_m` are the high-field coefficients of the model). -/
theorem exAS_main_row :
    (∀ m r : ℕ, r ^ 3 < 27 * m ^ 2 → (exAE_q m).coeff r = 0) ∧
      ∀ n k : ℕ, 1 ≤ n → exAR_arr n k =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℤ) *
          ((if k - j = 0 then ((n.centralBinom / 2 : ℕ) : ℤ) else 0) +
            ∑ m ∈ Finset.Icc 1 (Nat.sqrt ((k - j) ^ 3 / 27)),
              (Nat.choose (2 * n) (n + m) : ℤ) * (exAE_q m).coeff (k - j)) :=
  ⟨exAS_q_support, exAS_row_formula⟩

/-- **S2, not automatic.** For every `p ≥ 1` the array `(n, k) ↦ a(n, k) mod 2^p` is not
jointly 2-automatic. -/
theorem exAS_main_not_auto (p : ℕ) (hp : 1 ≤ p) :
    ¬ cubAL_IsAuto (fun nk : Fin 2 → ℕ ↦ ((exAR_arr (nk 0) (nk 1) : ℤ) : ZMod (2 ^ p))) :=
  exAS_not_auto p hp

/-- **S3, sanity of the definition of holonomic.** The binomial array (generating function
`1/(1 - s(1 + y))`), the zero series, every polynomial and every rational series (`F · u = v`
with polynomials `u ≠ 0`, `v`) are holonomic. -/
theorem exAS_main_holonomic :
    exAR_Holonomic exAS_binom ∧ exAR_Holonomic 0 ∧
      (∀ q : MvPolynomial (Fin 2) ℂ, exAR_Holonomic (q : MvPowerSeries (Fin 2) ℂ)) ∧
      ∀ (F : MvPowerSeries (Fin 2) ℂ) (u v : MvPolynomial (Fin 2) ℂ), u ≠ 0 →
        F * (u : MvPowerSeries (Fin 2) ℂ) = (v : MvPowerSeries (Fin 2) ℂ) → exAR_Holonomic F :=
  ⟨exAS_holonomic_binomial, exAS_holonomic_zero, exAS_holonomic_poly,
    exAS_holonomic_of_mul_eq⟩

/-- **S4, the two generating functions.** For all `n, k`:
`[σ^n y^k] Ã = Σ_{j ≤ k} (-1)^j binom(n, j) [s^n y^{k-j}] A`; for `n ≥ 1`:
`[s^n y^k] A = Σ_{j ≤ k} binom(n+j-1, j) [σ^n y^{k-j}] Ã`. -/
theorem exAS_main_gf :
    (∀ n k : ℕ, MvPowerSeries.coeff (lowT_mono n k) exAR_Cgf =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ j * (n.choose j : ℂ) *
        MvPowerSeries.coeff (lowT_mono n (k - j)) exAR_gf) ∧
      ∀ n k : ℕ, 1 ≤ n → MvPowerSeries.coeff (lowT_mono n k) exAR_gf =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose (n + j - 1) j : ℂ) *
          MvPowerSeries.coeff (lowT_mono n (k - j)) exAR_Cgf :=
  ⟨exAS_Cgf_coeff_gf, exAS_gf_coeff_Cgf⟩

/-- **S5, the density.** `G₁(ζ, y) = ζ - (1 + ζ) ρ(y, ζ)` (variable `0` is `ζ`, variable `1`
is `y`): (i) its coefficients are polynomials in `ζ`; (ii), (iii) it satisfies no algebraic
differential equation in `y` over `ℂ(ζ, y)`, for either derivative convention;
(iv) density-back, `(1 - ζ) Ã(ζ/(1+ζ)², y) = G₁`; (v), (vi) hence `Ã` is not D-finite in `y`,
and satisfies no algebraic differential equation in `y` at all. -/
theorem exAS_main_rho :
    (∀ m : ℕ, ∃ D : ℕ, ∀ a : ℕ, D < a → MvPowerSeries.coeff (lowT_mono a m) exAS_G1 = 0) ∧
      ¬ lowT_SatisfiesADEu exAS_G1 ∧ ¬ lowT_SatisfiesADEuOrd exAS_G1 ∧
      (1 - MvPowerSeries.X 0) * MvPowerSeries.subst exAS_sub exAR_Cgf = exAS_G1 ∧
      ¬ exAR_DFiniteIn 1 exAR_Cgf ∧ ¬ lowT_SatisfiesADEuOrd exAR_Cgf :=
  ⟨exAS_G1_poly, exAS_G1_not_ADEu, exAS_G1_not_ADEuOrd, exAS_density_back,
    exAS_Cgf_not_DFiniteIn, exAS_Cgf_not_ADE⟩

/-- **What remains for Route A.** If holonomy of `A` implies that `Ã(σ, y) = A((1 - y) σ, y)`
is D-finite in `y`, then `A` is not holonomic. -/
theorem exAS_main_reduction_A
    (h : exAR_Holonomic exAR_gf → exAR_DFiniteIn 1 exAR_Cgf) : ¬ exAR_Holonomic exAR_gf :=
  fun hA ↦ exAS_Cgf_not_DFiniteIn (h hA)

/-- **What remains for Route B.** If `A` satisfies no algebraic differential equation in `y`,
then `A` is not holonomic (a linear equation in `∂/∂y` is an algebraic one). -/
theorem exAS_main_reduction_B (h : ¬ lowT_SatisfiesADEuOrd exAR_gf) :
    ¬ exAR_Holonomic exAR_gf :=
  fun hA ↦ h (exAS_ADEuOrd_of_DFiniteIn (hA 1))

end Ising3D
