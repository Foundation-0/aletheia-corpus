import Ising.PaperII.ClosedForms.Moments.Auto

/-!
# Stage ExAS (shared facts): sanity of the definition of holonomic

The reading "closed form = holonomic" (`exAR_Holonomic`, `ExARDefs.lean`) is not vacuous: the
standard closed forms are holonomic in the sense of the definition.

* `exAS_holonomic_of_mul_eq`: every rational series is holonomic: if `F · u = v` with
  polynomials `u ≠ 0`, `v`, then `F` satisfies `(v ∂u - ∂v · u) F + (v u) ∂F = 0` in each
  variable (or `u F = 0` if `v = 0`);
* `exAS_holonomic_binomial`: the array of binomial coefficients `binom(n, k)`, with generating
  function `1/(1 - s(1 + y))` (`exAS_binom_mul`), is holonomic;
* `exAS_holonomic_zero`, `exAS_holonomic_poly`: the zero series and every polynomial are
  holonomic.
-/

set_option autoImplicit false

namespace Ising3D

/-! ### Coefficient tools for the variable `1` -/

/-- The coefficient of `s^a y^{m+1}` in `y F` is the coefficient of `s^a y^m` in `F`
(variable `1` is `y`). -/
theorem exAS_coeff_Y_mul_succ (F : MvPowerSeries (Fin 2) ℂ) (a m : ℕ) :
    MvPowerSeries.coeff (lowT_mono a (m + 1)) (MvPowerSeries.X 1 * F) =
      MvPowerSeries.coeff (lowT_mono a m) F := by
  have h : lowT_mono a (m + 1) = Finsupp.single 1 1 + lowT_mono a m := by
    rw [lowT_mono, lowT_mono, Finsupp.single_add]
    abel
  rw [h, MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul, one_mul]

/-- The coefficient of `s^a y^0` in `y F` vanishes. -/
theorem exAS_coeff_Y_mul_zero (F : MvPowerSeries (Fin 2) ℂ) (a : ℕ) :
    MvPowerSeries.coeff (lowT_mono a 0) (MvPowerSeries.X 1 * F) = 0 :=
  MvPowerSeries.X_dvd_iff.1 (dvd_mul_right _ _) _ (lowTM_mono_one a 0)

/-- The coefficient of `s^a y^m` in the series `1`. -/
theorem exAS_coeff_one (a m : ℕ) :
    MvPowerSeries.coeff (lowT_mono a m) (1 : MvPowerSeries (Fin 2) ℂ) =
      if a = 0 ∧ m = 0 then 1 else 0 := by
  have h : (0 : Fin 2 →₀ ℕ) = lowT_mono 0 0 := by
    rw [lowT_mono, Finsupp.single_zero, Finsupp.single_zero, add_zero]
  rw [MvPowerSeries.coeff_one, h]
  simp only [lowTM_mono_inj]

/-- The coercion of polynomials to power series commutes with subtraction. -/
theorem exAS_coe_sub (a b : MvPolynomial (Fin 2) ℂ) :
    ((a - b : MvPolynomial (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ) = a - b :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom a b

/-! ### Rational series are holonomic -/

/-- **Rational series are D-finite in each variable.** If `F · u = v` with polynomials
`u ≠ 0` and `v`, then `F` is D-finite in the variable `i`: `(v ∂_i u - ∂_i v · u) F +
(v u) ∂_i F = 0` if `v ≠ 0`, and `u F = 0` if `v = 0`. -/
theorem exAS_dfiniteIn_of_mul_eq (i : Fin 2) (F : MvPowerSeries (Fin 2) ℂ)
    (u v : MvPolynomial (Fin 2) ℂ) (hu : u ≠ 0)
    (h : F * (u : MvPowerSeries (Fin 2) ℂ) = (v : MvPowerSeries (Fin 2) ℂ)) :
    exAR_DFiniteIn i F := by
  by_cases hv : v = 0
  · refine ⟨0, fun _ ↦ u, fun h0 ↦ hu (congrFun h0 0), ?_⟩
    rw [Fin.sum_univ_one, Fin.val_zero, Function.iterate_zero, id, mul_comm, h, hv,
      MvPolynomial.coe_zero]
  · refine ⟨1, ![v * MvPolynomial.pderiv i u - MvPolynomial.pderiv i v * u, v * u],
      fun h0 ↦ mul_ne_zero hv hu (congrFun h0 1), ?_⟩
    have hd := congrArg (MvPowerSeries.pderiv i) h
    rw [Derivation.leibniz, MvPowerSeries.pderiv_coe, MvPowerSeries.pderiv_coe, smul_eq_mul,
      smul_eq_mul] at hd
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
      Function.iterate_zero, id, Function.iterate_one, exAS_coe_sub, MvPolynomial.coe_mul]
    linear_combination (v : MvPowerSeries (Fin 2) ℂ) * hd -
      ((MvPolynomial.pderiv i v : MvPolynomial (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ) * h

/-- **Rational series are holonomic:** if `F · u = v` with polynomials `u ≠ 0` and `v`, then
`F` is holonomic. -/
theorem exAS_holonomic_of_mul_eq (F : MvPowerSeries (Fin 2) ℂ)
    (u v : MvPolynomial (Fin 2) ℂ) (hu : u ≠ 0)
    (h : F * (u : MvPowerSeries (Fin 2) ℂ) = (v : MvPowerSeries (Fin 2) ℂ)) :
    exAR_Holonomic F :=
  fun i ↦ exAS_dfiniteIn_of_mul_eq i F u v hu h

/-- The zero series is holonomic. -/
theorem exAS_holonomic_zero : exAR_Holonomic 0 :=
  exAS_holonomic_of_mul_eq 0 1 0 one_ne_zero (by rw [zero_mul, MvPolynomial.coe_zero])

/-- Every polynomial is holonomic. -/
theorem exAS_holonomic_poly (q : MvPolynomial (Fin 2) ℂ) :
    exAR_Holonomic (q : MvPowerSeries (Fin 2) ℂ) :=
  exAS_holonomic_of_mul_eq _ 1 q one_ne_zero (by rw [MvPolynomial.coe_one, mul_one])

/-! ### The binomial array -/

/-- The generating function `Σ_{n,k} binom(n, k) s^n y^k` of the binomial coefficients:
variable `0` is `s` (index `n`), variable `1` is `y` (index `k`). -/
noncomputable def exAS_binom : MvPowerSeries (Fin 2) ℂ :=
  fun e ↦ (Nat.choose (e 0) (e 1) : ℂ)

/-- The coefficients of the binomial series: `[s^n y^k] = binom(n, k)`. -/
theorem exAS_binom_coeff (n k : ℕ) :
    MvPowerSeries.coeff (lowT_mono n k) exAS_binom = (Nat.choose n k : ℂ) := by
  rw [MvPowerSeries.coeff_apply, exAS_binom, lowTM_mono_zero, lowTM_mono_one]

/-- **The binomial series is rational:** `(Σ binom(n, k) s^n y^k) (1 - s (1 + y)) = 1`
(Pascal's rule). -/
theorem exAS_binom_mul :
    exAS_binom * (1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1)) = 1 := by
  have e : exAS_binom * (1 - MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1)) =
      exAS_binom - MvPowerSeries.X 0 * exAS_binom -
        MvPowerSeries.X 0 * (MvPowerSeries.X 1 * exAS_binom) := by
    ring
  rw [e]
  ext d
  rw [← lowTM_mono_eq d]
  generalize d 0 = n
  generalize d 1 = k
  rw [map_sub, map_sub, exAS_coeff_one, exAS_binom_coeff]
  rcases n with _ | a
  · rw [exAS_coeff_X_mul_zero, exAS_coeff_X_mul_zero]
    rcases k with _ | j
    · simp
    · simp
  · rw [exAS_coeff_X_mul_succ, exAS_coeff_X_mul_succ, exAS_binom_coeff]
    rcases k with _ | j
    · rw [exAS_coeff_Y_mul_zero]
      simp
    · rw [exAS_coeff_Y_mul_succ, exAS_binom_coeff, Nat.choose_succ_succ]
      simp

/-- **The binomial array is holonomic.** The series `Σ_{n,k} binom(n, k) s^n y^k =
1/(1 - s(1 + y))` is holonomic in the sense of `exAR_Holonomic`: the definition used for
"closed form" contains the basic closed form in two indices. -/
theorem exAS_holonomic_binomial : exAR_Holonomic exAS_binom := by
  refine exAS_holonomic_of_mul_eq exAS_binom
    (1 - MvPolynomial.X 0 * (1 + MvPolynomial.X 1)) 1 ?_ ?_
  · intro h0
    have h := congrArg (MvPolynomial.eval (fun _ ↦ (0 : ℂ))) h0
    simp at h
  · rw [exAS_coe_sub, MvPolynomial.coe_mul, MvPolynomial.coe_add, MvPolynomial.coe_one,
      MvPolynomial.coe_X, MvPolynomial.coe_X, exAS_binom_mul]

end Ising3D
