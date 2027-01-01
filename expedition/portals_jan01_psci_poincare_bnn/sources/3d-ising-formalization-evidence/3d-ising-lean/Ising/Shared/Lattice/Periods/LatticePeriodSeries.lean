import Ising.Shared.Lattice.Periods.LatticePeriodRec

/-!
# The generating series of the lattice period and their differential equations

With `θ = X · d/dX` the Euler operator (`latticePeriodTheta`), the generating series
`u = ∑ a_n Xⁿ` of the Apéry-like sequence (`latticePeriodU`) and `𝒫 = ∑ c_n Xⁿ` of the lattice
period coefficients (`latticePeriodP`), as formal power series over `ℚ`:

* `latticePeriodU_ode`: `(1 - X)(1 - 9X) θ²u = 2X(5 - 9X) θu + 3X(1 - 3X) u`;
* `latticePeriodP_ode`: `[θ³ - 2X(2θ+1)(10θ²+10θ+3) + 36X²(θ+1)(2θ+1)(2θ+3)] 𝒫 = 0`, with the
  operator polynomials expanded,
  `(2θ+1)(10θ²+10θ+3) = 20θ³ + 30θ² + 16θ + 3` and
  `(θ+1)(2θ+1)(2θ+3) = 4θ³ + 12θ² + 11θ + 3`;
* `latticePeriodU_ode_iff`, `latticePeriodP_ode_iff`: a power series solves one of these
  equations if and only if its coefficients satisfy the corresponding three-term recurrence;
* `latticePeriodU_unique`, `latticePeriodP_unique`: a power series over `ℚ` with constant
  coefficient `1` solving the equation is `u`, respectively `𝒫` (the recurrences have the
  leading factors `N²` and `N³`, which do not vanish for `N ≥ 1`);
* `latticePeriodU_ode_deriv_iff`, `latticePeriodP_ode_deriv_iff`: the same equations in
  ordinary derivatives, via `latticePeriodTheta_theta` (`θ² = X D + X² D²`) and
  `latticePeriodTheta_theta_theta` (`θ³ = X D + 3X² D² + X³ D³`).
-/

open PowerSeries

namespace Ising3D

/-- The Euler operator `θ = X · d/dX` on formal power series. -/
noncomputable def latticePeriodTheta {R : Type*} [CommSemiring R] (f : PowerSeries R) :
    PowerSeries R :=
  X * PowerSeries.derivative f

/-- The Euler operator is `θ f = X · f'`. -/
theorem latticePeriodTheta_def {R : Type*} [CommSemiring R] (f : PowerSeries R) :
    latticePeriodTheta f = X * PowerSeries.derivative f := rfl

/-- The Euler operator multiplies the coefficient of `Xⁿ` by `n`. -/
theorem latticePeriodTheta_coeff {R : Type*} [CommSemiring R] (f : PowerSeries R) (n : ℕ) :
    coeff n (latticePeriodTheta f) = (n : R) * coeff n f := by
  rw [latticePeriodTheta]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- The Euler operator is additive. -/
theorem latticePeriodTheta_add {R : Type*} [CommSemiring R] (f g : PowerSeries R) :
    latticePeriodTheta (f + g) = latticePeriodTheta f + latticePeriodTheta g := by
  rw [latticePeriodTheta, map_add, mul_add]
  rfl

/-- The Euler operator commutes with multiplication by constants. -/
theorem latticePeriodTheta_C_mul {R : Type*} [CommSemiring R] (a : R) (f : PowerSeries R) :
    latticePeriodTheta (C a * f) = C a * latticePeriodTheta f := by
  ext n
  rw [latticePeriodTheta_coeff, coeff_C_mul, coeff_C_mul, latticePeriodTheta_coeff]
  ring

/-- The Leibniz rule for the Euler operator: `θ (f g) = θ f · g + f · θ g`. -/
theorem latticePeriodTheta_mul {R : Type*} [CommSemiring R] (f g : PowerSeries R) :
    latticePeriodTheta (f * g) = latticePeriodTheta f * g + f * latticePeriodTheta g := by
  rw [latticePeriodTheta, latticePeriodTheta, latticePeriodTheta, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The square of the Euler operator in ordinary derivatives: `θ²f = X f' + X² f''`. -/
theorem latticePeriodTheta_theta {R : Type*} [CommSemiring R] (f : PowerSeries R) :
    latticePeriodTheta (latticePeriodTheta f) =
      X * PowerSeries.derivative f +
        X ^ 2 * PowerSeries.derivative (PowerSeries.derivative f) := by
  rw [latticePeriodTheta, latticePeriodTheta, Derivation.leibniz, derivative_X, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The cube of the Euler operator in ordinary derivatives:
`θ³f = X f' + 3X² f'' + X³ f'''`. -/
theorem latticePeriodTheta_theta_theta {R : Type*} [CommSemiring R] (f : PowerSeries R) :
    latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) =
      X * PowerSeries.derivative f +
        3 * X ^ 2 * PowerSeries.derivative (PowerSeries.derivative f) +
        X ^ 3 * PowerSeries.derivative (PowerSeries.derivative (PowerSeries.derivative f)) := by
  have h1 : PowerSeries.derivative (X * PowerSeries.derivative f) =
      PowerSeries.derivative f + X * PowerSeries.derivative (PowerSeries.derivative f) := by
    rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul]
    ring
  have h2 : PowerSeries.derivative (PowerSeries.derivative (X * PowerSeries.derivative f)) =
      2 * PowerSeries.derivative (PowerSeries.derivative f) +
        X * PowerSeries.derivative (PowerSeries.derivative (PowerSeries.derivative f)) := by
    rw [h1, map_add, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul]
    ring
  rw [latticePeriodTheta_theta, latticePeriodTheta, h2, h1]
  ring

/-- **Three-term equations, coefficientwise**: `A - X B + X² C = 0` if and only if
`[X⁰] A = 0`, `[X¹] A = [X⁰] B` and `[X^(n+2)] A = [X^(n+1)] B - [Xⁿ] C` for all `n`. -/
theorem latticePeriod_three_term_iff {R : Type*} [CommRing R] (A B D : PowerSeries R) :
    A - X * B + X * (X * D) = 0 ↔
      coeff 0 A = 0 ∧ coeff 1 A = coeff 0 B ∧
        ∀ n, coeff (n + 2) A = coeff (n + 1) B - coeff n D := by
  constructor
  · intro h
    refine ⟨?_, ?_, fun n ↦ ?_⟩
    · have h0 := congrArg (coeff 0) h
      simpa using h0
    · have h1 := congrArg (coeff (0 + 1)) h
      rw [map_add, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul, map_zero,
        add_zero, sub_eq_zero] at h1
      exact h1
    · have h2 := congrArg (coeff (n + 1 + 1)) h
      rw [map_add, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, map_zero]
        at h2
      linear_combination h2
  · rintro ⟨h0, h1, h2⟩
    ext n
    rcases n with _ | _ | n
    · rw [map_add, map_sub, coeff_zero_X_mul, coeff_zero_X_mul, sub_zero, add_zero, map_zero]
      exact h0
    · rw [map_add, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul, map_zero,
        add_zero, sub_eq_zero]
      exact h1
    · rw [map_add, map_sub, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, map_zero,
        h2 n]
      ring

/-- **Three-term recurrences have unique solutions**: two sequences in a domain satisfying
`p_n f_{n+2} = q_n f_{n+1} - r_n f_n` with `p_n ≠ 0`, and agreeing at `0` and `1`, are equal. -/
theorem latticePeriod_rec_unique {K : Type*} [CommRing K] [IsDomain K] (p q r : ℕ → K)
    (hp : ∀ n, p n ≠ 0) (f g : ℕ → K) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf : ∀ n, p n * f (n + 2) = q n * f (n + 1) - r n * f n)
    (hg : ∀ n, p n * g (n + 2) = q n * g (n + 1) - r n * g n) (n : ℕ) : f n = g n := by
  have h : ∀ n, f n = g n ∧ f (n + 1) = g (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1⟩
    | succ n ih =>
      refine ⟨ih.2, mul_left_cancel₀ (hp n) ?_⟩
      rw [hf, hg, ih.1, ih.2]
  exact (h n).1

/-- The generating series `u = ∑ a_n Xⁿ` of the Apéry-like sequence
`a_n = ∑_k C(n,k)² C(2k,k)`, a formal power series over `ℚ`. -/
noncomputable def latticePeriodU : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (latticePeriodA n : ℚ)

/-- The lattice period `𝒫 = ∑ c_n Xⁿ` of the simple cubic lattice, `c_n = C(2n,n) a_n` being
the number of closed walks of length `2n` on `ℤ³`; a formal power series over `ℚ`. -/
noncomputable def latticePeriodP : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ (latticePeriodC n : ℚ)

/-- The coefficients of `u` are the numbers `a_n`. -/
theorem latticePeriodU_coeff (n : ℕ) : coeff n latticePeriodU = (latticePeriodA n : ℚ) :=
  coeff_mk n _

/-- The coefficients of `𝒫` are the numbers `c_n`. -/
theorem latticePeriodP_coeff (n : ℕ) : coeff n latticePeriodP = (latticePeriodC n : ℚ) :=
  coeff_mk n _

/-- `u` has constant coefficient `a_0 = 1`. -/
theorem latticePeriodU_constantCoeff : constantCoeff latticePeriodU = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, latticePeriodU_coeff, latticePeriodA_zero,
    Nat.cast_one]

/-- `𝒫` has constant coefficient `c_0 = 1`. -/
theorem latticePeriodP_constantCoeff : constantCoeff latticePeriodP = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, latticePeriodP_coeff, latticePeriodC_zero,
    Nat.cast_one]

/-- **The second-order equation, coefficientwise**: a power series `f = ∑ f_n Xⁿ` over `ℚ`
satisfies `(1 - X)(1 - 9X) θ²f = 2X(5 - 9X) θf + 3X(1 - 3X) f` if and only if `f_1 = 3 f_0` and
`(n+2)² f_{n+2} = (10(n+1)² + 10(n+1) + 3) f_{n+1} - 9(n+1)² f_n` for all `n`. -/
theorem latticePeriodU_ode_iff (f : PowerSeries ℚ) :
    (1 - X) * (1 - 9 * X) * latticePeriodTheta (latticePeriodTheta f) =
        2 * X * (5 - 9 * X) * latticePeriodTheta f + 3 * X * (1 - 3 * X) * f ↔
      coeff 1 f = 3 * coeff 0 f ∧ ∀ n : ℕ, ((n : ℚ) + 2) ^ 2 * coeff (n + 2) f =
        (10 * ((n : ℚ) + 1) ^ 2 + 10 * ((n : ℚ) + 1) + 3) * coeff (n + 1) f -
          9 * ((n : ℚ) + 1) ^ 2 * coeff n f := by
  have key : (1 - X) * (1 - 9 * X) * latticePeriodTheta (latticePeriodTheta f) =
        2 * X * (5 - 9 * X) * latticePeriodTheta f + 3 * X * (1 - 3 * X) * f ↔
      latticePeriodTheta (latticePeriodTheta f) -
        X * (C 10 * latticePeriodTheta (latticePeriodTheta f) + C 10 * latticePeriodTheta f +
          C 3 * f) +
        X * (X * (C 9 * latticePeriodTheta (latticePeriodTheta f) +
          C 18 * latticePeriodTheta f + C 9 * f)) = 0 := by
    simp only [map_ofNat]
    constructor <;> intro h <;> linear_combination h
  rw [key, latticePeriod_three_term_iff]
  simp only [map_add, coeff_C_mul, latticePeriodTheta_coeff, Nat.cast_zero, zero_mul,
    true_and, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, fun n ↦ by linear_combination h2 n⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, fun n ↦ by linear_combination h2 n⟩

/-- **The second-order differential equation of the Apéry-like sequence**: the generating
series `u = ∑ a_n Xⁿ` satisfies `(1 - X)(1 - 9X) θ²u = 2X(5 - 9X) θu + 3X(1 - 3X) u`, with
`θ = X · d/dX`. -/
theorem latticePeriodU_ode :
    (1 - X) * (1 - 9 * X) * latticePeriodTheta (latticePeriodTheta latticePeriodU) =
      2 * X * (5 - 9 * X) * latticePeriodTheta latticePeriodU +
        3 * X * (1 - 3 * X) * latticePeriodU := by
  rw [latticePeriodU_ode_iff]
  simp only [latticePeriodU_coeff]
  refine ⟨by rw [latticePeriodA_rec_zero]; push_cast; ring, fun n ↦ ?_⟩
  exact_mod_cast latticePeriodA_rec_succ n

/-- **Uniqueness for the second-order equation**: a power series over `ℚ` with constant
coefficient `1` satisfying `(1 - X)(1 - 9X) θ²f = 2X(5 - 9X) θf + 3X(1 - 3X) f` is the
generating series `u = ∑ a_n Xⁿ`. -/
theorem latticePeriodU_unique (f : PowerSeries ℚ) (h0 : constantCoeff f = 1)
    (hf : (1 - X) * (1 - 9 * X) * latticePeriodTheta (latticePeriodTheta f) =
      2 * X * (5 - 9 * X) * latticePeriodTheta f + 3 * X * (1 - 3 * X) * f) :
    f = latticePeriodU := by
  obtain ⟨f1, f2⟩ := (latticePeriodU_ode_iff f).1 hf
  obtain ⟨u1, u2⟩ := (latticePeriodU_ode_iff latticePeriodU).1 latticePeriodU_ode
  have h00 : coeff 0 f = coeff 0 latticePeriodU := by
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0,
      latticePeriodU_constantCoeff]
  ext n
  exact latticePeriod_rec_unique (fun n ↦ ((n : ℚ) + 2) ^ 2)
    (fun n ↦ 10 * ((n : ℚ) + 1) ^ 2 + 10 * ((n : ℚ) + 1) + 3) (fun n ↦ 9 * ((n : ℚ) + 1) ^ 2)
    (fun n ↦ by positivity) (fun n ↦ coeff n f) (fun n ↦ coeff n latticePeriodU) h00
    (by rw [f1, u1, h00]) f2 u2 n

/-- **The second-order equation in ordinary derivatives**: the equation
`(1 - X)(1 - 9X) θ²f = 2X(5 - 9X) θf + 3X(1 - 3X) f` is equivalent to
`X(1 - X)(1 - 9X) f'' + (1 - 20X + 27X²) f' - 3(1 - 3X) f = 0`. -/
theorem latticePeriodU_ode_deriv_iff (f : PowerSeries ℚ) :
    (1 - X) * (1 - 9 * X) * latticePeriodTheta (latticePeriodTheta f) =
        2 * X * (5 - 9 * X) * latticePeriodTheta f + 3 * X * (1 - 3 * X) * f ↔
      X * (1 - X) * (1 - 9 * X) * PowerSeries.derivative (PowerSeries.derivative f) +
        (1 - 20 * X + 27 * X ^ 2) * PowerSeries.derivative f - 3 * (1 - 3 * X) * f = 0 := by
  rw [latticePeriodTheta_theta, latticePeriodTheta]
  constructor
  · intro h
    have h' : X * (X * (1 - X) * (1 - 9 * X) *
        PowerSeries.derivative (PowerSeries.derivative f) +
        (1 - 20 * X + 27 * X ^ 2) * PowerSeries.derivative f - 3 * (1 - 3 * X) * f) = 0 := by
      linear_combination h
    exact (mul_eq_zero.1 h').resolve_left X_ne_zero
  · intro h
    linear_combination X * h

/-- **The third-order equation, coefficientwise**: a power series `f = ∑ f_n Xⁿ` over `ℚ`
satisfies `[θ³ - 2X(20θ³ + 30θ² + 16θ + 3) + 36X²(4θ³ + 12θ² + 11θ + 3)] f = 0` if and only if
`f_1 = 6 f_0` and, for all `n`, with `N = n + 2`,
`N³ f_N = 2(2N-1)(10N² - 10N + 3) f_{N-1} - 36(N-1)(2N-1)(2N-3) f_{N-2}`. -/
theorem latticePeriodP_ode_iff (f : PowerSeries ℚ) :
    latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) -
        2 * X * (20 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) +
          30 * latticePeriodTheta (latticePeriodTheta f) + 16 * latticePeriodTheta f + 3 * f) +
        36 * X ^ 2 * (4 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) +
          12 * latticePeriodTheta (latticePeriodTheta f) + 11 * latticePeriodTheta f + 3 * f) =
        0 ↔
      coeff 1 f = 6 * coeff 0 f ∧ ∀ n : ℕ, ((n : ℚ) + 2) ^ 3 * coeff (n + 2) f =
        2 * (2 * (n : ℚ) + 3) * (10 * ((n : ℚ) + 2) ^ 2 - 10 * ((n : ℚ) + 2) + 3) *
            coeff (n + 1) f -
          36 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 3) * (2 * (n : ℚ) + 1) * coeff n f := by
  have key : latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) -
        2 * X * (20 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) +
          30 * latticePeriodTheta (latticePeriodTheta f) + 16 * latticePeriodTheta f + 3 * f) +
        36 * X ^ 2 * (4 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) +
          12 * latticePeriodTheta (latticePeriodTheta f) + 11 * latticePeriodTheta f + 3 * f) =
        0 ↔
      latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) -
        X * (C 40 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) +
          C 60 * latticePeriodTheta (latticePeriodTheta f) + C 32 * latticePeriodTheta f +
          C 6 * f) +
        X * (X * (C 144 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) +
          C 432 * latticePeriodTheta (latticePeriodTheta f) + C 396 * latticePeriodTheta f +
          C 108 * f)) = 0 := by
    simp only [map_ofNat]
    constructor <;> intro h <;> linear_combination h
  rw [key, latticePeriod_three_term_iff]
  simp only [map_add, coeff_C_mul, latticePeriodTheta_coeff, Nat.cast_zero, zero_mul,
    true_and, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, one_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, fun n ↦ by linear_combination h2 n⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, fun n ↦ by linear_combination h2 n⟩

/-- **The third-order differential equation of the lattice period**: `𝒫 = ∑ c_n Xⁿ` satisfies
`[θ³ - 2X(2θ+1)(10θ²+10θ+3) + 36X²(θ+1)(2θ+1)(2θ+3)] 𝒫 = 0` with `θ = X · d/dX`; the operator
polynomials are expanded as `(2θ+1)(10θ²+10θ+3) = 20θ³ + 30θ² + 16θ + 3` and
`(θ+1)(2θ+1)(2θ+3) = 4θ³ + 12θ² + 11θ + 3`. -/
theorem latticePeriodP_ode :
    latticePeriodTheta (latticePeriodTheta (latticePeriodTheta latticePeriodP)) -
        2 * X * (20 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta latticePeriodP)) +
          30 * latticePeriodTheta (latticePeriodTheta latticePeriodP) +
          16 * latticePeriodTheta latticePeriodP + 3 * latticePeriodP) +
        36 * X ^ 2 *
          (4 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta latticePeriodP)) +
          12 * latticePeriodTheta (latticePeriodTheta latticePeriodP) +
          11 * latticePeriodTheta latticePeriodP + 3 * latticePeriodP) = 0 := by
  rw [latticePeriodP_ode_iff]
  simp only [latticePeriodP_coeff]
  refine ⟨by rw [latticePeriodC_rec_one]; push_cast; ring, fun n ↦ ?_⟩
  have h := latticePeriodC_rec_succ n
  have h' : ((n : ℚ) + 2) ^ 3 * (latticePeriodC (n + 2) : ℚ) -
      2 * (2 * (n : ℚ) + 3) * (10 * ((n : ℚ) + 2) ^ 2 - 10 * ((n : ℚ) + 2) + 3) *
        (latticePeriodC (n + 1) : ℚ) +
      36 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 3) * (2 * (n : ℚ) + 1) * (latticePeriodC n : ℚ) = 0 := by
    exact_mod_cast h
  linear_combination h'

/-- **Uniqueness for the third-order equation**: a power series over `ℚ` with constant
coefficient `1` satisfying
`[θ³ - 2X(20θ³ + 30θ² + 16θ + 3) + 36X²(4θ³ + 12θ² + 11θ + 3)] f = 0` is the lattice period
`𝒫 = ∑ c_n Xⁿ`. -/
theorem latticePeriodP_unique (f : PowerSeries ℚ) (h0 : constantCoeff f = 1)
    (hf : latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) -
        2 * X * (20 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) +
          30 * latticePeriodTheta (latticePeriodTheta f) + 16 * latticePeriodTheta f + 3 * f) +
        36 * X ^ 2 * (4 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) +
          12 * latticePeriodTheta (latticePeriodTheta f) + 11 * latticePeriodTheta f + 3 * f) =
        0) :
    f = latticePeriodP := by
  obtain ⟨f1, f2⟩ := (latticePeriodP_ode_iff f).1 hf
  obtain ⟨u1, u2⟩ := (latticePeriodP_ode_iff latticePeriodP).1 latticePeriodP_ode
  have h00 : coeff 0 f = coeff 0 latticePeriodP := by
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0,
      latticePeriodP_constantCoeff]
  ext n
  exact latticePeriod_rec_unique (fun n ↦ ((n : ℚ) + 2) ^ 3)
    (fun n ↦ 2 * (2 * (n : ℚ) + 3) * (10 * ((n : ℚ) + 2) ^ 2 - 10 * ((n : ℚ) + 2) + 3))
    (fun n ↦ 36 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 3) * (2 * (n : ℚ) + 1))
    (fun n ↦ by positivity) (fun n ↦ coeff n f) (fun n ↦ coeff n latticePeriodP) h00
    (by rw [f1, u1, h00]) f2 u2 n

/-- **The third-order equation in ordinary derivatives**: the equation
`[θ³ - 2X(20θ³ + 30θ² + 16θ + 3) + 36X²(4θ³ + 12θ² + 11θ + 3)] f = 0` is equivalent to
`X²(1 - 40X + 144X²) f''' + X(3 - 180X + 864X²) f'' + (1 - 132X + 972X²) f' - 6(1 - 18X) f = 0`.
-/
theorem latticePeriodP_ode_deriv_iff (f : PowerSeries ℚ) :
    latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) -
        2 * X * (20 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) +
          30 * latticePeriodTheta (latticePeriodTheta f) + 16 * latticePeriodTheta f + 3 * f) +
        36 * X ^ 2 * (4 * latticePeriodTheta (latticePeriodTheta (latticePeriodTheta f)) +
          12 * latticePeriodTheta (latticePeriodTheta f) + 11 * latticePeriodTheta f + 3 * f) =
        0 ↔
      X ^ 2 * (1 - 40 * X + 144 * X ^ 2) *
          PowerSeries.derivative (PowerSeries.derivative (PowerSeries.derivative f)) +
        X * (3 - 180 * X + 864 * X ^ 2) * PowerSeries.derivative (PowerSeries.derivative f) +
        (1 - 132 * X + 972 * X ^ 2) * PowerSeries.derivative f - 6 * (1 - 18 * X) * f = 0 := by
  rw [latticePeriodTheta_theta_theta, latticePeriodTheta_theta, latticePeriodTheta]
  constructor
  · intro h
    have h' : X * (X ^ 2 * (1 - 40 * X + 144 * X ^ 2) *
          PowerSeries.derivative (PowerSeries.derivative (PowerSeries.derivative f)) +
        X * (3 - 180 * X + 864 * X ^ 2) * PowerSeries.derivative (PowerSeries.derivative f) +
        (1 - 132 * X + 972 * X ^ 2) * PowerSeries.derivative f - 6 * (1 - 18 * X) * f) = 0 := by
      linear_combination h
    exact (mul_eq_zero.1 h').resolve_left X_ne_zero
  · intro h
    linear_combination X * h

end Ising3D
