import Ising.Shared.ModularForms.LevelSix.Definitions

/-!
# The level-six bridge: formal `θ`-calculus

Generic facts about the Euler operator `θ = X · d/dX` on `ℚ⟦X⟧` (`bridgeTheta`) used on the
route to Proposition 4.1:

* `bridge_theta_mul`, `bridge_theta_add`, `bridge_theta_sub`, `bridge_theta_neg`,
  `bridge_theta_pow`, `bridge_theta_X`, `bridge_theta_one`, `bridge_theta_ofNat`,
  `bridge_theta_C`, `bridge_theta_smul`, `bridge_theta_inv`: the rules of differentiation;
* `bridge_coeff_theta`, `bridge_coeff_mul_low`, `bridge_ne_zero_of_constantCoeff`:
  coefficients;
* `bridge_theta_subst`: the chain rule `φ · θ(F ∘ φ) = θφ · (θF) ∘ φ`;
* `bridge_theta_expand`: `θ (F(X^d)) = d (θF)(X^d)`;
* `bridge_subst_injective`: substitution of `φ = c h + O(h²)`, `c ≠ 0`, is injective;
* `bridge_eq_inv_of_mul_eq_one`, `bridge_map_inv`: inverses and ring homomorphisms;
* `bridgeLogD F L` (`θF = L F`) and its calculus `bridge_logD_mul`, `bridge_logD_pow`,
  `bridge_logD_inv`, `bridge_logD_expand`;
* `bridge_logDeriv_unique_of_coeff`, `bridge_logDeriv_unique`: uniqueness for `P θF = M F`;
* `bridge_logSol_spec`: `bridgeLogSol L` solves `θG = L G`, `G(0) = 1`;
* `bridge_U_ode`, `bridge_period_ode`: the differential equations of the Apéry-like series
  `u = latticePeriodU` and of the lattice period `𝒫 = latticePeriodP`, in terms of
  `bridgeTheta`.
-/

open PowerSeries

namespace Ising3D

/-! ### Rules of differentiation -/

/-- Numerals have derivative zero. -/
theorem bridge_deriv_ofNat (n : ℕ) [n.AtLeastTwo] :
    derivative (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [show (OfNat.ofNat n : ℚ⟦X⟧) = ((OfNat.ofNat n : ℕ) : ℚ⟦X⟧) from (Nat.cast_ofNat).symm]
  exact Derivation.map_natCast _ _

/-- The Euler operator `bridgeTheta` is the rational instance of `latticePeriodTheta`. -/
theorem bridge_theta_eq (F : ℚ⟦X⟧) : bridgeTheta F = latticePeriodTheta F := rfl

/-- The Leibniz rule: `θ (F G) = θF · G + F · θG`. -/
theorem bridge_theta_mul (F G : ℚ⟦X⟧) :
    bridgeTheta (F * G) = bridgeTheta F * G + F * bridgeTheta G := by
  simp only [bridgeTheta, Derivation.leibniz, smul_eq_mul]; ring

/-- `θ` is additive. -/
theorem bridge_theta_add (F G : ℚ⟦X⟧) :
    bridgeTheta (F + G) = bridgeTheta F + bridgeTheta G := by
  simp only [bridgeTheta, map_add]; ring

/-- `θ (F - G) = θF - θG`. -/
theorem bridge_theta_sub (F G : ℚ⟦X⟧) :
    bridgeTheta (F - G) = bridgeTheta F - bridgeTheta G := by
  simp only [bridgeTheta, map_sub]; ring

/-- `θ (-F) = -θF`. -/
theorem bridge_theta_neg (F : ℚ⟦X⟧) : bridgeTheta (-F) = -bridgeTheta F := by
  simp only [bridgeTheta, map_neg]; ring

/-- `θ (Fⁿ) = n Fⁿ⁻¹ θF`. -/
theorem bridge_theta_pow (F : ℚ⟦X⟧) (n : ℕ) :
    bridgeTheta (F ^ n) = (n : ℚ⟦X⟧) * F ^ (n - 1) * bridgeTheta F := by
  simp only [bridgeTheta, Derivation.leibniz_pow, smul_eq_mul]; ring

/-- `θ X = X`. -/
theorem bridge_theta_X : bridgeTheta X = X := by simp [bridgeTheta]

/-- `θ 1 = 0`. -/
theorem bridge_theta_one : bridgeTheta 1 = 0 := by simp [bridgeTheta]

/-- `θ 0 = 0`. -/
theorem bridge_theta_zero : bridgeTheta 0 = 0 := by simp [bridgeTheta]

/-- `θ` kills numerals. -/
theorem bridge_theta_ofNat (n : ℕ) [n.AtLeastTwo] :
    bridgeTheta (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  simp [bridgeTheta, bridge_deriv_ofNat]

/-- `θ` kills constants. -/
theorem bridge_theta_C (c : ℚ) : bridgeTheta (PowerSeries.C c) = 0 := by
  simp [bridgeTheta]

/-- `θ` kills natural numbers. -/
theorem bridge_theta_natCast (n : ℕ) : bridgeTheta (n : ℚ⟦X⟧) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := ℚ)) n, bridge_theta_C]

/-- `θ` commutes with multiplication by rational scalars. -/
theorem bridge_theta_smul (c : ℚ) (F : ℚ⟦X⟧) : bridgeTheta (c • F) = c • bridgeTheta F := by
  rw [smul_eq_C_mul, bridge_theta_mul, bridge_theta_C, zero_mul, zero_add, smul_eq_C_mul]

/-- `[Xⁿ] θF = n [Xⁿ] F`. -/
theorem bridge_coeff_theta (F : ℚ⟦X⟧) (n : ℕ) : coeff n (bridgeTheta F) = n * coeff n F :=
  cubicPhi_coeff_X_mul_derivative F n

/-- `θF` has no constant term. -/
theorem bridge_theta_constantCoeff (F : ℚ⟦X⟧) : constantCoeff (bridgeTheta F) = 0 := by
  simp [bridgeTheta]

/-- The coefficient of `X^m` in `G * F` when `F` vanishes below order `m`: it is
`G(0) · [X^m] F`. -/
theorem bridge_coeff_mul_low {F : ℚ⟦X⟧} {m : ℕ} (hF : ∀ i < m, coeff i F = 0) (G : ℚ⟦X⟧) :
    coeff m (G * F) = constantCoeff G * coeff m F :=
  ramSys_coeff_mul_of_lt G F m hF

/-- A power series with nonzero constant coefficient is not zero. -/
theorem bridge_ne_zero_of_constantCoeff {F : ℚ⟦X⟧} (h : constantCoeff F ≠ 0) : F ≠ 0 :=
  fun h0 ↦ h (by rw [h0, map_zero])

/-! ### Inverses -/

/-- A left inverse in `ℚ⟦X⟧` is the inverse: `G F = 1` implies `G = F⁻¹`. -/
theorem bridge_eq_inv_of_mul_eq_one {F G : ℚ⟦X⟧} (h : G * F = 1) : G = F⁻¹ := by
  have hF : constantCoeff F ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h
    rw [map_mul, h0, mul_zero, map_one] at this
    exact zero_ne_one this
  exact (PowerSeries.eq_inv_iff_mul_eq_one hF).2 h

/-- A ring homomorphism into `ℚ⟦X⟧` maps an inverse `F⁻¹` (`F(0) ≠ 0`) to the inverse of the
image. -/
theorem bridge_map_inv {F : ℚ⟦X⟧} (hF : constantCoeff F ≠ 0) (φ : ℚ⟦X⟧ →+* ℚ⟦X⟧) :
    φ F⁻¹ = (φ F)⁻¹ :=
  bridge_eq_inv_of_mul_eq_one (by rw [← map_mul, PowerSeries.inv_mul_cancel F hF, map_one])

/-- `θ (F⁻¹) = -F⁻² θF` for `F(0) ≠ 0`. -/
theorem bridge_theta_inv {F : ℚ⟦X⟧} (hF : constantCoeff F ≠ 0) :
    bridgeTheta F⁻¹ = -(F⁻¹ ^ 2 * bridgeTheta F) := by
  have h1 : F⁻¹ * F = 1 := PowerSeries.inv_mul_cancel F hF
  have h2 := congrArg bridgeTheta h1
  rw [bridge_theta_mul, bridge_theta_one] at h2
  linear_combination F⁻¹ * h2 - bridgeTheta F⁻¹ * h1

/-! ### Substitution -/

/-- **Chain rule** for `θ`: `φ · θ(F ∘ φ) = θφ · (θF) ∘ φ` for `φ(0) = 0`. -/
theorem bridge_theta_subst {φ : ℚ⟦X⟧} (hφ : constantCoeff φ = 0) (F : ℚ⟦X⟧) :
    φ * bridgeTheta (PowerSeries.subst φ F) =
      bridgeTheta φ * PowerSeries.subst φ (bridgeTheta F) := by
  have hs : HasSubst φ := HasSubst.of_constantCoeff_zero' hφ
  simp only [bridgeTheta, derivative_subst hs]
  rw [PowerSeries.subst_mul hs, PowerSeries.subst_X hs]
  ring

/-- Substitution of a series `φ = c h + O(h²)`, `c ≠ 0`, is injective (it has a compositional
inverse). -/
theorem bridge_subst_injective {φ : ℚ⟦X⟧} (hφ0 : constantCoeff φ = 0) (hφ1 : coeff 1 φ ≠ 0) :
    Function.Injective (PowerSeries.subst φ : ℚ⟦X⟧ → ℚ⟦X⟧) := by
  intro F G hFG
  have hu : IsUnit (coeff 1 φ) := isUnit_iff_ne_zero.2 hφ1
  have hs : HasSubst φ := HasSubst.of_constantCoeff_zero' hφ0
  have hrs : HasSubst (PowerSeries.substInvOfIsUnit φ hu) := HasSubst.substInvOfIsUnit φ hu
  have key : ∀ H : ℚ⟦X⟧,
      PowerSeries.subst (PowerSeries.substInvOfIsUnit φ hu) (PowerSeries.subst φ H) = H := by
    intro H
    rw [PowerSeries.subst_comp_subst_apply hs hrs, subst_substInvOfIsUnit_right φ hφ0 hu,
      PowerSeries.X_subst]
  rw [← key F, ← key G, hFG]

/-- `θ (F(X^d)) = d · (θF)(X^d)`. -/
theorem bridge_theta_expand (d : ℕ) [NeZero d] (F : ℚ⟦X⟧) :
    bridgeTheta (bridgeExpand d F) = (d : ℚ⟦X⟧) * bridgeExpand d (bridgeTheta F) := by
  have h := ramSys_theta_expand d (NeZero.ne d) F
  rw [map_natCast] at h
  exact h

/-- `F(X^d)` has the constant coefficient of `F`. -/
theorem bridge_expand_constantCoeff {R : Type*} [CommRing R] (d : ℕ) [NeZero d] (F : R⟦X⟧) :
    constantCoeff (bridgeExpand d F) = constantCoeff F :=
  constantCoeff_expand d (NeZero.ne d) F

/-! ### Logarithmic derivatives -/

/-- `L` is a logarithmic `θ`-derivative of `F`: `θF = L F`. -/
def bridgeLogD (F L : ℚ⟦X⟧) : Prop := bridgeTheta F = L * F

/-- The logarithmic derivative of `1` is `0`. -/
theorem bridge_logD_one : bridgeLogD 1 0 := by
  rw [bridgeLogD, bridge_theta_one, zero_mul]

/-- The logarithmic derivative of `X` is `1`. -/
theorem bridge_logD_X : bridgeLogD X 1 := by
  rw [bridgeLogD, bridge_theta_X, one_mul]

/-- Logarithmic derivatives add under multiplication. -/
theorem bridge_logD_mul {F G L M : ℚ⟦X⟧} (hF : bridgeLogD F L) (hG : bridgeLogD G M) :
    bridgeLogD (F * G) (L + M) := by
  rw [bridgeLogD] at hF hG ⊢
  rw [bridge_theta_mul, hF, hG]
  ring

/-- The logarithmic derivative of `Fⁿ` is `n` times that of `F`. -/
theorem bridge_logD_pow {F L : ℚ⟦X⟧} (hF : bridgeLogD F L) (n : ℕ) :
    bridgeLogD (F ^ n) ((n : ℚ⟦X⟧) * L) := by
  induction n with
  | zero => simpa using bridge_logD_one
  | succ n ih =>
    have h := bridge_logD_mul ih hF
    rw [← pow_succ] at h
    rw [bridgeLogD] at h ⊢
    rw [h]
    push_cast
    ring

/-- The logarithmic derivative of `F⁻¹` (`F(0) ≠ 0`) is minus that of `F`. -/
theorem bridge_logD_inv {F L : ℚ⟦X⟧} (hF : bridgeLogD F L) (h0 : constantCoeff F ≠ 0) :
    bridgeLogD F⁻¹ (-L) := by
  rw [bridgeLogD] at hF ⊢
  rw [bridge_theta_inv h0, hF]
  have h1 : F⁻¹ * F = 1 := PowerSeries.inv_mul_cancel F h0
  linear_combination (-L * F⁻¹) * h1

/-- The logarithmic derivative of `F(X^d)` is `d · L(X^d)`. -/
theorem bridge_logD_expand {F L : ℚ⟦X⟧} (hF : bridgeLogD F L) (d : ℕ) [NeZero d] :
    bridgeLogD (bridgeExpand d F) ((d : ℚ⟦X⟧) * bridgeExpand d L) := by
  rw [bridgeLogD] at hF ⊢
  rw [bridge_theta_expand, hF, map_mul]
  ring

/-- **Uniqueness for `P θF = M F`** at a resonant order: if `P(0) ≠ 0` and `M(0) = k P(0)`,
two solutions with the same coefficient of `X^k` are equal. -/
theorem bridge_logDeriv_unique_of_coeff {P M F G : ℚ⟦X⟧} (k : ℕ) (hP : constantCoeff P ≠ 0)
    (hM : constantCoeff M = k * constantCoeff P) (hF : P * bridgeTheta F = M * F)
    (hG : P * bridgeTheta G = M * G) (hk : coeff k F = coeff k G) : F = G := by
  have hD : P * bridgeTheta (F - G) = M * (F - G) := by
    rw [bridge_theta_sub]
    linear_combination hF - hG
  suffices key : ∀ m, coeff m (F - G) = 0 from
    sub_eq_zero.1 (PowerSeries.ext fun m ↦ by simpa using key m)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have lt : ∀ i < m, coeff i (bridgeTheta (F - G)) = 0 := fun i hi ↦ by
      rw [bridge_coeff_theta, ih i hi, mul_zero]
    have h := congrArg (coeff m) hD
    rw [bridge_coeff_mul_low lt, bridge_coeff_mul_low ih, bridge_coeff_theta, hM] at h
    by_cases hmk : m = k
    · rw [hmk, map_sub, hk, sub_self]
    · have hne : ((m : ℚ) - k) * constantCoeff P ≠ 0 :=
        mul_ne_zero (sub_ne_zero.2 (by exact_mod_cast hmk)) hP
      have h' : ((m : ℚ) - k) * constantCoeff P * coeff m (F - G) = 0 := by
        linear_combination h
      exact (mul_eq_zero.1 h').resolve_left hne

/-- **Uniqueness for `P θF = M F`** (`P(0) ≠ 0`, `M(0) = 0`): two solutions with the same
constant coefficient are equal. -/
theorem bridge_logDeriv_unique {P M F G : ℚ⟦X⟧} (hP : constantCoeff P ≠ 0)
    (hM : constantCoeff M = 0) (hF : P * bridgeTheta F = M * F) (hG : P * bridgeTheta G = M * G)
    (h0 : constantCoeff F = constantCoeff G) : F = G :=
  bridge_logDeriv_unique_of_coeff 0 hP (by rw [hM]; simp) hF hG
    (by simpa [coeff_zero_eq_constantCoeff_apply] using h0)

/-! ### The solution of `θG = L G` -/

/-- The recursion of the coefficients of `bridgeLogSol L`, as a sum over the antidiagonal:
`(n + 1) G_{n+1} = ∑_{i + j = n} L_{i+1} G_j`. -/
theorem bridge_logSolCoeff_succ (L : ℚ⟦X⟧) (n : ℕ) :
    ((n : ℚ) + 1) * bridgeLogSolCoeff L (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff (p.1 + 1) L * bridgeLogSolCoeff L p.2 := by
  rw [bridgeLogSolCoeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff (i + 1) L * bridgeLogSolCoeff L j) n, Finset.sum_range]
  field_simp

/-- The recursion defines a solution of `θG = L G` with `G(0) = 1` (for `L(0) = 0`). -/
theorem bridge_logSol_spec {L : ℚ⟦X⟧} (hL : constantCoeff L = 0) :
    constantCoeff (bridgeLogSol L) = 1 ∧
      bridgeTheta (bridgeLogSol L) = L * bridgeLogSol L := by
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, bridgeLogSol, coeff_mk, bridgeLogSolCoeff]
  · ext n
    rw [bridge_coeff_theta, coeff_mul]
    cases n with
    | zero => simp [hL]
    | succ n =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [bridgeLogSol, coeff_mk, coeff_zero_eq_constantCoeff_apply, hL, zero_mul,
        zero_add]
      rw [← bridge_logSolCoeff_succ]
      push_cast
      rfl

/-! ### The library's differential equations in terms of `bridgeTheta` -/

/-- **The `u`-equation**: `(1 - h)(1 - 9h) θ²u = 2h (5 - 9h) θu + 3h (1 - 3h) u` for the
Apéry-like series `u = latticePeriodU` (this is `latticePeriodU_ode`). -/
theorem bridge_U_ode :
    bridgeP * bridgeTheta (bridgeTheta latticePeriodU) =
      2 * X * (5 - 9 * X) * bridgeTheta latticePeriodU + 3 * X * (1 - 3 * X) * latticePeriodU :=
  latticePeriodU_ode

/-- **The lattice-period equation**
`[θ³ - 2x (2θ + 1)(10θ² + 10θ + 3) + 36x² (θ + 1)(2θ + 1)(2θ + 3)] 𝒫 = 0` for
`𝒫 = latticePeriodP`, ordered by powers of `θ` (this is `latticePeriodP_ode`). -/
theorem bridge_period_ode :
    (1 - 40 * X + 144 * X ^ 2) * bridgeTheta (bridgeTheta (bridgeTheta latticePeriodP)) +
      (-60 * X + 432 * X ^ 2) * bridgeTheta (bridgeTheta latticePeriodP) +
      (-32 * X + 396 * X ^ 2) * bridgeTheta latticePeriodP +
      (-6 * X + 108 * X ^ 2) * latticePeriodP = 0 := by
  have h := latticePeriodP_ode
  simp only [← bridge_theta_eq] at h
  linear_combination h

end Ising3D
