import Ising.Shared.ModularForms.LevelSix.Eisenstein
import Ising.Shared.ModularForms.LevelSix.Euler
import Ising.Shared.ModularForms.LevelSix.Period
import Ising.Shared.ModularForms.LevelSix.Phi

/-!
# The level-six bridge: the two sides of Proposition 4.1 along the mirror map

Both sides of Proposition 4.1 in the variable `q`,
`L = (1 + g) Φ₁(g/(1 + g)²)` and `R = w̃ D(q²)⁸ D(q⁶)²⁴ / (D(q)⁴ D(q³)¹²)`,
pulled back along the mirror map `q(h)`, satisfy the same first-order equation
`P θ_h Y = (½ (1 - 18h + 9h²) - ½ A u²) Y`.

* `bridge_G_theta`: `2 θ_q g = (E₂(q) - 2E₂(q²) - 3E₂(q³) + 6E₂(q⁶)) g`;
* `bridge_Gh_theta`: `P θ_h g_h = (1 - 18h + 9h²) g_h` for `g_h = h (1 - 9h)/(1 - h)`;
* `bridge_g_pull`: `g(q(h)) = h (1 - 9h)/(1 - h)`;
* `bridge_x_pull`: `x(q(h)) = h (1 - h)(1 - 9h)/(1 - 9h²)²`;
* `bridge_LR_constantCoeff`: both sides have constant coefficient `1`;
* `bridge_pullR_theta`, `bridge_pullL_theta`: the common first-order equation.
-/

open PowerSeries

namespace Ising3D

/-! ### Elementary facts -/

/-- The Apéry-like series `u` is not zero. -/
theorem bridge_U_ne_zero : latticePeriodU ≠ 0 :=
  bridge_ne_zero_of_constantCoeff (by rw [latticePeriodU_constantCoeff]; exact one_ne_zero)

/-- The eta quotient `g` has no constant term. -/
theorem bridge_G_constantCoeff : constantCoeff bridgeG = 0 := by
  simp [bridgeG]

/-- `x(q) = g/(1 + g)²` has no constant term. -/
theorem bridge_Xq_constantCoeff : constantCoeff bridgeXq = 0 := by
  simp [bridgeXq, bridge_G_constantCoeff]

/-- `(1 - h)⁻¹ (1 - h) = 1`. -/
theorem bridge_Gh_inv : (1 - X : ℚ⟦X⟧)⁻¹ * (1 - X) = 1 :=
  PowerSeries.inv_mul_cancel _ (by simp)

/-- `(1 + g_h)(1 - h) = 1 - 9h²` for `g_h = h (1 - 9h)/(1 - h)`. -/
theorem bridge_Gh_add_one : (1 + bridgeGh) * (1 - X) = bridgeEh := by
  rw [bridgeGh, bridgeEh]
  linear_combination (X * (1 - 9 * X)) * bridge_Gh_inv

/-! ### The eta quotient `g` along the mirror map -/

/-- The logarithmic derivative of the eta quotient `g = q (E(q) E(q⁶)/(E(q²) E(q³)))¹²`:
`2 θg = (E₂(q) - 2E₂(q²) - 3E₂(q³) + 6E₂(q⁶)) g`. -/
theorem bridge_G_theta :
    2 * bridgeTheta bridgeG =
      (ramSysE2 - 2 * bridgeExpand 2 ramSysE2 - 3 * bridgeExpand 3 ramSysE2 +
        6 * bridgeExpand 6 ramSysE2) * bridgeG := by
  rw [bridgeG, bridge_theta_mul, bridge_theta_X, bridge_theta_pow]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  linear_combination (X * bridgeWq) * bridge_Wq_theta

/-- The pulled-back eta quotient satisfies `P θ_h g(q(h)) = (1 - 18h + 9h²) g(q(h))`. -/
theorem bridge_G_pull_theta :
    bridgeP * bridgeTheta (bridgePull bridgeG) =
      (1 - 18 * X + 9 * X ^ 2) * bridgePull bridgeG := by
  have h := congrArg bridgePull bridge_G_theta
  rw [map_mul, map_mul, map_ofNat, ← bridge_pull_theta, bridge_eis_pull_E2_comb,
    bridgeWh] at h
  have hu : (2 : ℚ⟦X⟧) * latticePeriodU ^ 2 ≠ 0 :=
    bridge_ne_zero_of_constantCoeff
      (by rw [map_mul, map_pow, latticePeriodU_constantCoeff, map_ofNat]; norm_num)
  apply mul_left_cancel₀ hu
  linear_combination h

/-- `P θ_h g_h = (1 - 18h + 9h²) g_h` for `g_h = h (1 - 9h)/(1 - h)`. -/
theorem bridge_Gh_theta :
    bridgeP * bridgeTheta bridgeGh = (1 - 18 * X + 9 * X ^ 2) * bridgeGh := by
  have hθi : bridgeTheta (1 - X : ℚ⟦X⟧)⁻¹ = (1 - X : ℚ⟦X⟧)⁻¹ ^ 2 * X := by
    rw [bridge_theta_inv (by simp), bridge_theta_sub, bridge_theta_one, bridge_theta_X]
    ring
  rw [bridgeGh, bridgeP, bridge_theta_mul, bridge_theta_mul, bridge_theta_X, hθi,
    bridge_theta_sub, bridge_theta_one, bridge_theta_mul, bridge_theta_ofNat, bridge_theta_X]
  linear_combination (X ^ 2 * (1 - 9 * X) ^ 2 * (1 - X)⁻¹) * bridge_Gh_inv

/-- **The eta quotient along the mirror map**: `g(q(h)) = h (1 - 9h)/(1 - h)`. -/
theorem bridge_g_pull : bridgePull bridgeG = bridgeGh := by
  refine bridge_logDeriv_unique_of_coeff 1 (P := bridgeP) (M := 1 - 18 * X + 9 * X ^ 2) ?_ ?_
    bridge_G_pull_theta bridge_Gh_theta ?_
  · simp [bridgeP]
  · simp [bridgeP]
  · rw [bridge_pull_coeff_one, bridgeG, bridgeGh, show (1 : ℕ) = 0 + 1 from rfl, mul_assoc,
      coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, map_pow, bridge_Wq_constantCoeff, map_mul,
      constantCoeff_inv]
    simp

/-- **`x = g/(1 + g)²` along the mirror map**: `x(q(h)) = h (1 - h)(1 - 9h)/(1 - 9h²)²`. -/
theorem bridge_x_pull : bridgePull bridgeXq = bridgeXh := by
  have h1 : constantCoeff ((1 + bridgeG) ^ 2) ≠ 0 := by simp [bridge_G_constantCoeff]
  have h2 : constantCoeff ((1 + bridgeGh) ^ 2) ≠ 0 := by simp [bridgeGh]
  have hE : constantCoeff (bridgeEh ^ 2) ≠ 0 := by simp [bridgeEh]
  rw [bridgeXq, map_mul, bridge_pull_inv h1, map_pow, map_add, map_one, bridge_g_pull,
    bridgeXh]
  refine (PowerSeries.eq_mul_inv_iff_mul_eq hE).2 ?_
  have hj : ((1 + bridgeGh) ^ 2)⁻¹ * (1 + bridgeGh) ^ 2 = 1 := PowerSeries.inv_mul_cancel _ h2
  have hg : bridgeGh * (1 - X) = X * (1 - 9 * X) := by
    rw [bridgeGh]
    linear_combination (X * (1 - 9 * X)) * bridge_Gh_inv
  rw [← bridge_Gh_add_one, bridgeP]
  linear_combination (bridgeGh * (1 - X) ^ 2) * hj + (1 - X) * hg

/-! ### Constant coefficients -/

/-- Both sides of Proposition 4.1 (variable `q`) have constant coefficient `1`. -/
theorem bridge_LR_constantCoeff :
    constantCoeff ((1 + bridgeG) * PowerSeries.subst bridgeXq bridgePhiEven) = 1 ∧
      constantCoeff (bridgeWq * bridgeRHSq) = 1 := by
  refine ⟨?_, ?_⟩
  · have h : constantCoeff (PowerSeries.subst bridgeXq bridgePhiEven) = 1 :=
      (constantCoeff_subst_of_constantCoeff_zero bridge_Xq_constantCoeff _).trans
        bridge_phiEven_constantCoeff
    rw [map_mul, h, map_add, bridge_G_constantCoeff, map_one, add_zero, mul_one]
  · rw [map_mul, bridge_Wq_constantCoeff, bridge_RHSq_constantCoeff, mul_one]

/-! ### The right side -/

/-- The logarithmic derivative of the right side `R = w̃ D(q²)⁸ D(q⁶)²⁴ / (D(q)⁴ D(q³)¹²)`:
`60 θR = (15 (E₂(q) - 2E₂(q²) - 3E₂(q³) + 6E₂(q⁶)) + E₄(q) - 4E₄(q²) + 9E₄(q³) - 36E₄(q⁶)) R`.
-/
theorem bridge_R_theta :
    60 * bridgeTheta (bridgeWq * bridgeRHSq) =
      (15 * (ramSysE2 - 2 * bridgeExpand 2 ramSysE2 - 3 * bridgeExpand 3 ramSysE2 +
          6 * bridgeExpand 6 ramSysE2) +
        (ramSysE4 - 4 * bridgeExpand 2 ramSysE4 + 9 * bridgeExpand 3 ramSysE4 -
          36 * bridgeExpand 6 ramSysE4)) * (bridgeWq * bridgeRHSq) := by
  rw [bridge_theta_mul]
  linear_combination (15 * bridgeRHSq) * bridge_Wq_theta + bridgeWq * bridge_RHSq_theta

/-- `½ · 2 = 1` in `ℚ⟦X⟧`. -/
theorem bridge_C_half : (C (1 / 2 : ℚ) : ℚ⟦X⟧) * 2 = 1 := by
  rw [← map_ofNat (C (R := ℚ)) 2, ← map_mul]
  norm_num

/-- **The right side along the mirror map**:
`P θ_h R(q(h)) = (½ (1 - 18h + 9h²) - ½ A u²) R(q(h))`. -/
theorem bridge_pullR_theta :
    bridgeP * bridgeTheta (bridgePull (bridgeWq * bridgeRHSq)) =
      bridgeLD * bridgePull (bridgeWq * bridgeRHSq) := by
  have h := congrArg bridgePull bridge_R_theta
  generalize bridgeWq * bridgeRHSq = Y at h ⊢
  rw [map_mul, map_mul, map_add, map_mul, map_ofNat, map_ofNat, ← bridge_pull_theta,
    bridge_eis_pull_E2_comb, bridge_eis_pull_E4_comb, bridgeWh] at h
  have hu : (60 : ℚ⟦X⟧) * latticePeriodU ^ 2 ≠ 0 :=
    bridge_ne_zero_of_constantCoeff
      (by rw [map_mul, map_pow, latticePeriodU_constantCoeff, map_ofNat]; norm_num)
  apply mul_left_cancel₀ hu
  rw [bridgeLD, smul_eq_C_mul]
  linear_combination h - (30 * latticePeriodU ^ 2 *
    ((1 - 18 * X + 9 * X ^ 2) - bridgeAh * latticePeriodU ^ 2) * bridgePull Y) * bridge_C_half

/-! ### The left side -/

/-- The left side pulled back: `[(1 + g) Φ₁(x)](q(h)) = (1 + g_h) Φ₁(x_h)`. -/
theorem bridge_L_pull :
    bridgePull ((1 + bridgeG) * PowerSeries.subst bridgeXq bridgePhiEven) =
      (1 + bridgeGh) * PowerSeries.subst bridgeXh bridgePhiEven := by
  rw [map_mul, map_add, map_one, bridge_g_pull, bridge_pull_subst bridge_Xq_constantCoeff,
    bridge_x_pull]

/-- The logarithmic derivative of `Φ₁(x_h)`:
`2 P E θ_h Φ₁(x_h) = -A ((1 - 9h²) u² - 1) Φ₁(x_h)`
(chain rule along `x_h`, `2 θΦ₁ = -(𝒫 - 1) Φ₁` and `𝒫(x_h) = (1 - 9h²) u²`). -/
theorem bridge_phiEven_xh_theta :
    2 * (bridgeP * bridgeEh * bridgeTheta (PowerSeries.subst bridgeXh bridgePhiEven)) =
      -(bridgeAh * (bridgeEh * latticePeriodU ^ 2 - 1)) *
        PowerSeries.subst bridgeXh bridgePhiEven := by
  have hs : HasSubst bridgeXh := HasSubst.of_constantCoeff_zero' bridge_xh_constantCoeff
  have h := congrArg (PowerSeries.substAlgHom (R := ℚ) hs) bridge_phiEven_theta
  simp only [map_mul, map_neg, map_sub, map_one, map_ofNat] at h
  simp only [coe_substAlgHom] at h
  rw [bridge_period_pull] at h
  rw [bridge_xh_theta_subst]
  linear_combination bridgeAh * h

/-- The logarithmic derivative of `1 + g_h = (1 - 9h²)/(1 - h)`:
`2 P E θ_h (1 + g_h) = ((1 - 18h + 9h²) E - A) (1 + g_h)`. -/
theorem bridge_Gh_add_one_theta :
    2 * (bridgeP * bridgeEh * bridgeTheta (1 + bridgeGh)) =
      ((1 - 18 * X + 9 * X ^ 2) * bridgeEh - bridgeAh) * (1 + bridgeGh) := by
  have h := bridge_Gh_theta
  have hg : bridgeGh * (1 - X) = X * (1 - 9 * X) := by
    rw [bridgeGh]
    linear_combination (X * (1 - 9 * X)) * bridge_Gh_inv
  rw [bridge_theta_add, bridge_theta_one, zero_add]
  have hE := bridge_Gh_add_one
  rw [bridgeEh] at hE ⊢
  rw [bridgeAh]
  -- `2 E (P θg - c g) + 2 c h (1 - 9h) ((1 + g)(1 - h) - E)/(1 - h)`, cleared of `1 - h`
  have key : (1 - X : ℚ⟦X⟧) * (2 * (bridgeP * (1 - 9 * X ^ 2) * bridgeTheta bridgeGh) -
      ((1 - 18 * X + 9 * X ^ 2) * (1 - 9 * X ^ 2) -
        (1 - 18 * X + 9 * X ^ 2) * (1 - 2 * X + 9 * X ^ 2)) * (1 + bridgeGh)) = 0 := by
    linear_combination (2 * (1 - X) * (1 - 9 * X ^ 2)) * h -
      (2 * (1 - 18 * X + 9 * X ^ 2) * X * (1 - 9 * X)) * hE +
      (2 * (1 - 18 * X + 9 * X ^ 2) * (1 - 9 * X ^ 2)) * hg
  have hne : (1 - X : ℚ⟦X⟧) ≠ 0 := bridge_ne_zero_of_constantCoeff (by simp)
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hne)

/-- **The left side along the mirror map**:
`P θ_h L(q(h)) = (½ (1 - 18h + 9h²) - ½ A u²) L(q(h))` for `L = (1 + g) Φ₁(g/(1 + g)²)`. -/
theorem bridge_pullL_theta :
    bridgeP *
        bridgeTheta (bridgePull ((1 + bridgeG) * PowerSeries.subst bridgeXq bridgePhiEven)) =
      bridgeLD * bridgePull ((1 + bridgeG) * PowerSeries.subst bridgeXq bridgePhiEven) := by
  rw [bridge_L_pull, bridge_theta_mul]
  have h1 := bridge_Gh_add_one_theta
  have h2 := bridge_phiEven_xh_theta
  have hE : (2 : ℚ⟦X⟧) * bridgeEh ≠ 0 :=
    bridge_ne_zero_of_constantCoeff
      (by rw [map_mul, bridge_Eh_constantCoeff, map_ofNat]; norm_num)
  apply mul_left_cancel₀ hE
  rw [bridgeLD, smul_eq_C_mul]
  generalize PowerSeries.subst bridgeXh bridgePhiEven = F at h2 ⊢
  linear_combination F * h1 + (1 + bridgeGh) * h2 -
    (bridgeEh * ((1 - 18 * X + 9 * X ^ 2) - bridgeAh * latticePeriodU ^ 2) *
      (1 + bridgeGh) * F) * bridge_C_half

end Ising3D
