import Ising.Shared.ModularForms.LevelSix.Calculus

/-!
# The level-six bridge: the candidates for `E₂(q^d)`, `E₄(q^d)`, `E₆(q^d)`

With `u = latticePeriodU`, `P = (1 - h)(1 - 9h)` and `W = P u²`, the candidates
`Z₂ = (12/d) P u θu + α_d u²`, `Z₄ = β_d u⁴`, `Z₆ = γ_d u⁶` (`d = 1, 2, 3, 6`) solve the
`d`-scaled Ramanujan system pulled back to the variable `h`.

* `bridge_cand_sys_generic`: reduction of the three equations to polynomial identities, using
  only the `u`-equation;
* `bridge_cand_sys`: the candidates solve the system for `d = 1, 2, 3, 6` (twelve polynomial
  identities);
* `bridge_A_values`, `bridge_Usq_coeff`: the numbers `a₀, …, a₆` and the coefficients of `u²`;
* `bridge_cand_low`: the candidates have constant coefficients `1` and
  `[h^d] Z₂ = -24`.
-/

open PowerSeries

namespace Ising3D

/-- **The candidates solve the `d`-system**, generic form: if `u` solves the `u`-equation,
`d κ = 12`, and the polynomials `α`, `β`, `γ` satisfy
`12 P (κ r₀ + θα) = d (α² - β)`, `3 P θβ = d (α β - γ)`, `2 P θγ = d (α γ - β²)` with
`r₀ = 3h (1 - 3h)`, then `(κ P u θu + α u², β u⁴, γ u⁶)` solves the `d`-scaled Ramanujan system
with `W = P u²`. -/
theorem bridge_cand_sys_generic {u : ℚ⟦X⟧}
    (hODE : bridgeP * bridgeTheta (bridgeTheta u) =
      2 * X * (5 - 9 * X) * bridgeTheta u + 3 * X * (1 - 3 * X) * u)
    (d : ℕ) (κ : ℚ) (hκ : (d : ℚ) * κ = 12) (α β γ : ℚ⟦X⟧)
    (i2 : 12 * bridgeP * (PowerSeries.C κ * (3 * X * (1 - 3 * X)) + bridgeTheta α) =
      (d : ℚ⟦X⟧) * (α ^ 2 - β))
    (i4 : 3 * bridgeP * bridgeTheta β = (d : ℚ⟦X⟧) * (α * β - γ))
    (i6 : 2 * bridgeP * bridgeTheta γ = (d : ℚ⟦X⟧) * (α * γ - β ^ 2)) :
    bridgeRamSys (bridgeP * u ^ 2) d (κ • (bridgeP * u * bridgeTheta u) + α * u ^ 2)
      (β * u ^ 4) (γ * u ^ 6) := by
  have hP : bridgeTheta bridgeP + 2 * X * (5 - 9 * X) = 0 := by
    simp only [bridgeP, bridge_theta_mul, bridge_theta_sub, bridge_theta_one, bridge_theta_X,
      bridge_theta_ofNat]
    ring
  have hκ' : (d : ℚ⟦X⟧) * PowerSeries.C κ = 12 := by
    rw [← map_natCast PowerSeries.C d, ← map_mul, hκ, map_ofNat]
  set V := bridgeTheta u with hV
  set K := PowerSeries.C κ with hK
  have hZ : κ • (bridgeP * u * V) = K * (bridgeP * u * V) := smul_eq_C_mul _ _
  have hθZ : bridgeTheta (κ • (bridgeP * u * V) + α * u ^ 2) =
      K * (bridgeTheta bridgeP * u * V + bridgeP * V * V + bridgeP * u * bridgeTheta V) +
        bridgeTheta α * u ^ 2 + α * (2 * u * V) := by
    rw [hZ]
    simp only [bridge_theta_add, bridge_theta_mul, hK, bridge_theta_C, bridge_theta_pow, ← hV]
    push_cast
    ring
  have hθB : bridgeTheta (β * u ^ 4) = bridgeTheta β * u ^ 4 + β * (4 * u ^ 3 * V) := by
    simp only [bridge_theta_mul, bridge_theta_pow, ← hV]; push_cast; ring
  have hθC : bridgeTheta (γ * u ^ 6) = bridgeTheta γ * u ^ 6 + γ * (6 * u ^ 5 * V) := by
    simp only [bridge_theta_mul, bridge_theta_pow, ← hV]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hθZ, hZ]
    linear_combination (12 * K * bridgeP * u ^ 3) * hODE + (12 * K * bridgeP * u ^ 3 * V) * hP -
      (K * bridgeP ^ 2 * u ^ 2 * V ^ 2 + 2 * α * bridgeP * u ^ 3 * V) * hκ' + u ^ 4 * i2
  · rw [hθB, hZ]
    linear_combination u ^ 6 * i4 - (β * bridgeP * u ^ 5 * V) * hκ'
  · rw [hθC, hZ]
    linear_combination u ^ 8 * i6 - (γ * bridgeP * u ^ 7 * V) * hκ'

/-- **The candidates solve the `d`-system** for `d = 1, 2, 3, 6`: with `W = P u²`,
`12 W θZ₂ = d (Z₂² - β_d u⁴)`, `3 W θ(β_d u⁴) = d (Z₂ β_d u⁴ - γ_d u⁶)`,
`2 W θ(γ_d u⁶) = d (Z₂ γ_d u⁶ - β_d² u⁸)`. -/
theorem bridge_cand_sys (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6) :
    bridgeRamSys bridgeWh d (bridgeZ2 d) (bridgeBeta d * latticePeriodU ^ 4)
      (bridgeGamma d * latticePeriodU ^ 6) := by
  unfold bridgeWh bridgeZ2
  rcases hd with rfl | rfl | rfl | rfl <;>
  · refine bridge_cand_sys_generic bridge_U_ode _ _ (by norm_num) _ _ _ ?_ ?_ ?_ <;>
    · simp only [bridgeAlpha, bridgeBeta, bridgeGamma, bridgeP, bridge_theta_add,
        bridge_theta_sub, bridge_theta_mul, bridge_theta_pow, bridge_theta_X, bridge_theta_one,
        bridge_theta_ofNat]
      norm_num [map_ofNat]
      ring

/-! ### Low-order coefficients -/

/-- The Apéry-like numbers `a₀, …, a₆ = 1, 3, 15, 93, 639, 4653, 35169`. -/
theorem bridge_A_values :
    latticePeriodA 0 = 1 ∧ latticePeriodA 1 = 3 ∧ latticePeriodA 2 = 15 ∧
      latticePeriodA 3 = 93 ∧ latticePeriodA 4 = 639 ∧ latticePeriodA 5 = 4653 ∧
      latticePeriodA 6 = 35169 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The coefficient of `Xⁿ` in a product, as a sum over `i ≤ n`. -/
theorem bridge_coeff_mul_range (F G : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F * G) = ∑ i ∈ Finset.range (n + 1), coeff i F * coeff (n - i) G := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- The coefficients of `u² = 1 + 6h + 39h² + 276h³ + 2061h⁴ + 15930h⁵ + 126075h⁶ + …`. -/
theorem bridge_Usq_coeff :
    coeff 0 (latticePeriodU ^ 2) = 1 ∧ coeff 1 (latticePeriodU ^ 2) = 6 ∧
      coeff 2 (latticePeriodU ^ 2) = 39 ∧ coeff 3 (latticePeriodU ^ 2) = 276 ∧
      coeff 4 (latticePeriodU ^ 2) = 2061 ∧ coeff 5 (latticePeriodU ^ 2) = 15930 ∧
      coeff 6 (latticePeriodU ^ 2) = 126075 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := bridge_A_values
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [sq, bridge_coeff_mul_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, latticePeriodU_coeff, a0, a1, a2,
      a3, a4, a5, a6]
    norm_num

/-- Multiplication by a quadratic polynomial `1 + a X + b X²`, coefficientwise. -/
theorem bridge_coeff_quad_mul (a b : ℚ) (F : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((1 + C a * X + C b * X ^ 2) * F) =
      coeff n F + a * (if 1 ≤ n then coeff (n - 1) F else 0) +
        b * (if 2 ≤ n then coeff (n - 2) F else 0) := by
  have h : (1 + C a * X + C b * X ^ 2) * F = F + C a * (X ^ 1 * F) + C b * (X ^ 2 * F) := by
    ring
  rw [h, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']

/-- The candidate `Z₂` in terms of `u²`: `Z₂ = (6/d) P θ(u²) + α_d u²`. -/
theorem bridge_Z2_eq (d : ℕ) :
    bridgeZ2 d = C ((6 : ℚ) / d) * (bridgeP * bridgeTheta (latticePeriodU ^ 2)) +
      bridgeAlpha d * latticePeriodU ^ 2 := by
  rw [bridgeZ2, smul_eq_C_mul, bridge_theta_pow]
  have h : (C ((12 : ℚ) / d) : ℚ⟦X⟧) = C ((6 : ℚ) / d) * 2 := by
    rw [← map_ofNat (C (R := ℚ)) 2, ← map_mul]
    congr 1
    ring
  rw [h]
  push_cast
  ring

/-- `P = 1 - 10h + 9h²`, in the form used for coefficient extraction. -/
theorem bridge_P_eq_quad : bridgeP = 1 + C (-10 : ℚ) * X + C (9 : ℚ) * X ^ 2 := by
  rw [bridgeP, map_neg, map_ofNat, map_ofNat]
  ring

/-- **Low-order data of the candidates**: constant coefficients `(1, 1, 1)`, and the
coefficient of `h^d` in `Z₂ = (12/d) P u θu + α_d u²` is `-24` (`d = 1, 2, 3, 6`). -/
theorem bridge_cand_low (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6) :
    constantCoeff (bridgeZ2 d) = 1 ∧ constantCoeff (bridgeBeta d * latticePeriodU ^ 4) = 1 ∧
      constantCoeff (bridgeGamma d * latticePeriodU ^ 6) = 1 ∧ coeff d (bridgeZ2 d) = -24 := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := bridge_Usq_coeff
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hd with rfl | rfl | rfl | rfl <;>
      simp [bridgeZ2, bridgeAlpha, bridgeP, latticePeriodU_constantCoeff,
        bridge_theta_constantCoeff]
  · rcases hd with rfl | rfl | rfl | rfl <;>
      simp [bridgeBeta, latticePeriodU_constantCoeff]
  · rcases hd with rfl | rfl | rfl | rfl <;>
      simp [bridgeGamma, latticePeriodU_constantCoeff]
  · rw [bridge_Z2_eq, bridge_P_eq_quad]
    rcases hd with rfl | rfl | rfl | rfl
    · rw [show bridgeAlpha 1 = 1 + C (-66 : ℚ) * X + C (81 : ℚ) * X ^ 2 by
        rw [bridgeAlpha, map_neg, map_ofNat, map_ofNat]; ring]
      rw [map_add, coeff_C_mul, bridge_coeff_quad_mul, bridge_coeff_quad_mul]
      simp only [bridge_coeff_theta, s0, s1]
      norm_num
    · rw [show bridgeAlpha 2 = 1 + C (-24 : ℚ) * X + C (27 : ℚ) * X ^ 2 by
        rw [bridgeAlpha, map_neg, map_ofNat, map_ofNat]; ring]
      rw [map_add, coeff_C_mul, bridge_coeff_quad_mul, bridge_coeff_quad_mul]
      simp only [bridge_coeff_theta, s0, s1, s2]
      norm_num
    · rw [show bridgeAlpha 3 = 1 + C (-18 : ℚ) * X + C (33 : ℚ) * X ^ 2 by
        rw [bridgeAlpha, map_neg, map_ofNat, map_ofNat]; ring]
      rw [map_add, coeff_C_mul, bridge_coeff_quad_mul, bridge_coeff_quad_mul]
      simp only [bridge_coeff_theta, s1, s2, s3]
      norm_num
    · rw [show bridgeAlpha 6 = 1 + C (-12 : ℚ) * X + C (15 : ℚ) * X ^ 2 by
        rw [bridgeAlpha, map_neg, map_ofNat, map_ofNat]; ring]
      rw [map_add, coeff_C_mul, bridge_coeff_quad_mul, bridge_coeff_quad_mul]
      simp only [bridge_coeff_theta, s4, s5, s6]
      norm_num

end Ising3D
