import Ising.Shared.ModularForms.LevelSix.Calculus

/-!
# The level-six bridge: the lattice period along `x(h)`

With `P = (1 - h)(1 - 9h)`, `E = 1 - 9h²`, `A = (1 - 18h + 9h²)(1 - 2h + 9h²)`,
`x(h) = h P / E²`, the Apéry-like series `u = latticePeriodU` and the lattice period
`𝒫 = latticePeriodP`, this file proves

* `bridge_xh_theta`: `P E θ x(h) = A x(h)`, i.e. `θ_h log x = A / (P E)`;
* `bridge_xh_theta_subst`: the chain rule `P E θ(F ∘ x(h)) = A (θF) ∘ x(h)`;
* `bridge_period_pull_ode`: the pulled-back lattice period `𝒫 ∘ x(h)` is annihilated by the
  third-order operator `bridgeM`;
* `bridge_symsq_ode`: so is `(1 - 9h²) u²` (symmetric square of the `u`-equation);
* `bridge_M_unique`: a solution of `M F = 0` without constant term vanishes (the indicial
  polynomial of `M` is `n³`);
* `bridge_period_pull`: **`𝒫(x(h)) = (1 - 9h²) u(h)²`**.

The pulled-back equation is obtained from `G_j = (θʲ𝒫) ∘ x(h)`, `Q θG_j = A G_{j+1}` with
`Q = P E`, hence `Q² θ²G₀` and `Q³ θ³G₀` as combinations of the `G_j` (`bridge_period_chain`),
and the polynomial identity `P Q³ M(G₀) = A Q³ ∑ c̃_j G_j`, where `∑ c̃_j G_j` is `E⁴` times
the lattice-period equation substituted at `x(h)`.
-/

open PowerSeries

namespace Ising3D

/-! ### The series `x(h)` -/

/-- `E = 1 - 9h²` has constant coefficient `1`. -/
theorem bridge_Eh_constantCoeff : constantCoeff bridgeEh = 1 := by
  simp [bridgeEh]

/-- `P = (1 - h)(1 - 9h)` has constant coefficient `1`. -/
theorem bridge_P_constantCoeff : constantCoeff bridgeP = 1 := by
  simp [bridgeP]

/-- `x(h) = h P / E²` has no constant term. -/
theorem bridge_xh_constantCoeff : constantCoeff bridgeXh = 0 := by
  simp [bridgeXh]

/-- `x(h) (1 - 9h²)² = h (1 - h)(1 - 9h)`. -/
theorem bridge_xh_mul : bridgeXh * bridgeEh ^ 2 = X * bridgeP := by
  have h : constantCoeff (bridgeEh ^ 2) ≠ 0 := by
    rw [map_pow, bridge_Eh_constantCoeff]
    norm_num
  rw [bridgeXh, mul_assoc, PowerSeries.inv_mul_cancel _ h, mul_one]

/-- `x(h)` is not the zero series. -/
theorem bridge_xh_ne_zero : bridgeXh ≠ 0 := by
  intro h
  have h1 := bridge_xh_mul
  rw [h, zero_mul] at h1
  have h2 := congrArg (coeff 1) h1
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    bridge_P_constantCoeff, map_zero] at h2
  exact zero_ne_one h2

/-- `θ (Xⁿ) = n Xⁿ`. -/
theorem bridge_period_theta_X_pow (n : ℕ) : bridgeTheta (X ^ n) = (n : ℚ⟦X⟧) * X ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bridge_theta_one]
  · rw [bridge_theta_pow, bridge_theta_X, mul_assoc, pow_sub_one_mul hn.ne']

/-- **`(1 - h)(1 - 9h)(1 - 9h²) θ x(h) = A x(h)`**, i.e. `θ_h log x = A / (P E)`. -/
theorem bridge_xh_theta : bridgeP * bridgeEh * bridgeTheta bridgeXh = bridgeAh * bridgeXh := by
  have hc : constantCoeff (bridgeEh ^ 2) ≠ 0 := by
    rw [map_pow, bridge_Eh_constantCoeff]
    norm_num
  have h1 : (bridgeEh ^ 2)⁻¹ * bridgeEh ^ 2 = 1 := PowerSeries.inv_mul_cancel _ hc
  have hE : bridgeTheta bridgeEh = -18 * X ^ 2 := by
    simp only [bridgeEh, bridge_theta_sub, bridge_theta_one, bridge_theta_mul,
      bridge_theta_ofNat, bridge_period_theta_X_pow]
    push_cast
    ring
  have hP : bridgeTheta bridgeP = -10 * X + 18 * X ^ 2 := by
    simp only [bridgeP, bridge_theta_mul, bridge_theta_sub, bridge_theta_one, bridge_theta_X,
      bridge_theta_ofNat]
    ring
  have hE2 : bridgeTheta (bridgeEh ^ 2) = 2 * bridgeEh * (-18 * X ^ 2) := by
    rw [pow_two, bridge_theta_mul, hE]
    ring
  have hx : bridgeTheta bridgeXh =
      (X * bridgeP + X * (-10 * X + 18 * X ^ 2)) * (bridgeEh ^ 2)⁻¹ +
        X * bridgeP * (-((bridgeEh ^ 2)⁻¹ ^ 2 * (2 * bridgeEh * (-18 * X ^ 2)))) := by
    rw [bridgeXh, bridge_theta_mul, bridge_theta_mul, bridge_theta_X, hP, bridge_theta_inv hc,
      hE2]
  rw [hx]
  simp only [bridgeXh, bridgeAh, bridgeP, bridgeEh] at h1 ⊢
  linear_combination
    (36 * X ^ 3 * ((1 - X) * (1 - 9 * X)) ^ 2 * ((1 - 9 * X ^ 2) ^ 2)⁻¹) * h1

/-- **Chain rule along `x(h)`**: `P E θ(F ∘ x(h)) = A (θF) ∘ x(h)`. -/
theorem bridge_xh_theta_subst (F : ℚ⟦X⟧) :
    bridgeP * bridgeEh * bridgeTheta (PowerSeries.subst bridgeXh F) =
      bridgeAh * PowerSeries.subst bridgeXh (bridgeTheta F) := by
  have hch := bridge_theta_subst bridge_xh_constantCoeff F
  apply mul_left_cancel₀ bridge_xh_ne_zero
  linear_combination (bridgeP * bridgeEh) * hch +
    PowerSeries.subst bridgeXh (bridgeTheta F) * bridge_xh_theta

/-! ### The pulled-back lattice-period equation -/

/-- **Iterating a first-order chain rule.** If `Q θG_j = A G_{j+1}` for `j = 0, 1, 2`, and
`θQ = Q₁`, `θQ₁ = Q₂`, `θA = A₁`, `θA₁ = A₂`, then
`Q² θ²G₀ = (Q A₁ - A Q₁) G₁ + A² G₂` and
`Q³ θ³G₀ = Q (Q A₂ - A Q₂) G₁ + ((Q A₁ - A Q₁) A + 2 Q A A₁) G₂ + A³ G₃ - 2 Q₁ (Q² θ²G₀)`. -/
theorem bridge_period_chain {Q A Q1 A1 Q2 A2 G0 G1 G2 G3 : ℚ⟦X⟧}
    (hQ1 : bridgeTheta Q = Q1) (hQ2 : bridgeTheta Q1 = Q2) (hA1 : bridgeTheta A = A1)
    (hA2 : bridgeTheta A1 = A2) (h0 : Q * bridgeTheta G0 = A * G1)
    (h1 : Q * bridgeTheta G1 = A * G2) (h2 : Q * bridgeTheta G2 = A * G3) :
    Q ^ 2 * bridgeTheta (bridgeTheta G0) = (Q * A1 - A * Q1) * G1 + A ^ 2 * G2 ∧
      Q ^ 3 * bridgeTheta (bridgeTheta (bridgeTheta G0)) =
        Q * (Q * A2 - A * Q2) * G1 + ((Q * A1 - A * Q1) * A + Q * (2 * A * A1)) * G2 +
          A ^ 3 * G3 - 2 * Q1 * ((Q * A1 - A * Q1) * G1 + A ^ 2 * G2) := by
  have d1 := congrArg bridgeTheta h0
  rw [bridge_theta_mul, bridge_theta_mul, hQ1, hA1] at d1
  have e2 : Q ^ 2 * bridgeTheta (bridgeTheta G0) = (Q * A1 - A * Q1) * G1 + A ^ 2 * G2 := by
    linear_combination Q * d1 + A * h1 - Q1 * h0
  refine ⟨e2, ?_⟩
  have hQsq : bridgeTheta (Q ^ 2) = 2 * Q * Q1 := by
    rw [pow_two, bridge_theta_mul, hQ1]
    ring
  have hAsq : bridgeTheta (A ^ 2) = 2 * A * A1 := by
    rw [pow_two, bridge_theta_mul, hA1]
    ring
  have d2 := congrArg bridgeTheta e2
  rw [bridge_theta_mul, hQsq, bridge_theta_add, bridge_theta_mul, bridge_theta_mul, hAsq,
    bridge_theta_sub, bridge_theta_mul, bridge_theta_mul, hQ1, hQ2, hA1, hA2] at d2
  linear_combination Q * d2 + (Q * A1 - A * Q1) * h1 + A ^ 2 * h2 - 2 * Q1 * e2

/-- The lattice-period equation substituted at `x = x(h)` and multiplied by `E⁴`: with
`G_j = (θʲ𝒫) ∘ x(h)` and `p = h P`,
`(E⁴ - 40 p E² + 144 p²) G₃ + (-60 p E² + 432 p²) G₂ + (-32 p E² + 396 p²) G₁ +
(-6 p E² + 108 p²) G₀ = 0`. -/
theorem bridge_period_subst_ode :
    (bridgeEh ^ 4 - 40 * (X * bridgeP) * bridgeEh ^ 2 + 144 * (X * bridgeP) ^ 2) *
        PowerSeries.subst bridgeXh (bridgeTheta (bridgeTheta (bridgeTheta latticePeriodP))) +
      (-60 * (X * bridgeP) * bridgeEh ^ 2 + 432 * (X * bridgeP) ^ 2) *
        PowerSeries.subst bridgeXh (bridgeTheta (bridgeTheta latticePeriodP)) +
      (-32 * (X * bridgeP) * bridgeEh ^ 2 + 396 * (X * bridgeP) ^ 2) *
        PowerSeries.subst bridgeXh (bridgeTheta latticePeriodP) +
      (-6 * (X * bridgeP) * bridgeEh ^ 2 + 108 * (X * bridgeP) ^ 2) *
        PowerSeries.subst bridgeXh latticePeriodP = 0 := by
  have hs : HasSubst bridgeXh := HasSubst.of_constantCoeff_zero' bridge_xh_constantCoeff
  have hS := congrArg (PowerSeries.substAlgHom (R := ℚ) hs) bridge_period_ode
  simp only [map_add, map_mul, map_sub, map_neg, map_pow, map_ofNat, map_one, map_zero,
    PowerSeries.substAlgHom_X] at hS
  simp only [PowerSeries.coe_substAlgHom] at hS
  have hm := bridge_xh_mul
  linear_combination bridgeEh ^ 4 * hS -
    ((-40 * bridgeEh ^ 2 + 144 * (X * bridgeP + bridgeXh * bridgeEh ^ 2)) *
        PowerSeries.subst bridgeXh (bridgeTheta (bridgeTheta (bridgeTheta latticePeriodP))) +
      (-60 * bridgeEh ^ 2 + 432 * (X * bridgeP + bridgeXh * bridgeEh ^ 2)) *
        PowerSeries.subst bridgeXh (bridgeTheta (bridgeTheta latticePeriodP)) +
      (-32 * bridgeEh ^ 2 + 396 * (X * bridgeP + bridgeXh * bridgeEh ^ 2)) *
        PowerSeries.subst bridgeXh (bridgeTheta latticePeriodP) +
      (-6 * bridgeEh ^ 2 + 108 * (X * bridgeP + bridgeXh * bridgeEh ^ 2)) *
        PowerSeries.subst bridgeXh latticePeriodP) * hm

/-- `θ (P E) = -10h + 270h³ - 324h⁴`, for `P E = 1 - 10h + 90h³ - 81h⁴`. -/
theorem bridge_period_theta_Q :
    bridgeTheta (bridgeP * bridgeEh) = -10 * X + 270 * X ^ 3 - 324 * X ^ 4 := by
  simp only [bridgeP, bridgeEh, bridge_theta_mul, bridge_theta_sub, bridge_theta_one,
    bridge_theta_X, bridge_theta_ofNat, bridge_period_theta_X_pow]
  push_cast
  ring

/-- `θ (-10h + 270h³ - 324h⁴) = -10h + 810h³ - 1296h⁴`. -/
theorem bridge_period_theta_Q1 :
    bridgeTheta (-10 * X + 270 * X ^ 3 - 324 * X ^ 4 : ℚ⟦X⟧) =
      -10 * X + 810 * X ^ 3 - 1296 * X ^ 4 := by
  simp only [bridge_theta_mul, bridge_theta_sub, bridge_theta_add, bridge_theta_neg,
    bridge_theta_X, bridge_theta_ofNat, bridge_period_theta_X_pow]
  push_cast
  ring

/-- `θ A = -20h + 108h² - 540h³ + 324h⁴`, for `A = 1 - 20h + 54h² - 180h³ + 81h⁴`. -/
theorem bridge_period_theta_A :
    bridgeTheta bridgeAh = -20 * X + 108 * X ^ 2 - 540 * X ^ 3 + 324 * X ^ 4 := by
  simp only [bridgeAh, bridge_theta_mul, bridge_theta_sub, bridge_theta_add, bridge_theta_one,
    bridge_theta_X, bridge_theta_ofNat, bridge_period_theta_X_pow]
  push_cast
  ring

/-- `θ (-20h + 108h² - 540h³ + 324h⁴) = -20h + 216h² - 1620h³ + 1296h⁴`. -/
theorem bridge_period_theta_A1 :
    bridgeTheta (-20 * X + 108 * X ^ 2 - 540 * X ^ 3 + 324 * X ^ 4 : ℚ⟦X⟧) =
      -20 * X + 216 * X ^ 2 - 1620 * X ^ 3 + 1296 * X ^ 4 := by
  simp only [bridge_theta_mul, bridge_theta_sub, bridge_theta_add, bridge_theta_neg,
    bridge_theta_X, bridge_theta_ofNat, bridge_period_theta_X_pow]
  push_cast
  ring

set_option maxRecDepth 20000 in
/-- **Pull-back of the lattice-period equation**: `M (𝒫 ∘ x(h)) = 0` for the third-order
operator `M = bridgeM`. With `G_j = (θʲ𝒫) ∘ x(h)` and `Q = P E`, the chain rule gives
`Q θG_j = A G_{j+1}`, and `P Q³ M(G₀) = A Q³ ∑ c̃_j G_j`, where `∑ c̃_j G_j` is `E⁴` times the
lattice-period equation substituted at `x(h)`. -/
theorem bridge_period_pull_ode : bridgeM (PowerSeries.subst bridgeXh latticePeriodP) = 0 := by
  have h0 := bridge_xh_theta_subst latticePeriodP
  have h1 := bridge_xh_theta_subst (bridgeTheta latticePeriodP)
  have h2 := bridge_xh_theta_subst (bridgeTheta (bridgeTheta latticePeriodP))
  obtain ⟨e2, e3⟩ := bridge_period_chain bridge_period_theta_Q bridge_period_theta_Q1
    bridge_period_theta_A bridge_period_theta_A1 h0 h1 h2
  have hCT := bridge_period_subst_ode
  have hne : bridgeP * (bridgeP * bridgeEh) ^ 3 ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    rw [map_mul, map_pow, map_mul, bridge_P_constantCoeff, bridge_Eh_constantCoeff] at h'
    norm_num at h'
  have key : bridgeP * (bridgeP * bridgeEh) ^ 3 *
      bridgeM (PowerSeries.subst bridgeXh latticePeriodP) = 0 := by
    unfold bridgeM
    generalize PowerSeries.subst bridgeXh latticePeriodP = G0 at *
    generalize PowerSeries.subst bridgeXh (bridgeTheta latticePeriodP) = G1 at *
    generalize PowerSeries.subst bridgeXh (bridgeTheta (bridgeTheta latticePeriodP)) = G2 at *
    generalize PowerSeries.subst bridgeXh
      (bridgeTheta (bridgeTheta (bridgeTheta latticePeriodP))) = G3 at *
    generalize bridgeTheta (bridgeTheta (bridgeTheta G0)) = T3 at *
    generalize bridgeTheta (bridgeTheta G0) = T2 at *
    generalize bridgeTheta G0 = T1 at *
    simp only [bridgeP, bridgeEh, bridgeAh] at h0 e2 e3 hCT ⊢
    linear_combination
      ((1 - X) * (1 - 9 * X) * (((1 - X) * (1 - 9 * X)) ^ 2 * (1 - 9 * X ^ 2) ^ 3)) * e3 +
      ((1 - X) * (1 - 9 * X) * ((1 - X) * (1 - 9 * X) * (1 - 9 * X ^ 2)) *
        (-(6 * X * ((1 - X) * (1 - 9 * X)) * (1 - 9 * X ^ 2) ^ 2 *
          (45 * X ^ 2 - 18 * X + 5)))) * e2 +
      ((1 - X) * (1 - 9 * X) * ((1 - X) * (1 - 9 * X) * (1 - 9 * X ^ 2)) ^ 2 *
        (-(2 * X * (1 - 9 * X ^ 2) * (8019 * X ^ 6 - 20250 * X ^ 5 + 18549 * X ^ 4 -
          10188 * X ^ 3 + 2061 * X ^ 2 - 250 * X + 11)))) * h0 +
      ((1 - 18 * X + 9 * X ^ 2) * (1 - 2 * X + 9 * X ^ 2) *
        ((1 - X) * (1 - 9 * X) * (1 - 9 * X ^ 2)) ^ 3) * hCT
  exact (mul_eq_zero.1 key).resolve_left hne

/-! ### The symmetric square and the comparison -/

/-- **Symmetric square**: `M ((1 - 9h²) u²) = 0`. With `V = θu`, the certificate is
`M(E u²) = 2E⁴ (3 P V + (18h² - 10h) u) · (u-equation) + 2 u P E⁴ · θ(u-equation)`. -/
theorem bridge_symsq_ode : bridgeM (bridgeEh * latticePeriodU ^ 2) = 0 := by
  have hODE := bridge_U_ode
  unfold bridgeM
  set u := latticePeriodU
  set V := bridgeTheta u with hV
  set W := bridgeTheta V with hW
  set Wt := bridgeTheta W with hWt
  have hX2 : bridgeTheta (X ^ 2 : ℚ⟦X⟧) = 2 * X ^ 2 := by
    rw [bridge_period_theta_X_pow]
    push_cast
    ring
  have hE : bridgeTheta bridgeEh = -18 * X ^ 2 := by
    simp only [bridgeEh, bridge_theta_sub, bridge_theta_one, bridge_theta_mul,
      bridge_theta_ofNat, hX2]
    ring
  have hE2 : bridgeTheta (-18 * X ^ 2 : ℚ⟦X⟧) = -36 * X ^ 2 := by
    rw [bridge_theta_mul, hX2, bridge_theta_neg, bridge_theta_ofNat]
    ring
  have hE3 : bridgeTheta (-36 * X ^ 2 : ℚ⟦X⟧) = -72 * X ^ 2 := by
    rw [bridge_theta_mul, hX2, bridge_theta_neg, bridge_theta_ofNat]
    ring
  have hODE' : (-10 * X + 18 * X ^ 2) * W + bridgeP * Wt =
      (10 * X - 36 * X ^ 2) * V + 2 * X * (5 - 9 * X) * W + (3 * X - 18 * X ^ 2) * u +
        3 * X * (1 - 3 * X) * V := by
    have h := congrArg bridgeTheta hODE
    simp only [bridgeP, bridge_theta_mul, bridge_theta_add, bridge_theta_sub, bridge_theta_X,
      bridge_theta_one, bridge_theta_ofNat] at h
    rw [← hV, ← hW, ← hWt] at h
    simp only [bridgeP]
    linear_combination h
  have h1 : bridgeTheta (bridgeEh * u ^ 2) = -18 * X ^ 2 * u ^ 2 + bridgeEh * (2 * u * V) := by
    simp only [bridge_theta_mul, hE, bridge_theta_pow, ← hV]
    push_cast
    ring
  have h2 : bridgeTheta (bridgeTheta (bridgeEh * u ^ 2)) =
      -36 * X ^ 2 * u ^ 2 + (-18 * X ^ 2) * (2 * u * V) + (-18 * X ^ 2) * (2 * u * V) +
        bridgeEh * (2 * V * V + 2 * u * W) := by
    rw [h1]
    simp only [bridge_theta_add, bridge_theta_mul, hE, hE2, bridge_theta_pow,
      bridge_theta_ofNat, ← hV, ← hW]
    push_cast
    ring
  have h3 : bridgeTheta (bridgeTheta (bridgeTheta (bridgeEh * u ^ 2))) =
      -72 * X ^ 2 * u ^ 2 + (-36 * X ^ 2) * (2 * u * V) + 2 * ((-36 * X ^ 2) * (2 * u * V) +
        (-18 * X ^ 2) * (2 * V * V + 2 * u * W)) + (-18 * X ^ 2) * (2 * V * V + 2 * u * W) +
        bridgeEh * (2 * W * V + 2 * V * W + 2 * V * W + 2 * u * Wt) := by
    rw [h2]
    simp only [bridge_theta_add, bridge_theta_mul, hE, hE2, hE3, bridge_theta_pow,
      bridge_theta_ofNat, ← hV, ← hW, ← hWt]
    push_cast
    ring
  rw [h3, h2, h1]
  simp only [bridgeP, bridgeEh] at hODE hODE' ⊢
  linear_combination
    (2 * (1 - 9 * X ^ 2) ^ 4 * (3 * ((1 - X) * (1 - 9 * X)) * V + (18 * X ^ 2 - 10 * X) * u)) *
      hODE + (2 * u * ((1 - X) * (1 - 9 * X)) * (1 - 9 * X ^ 2) ^ 4) * hODE'

/-- **Uniqueness for `M`**: a power series `F` with `M F = 0` and `F(0) = 0` vanishes, the
indicial polynomial of `M` being `n³`. -/
theorem bridge_M_unique {F : ℚ⟦X⟧} (hF : bridgeM F = 0) (h0 : constantCoeff F = 0) : F = 0 := by
  suffices key : ∀ m, coeff m F = 0 from PowerSeries.ext fun m ↦ by simp [key m]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [coeff_zero_eq_constantCoeff_apply] using h0
    have lt : ∀ {G : ℚ⟦X⟧}, (∀ i < m, coeff i G = 0) → ∀ i < m, coeff i (bridgeTheta G) = 0 :=
      fun hG i hi ↦ by rw [bridge_coeff_theta, hG i hi, mul_zero]
    have l0 : ∀ i < m, coeff i F = 0 := ih
    have h := congrArg (coeff m) hF
    unfold bridgeM at h
    rw [map_sub, map_sub, map_sub, bridge_coeff_mul_low (lt (lt (lt l0))),
      bridge_coeff_mul_low (lt (lt l0)), bridge_coeff_mul_low (lt l0),
      bridge_coeff_mul_low l0] at h
    simp only [bridge_coeff_theta] at h
    simp [bridgeP, bridgeEh] at h
    rcases h with h | h
    · exact absurd h hm.ne'
    · exact h

/-- **`𝒫(x(h)) = (1 - 9h²) u(h)²`**: the lattice period of the simple cubic lattice along
`x(h) = h (1 - h)(1 - 9h) / (1 - 9h²)²` is the gauged square of the Apéry-like series. Both
sides are annihilated by `M` and have constant coefficient `1`. -/
theorem bridge_period_pull :
    PowerSeries.subst bridgeXh latticePeriodP = bridgeEh * latticePeriodU ^ 2 := by
  have hx0 : constantCoeff bridgeXh = 0 := bridge_xh_constantCoeff
  have hlin : bridgeM (PowerSeries.subst bridgeXh latticePeriodP -
        bridgeEh * latticePeriodU ^ 2) =
      bridgeM (PowerSeries.subst bridgeXh latticePeriodP) -
        bridgeM (bridgeEh * latticePeriodU ^ 2) := by
    simp only [bridgeM, bridge_theta_sub]
    ring
  have hc : constantCoeff (PowerSeries.subst bridgeXh latticePeriodP) = 1 := by
    have h := constantCoeff_subst_of_constantCoeff_zero hx0 latticePeriodP
    rw [latticePeriodP_constantCoeff] at h
    exact h
  have h := bridge_M_unique
    (F := PowerSeries.subst bridgeXh latticePeriodP - bridgeEh * latticePeriodU ^ 2)
    (by rw [hlin, bridge_period_pull_ode, bridge_symsq_ode, sub_zero]) (by
      rw [map_sub, hc, map_mul, map_pow, bridge_Eh_constantCoeff, latticePeriodU_constantCoeff]
      norm_num)
  exact sub_eq_zero.1 h

end Ising3D
