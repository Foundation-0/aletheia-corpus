import Ising.Shared.ModularForms.LevelSix.Calculus

/-!
# The level-six bridge: the mirror map and the pull-back along it

With `W = P u² = (1 - h)(1 - 9h) u(h)²` (`bridgeWh`), the mirror map `q(h) = h + O(h²)`
(`bridgeMirror`) is the solution of `W θ_h q = q`, and `bridgePull` is the substitution
`F ↦ F(q(h))`.

* `bridge_Wh_constantCoeff`, `bridge_Wh_inv_mul`: `W(0) = 1`, `W⁻¹ W = 1`;
* `bridge_mirror_spec`: `q(0) = 0`, `q'(0) = 1`, `W θq = q`;
  `bridge_mirror_theta`: `θq = W⁻¹ q`;
* `bridge_pull_apply`, `bridge_pull_X`, `bridge_pull_constantCoeff`, `bridge_pull_coeff_one`,
  `bridge_pull_inv`, `bridge_pull_injective`, `bridge_pull_expand`, `bridge_pull_subst`:
  elementary properties of the pull-back;
* `bridge_pull_theta`: the chain rule `W θ_h (F(q(h))) = (θF)(q(h))`;
  `bridge_pull_theta_expand`: `W θ_h (F(q(h)^d)) = d (θF)(q(h)^d)`;
* `bridge_pull_logD`: if `θF = L F` then `W θ_h F(q(h)) = L(q(h)) F(q(h))`.
-/

open PowerSeries

namespace Ising3D

/-- `W(0) = 1` for `W = (1 - h)(1 - 9h) u²`. -/
theorem bridge_Wh_constantCoeff : constantCoeff bridgeWh = 1 := by
  simp [bridgeWh, bridgeP, latticePeriodU_constantCoeff]

/-- `W⁻¹ W = 1`. -/
theorem bridge_Wh_inv_mul : bridgeWh⁻¹ * bridgeWh = 1 :=
  PowerSeries.inv_mul_cancel _ (by rw [bridge_Wh_constantCoeff]; exact one_ne_zero)

/-- `θ q = W⁻¹ q`: the mirror map has logarithmic derivative `ω = 1/W`. -/
theorem bridge_mirror_theta : bridgeTheta bridgeMirror = bridgeWh⁻¹ * bridgeMirror := by
  have hL : constantCoeff (bridgeWh⁻¹ - 1) = 0 := by
    rw [map_sub, constantCoeff_inv, bridge_Wh_constantCoeff, inv_one, map_one, sub_self]
  obtain ⟨-, hθ⟩ := bridge_logSol_spec hL
  rw [bridgeMirror, bridge_theta_mul, bridge_theta_X, hθ]
  ring

/-- The mirror map: `q(0) = 0`, `q'(0) = 1` and `W θq = q`. -/
theorem bridge_mirror_spec :
    constantCoeff bridgeMirror = 0 ∧ coeff 1 bridgeMirror = 1 ∧
      bridgeWh * bridgeTheta bridgeMirror = bridgeMirror := by
  have hL : constantCoeff (bridgeWh⁻¹ - 1) = 0 := by
    rw [map_sub, constantCoeff_inv, bridge_Wh_constantCoeff, inv_one, map_one, sub_self]
  obtain ⟨h0, -⟩ := bridge_logSol_spec hL
  refine ⟨bridge_mirror_constantCoeff, ?_, ?_⟩
  · rw [bridgeMirror, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
      coeff_zero_eq_constantCoeff_apply, h0]
  · rw [bridge_mirror_theta]
    linear_combination bridgeMirror * bridge_Wh_inv_mul

/-- The mirror map is not zero. -/
theorem bridge_mirror_ne_zero : bridgeMirror ≠ 0 := by
  intro h
  have h1 := bridge_mirror_spec.2.1
  rw [h] at h1
  simp at h1

/-- The pull-back is the substitution of the mirror map. -/
theorem bridge_pull_apply (F : ℚ⟦X⟧) : bridgePull F = PowerSeries.subst bridgeMirror F := by
  rw [bridgePull, coe_substAlgHom]

/-- The pull-back of the variable is the mirror map. -/
theorem bridge_pull_X : bridgePull X = bridgeMirror := by
  rw [bridge_pull_apply, PowerSeries.subst_X bridge_mirror_hasSubst]

/-- The pull-back preserves constant coefficients. -/
theorem bridge_pull_constantCoeff (F : ℚ⟦X⟧) :
    constantCoeff (bridgePull F) = constantCoeff F := by
  rw [bridge_pull_apply]
  exact constantCoeff_subst_of_constantCoeff_zero bridge_mirror_constantCoeff F

/-- The pull-back preserves the coefficient of `X` (as `q'(0) = 1`). -/
theorem bridge_pull_coeff_one (F : ℚ⟦X⟧) : coeff 1 (bridgePull F) = coeff 1 F := by
  have h := ramSys_coeff_subst_pow 1 le_rfl bridgeMirror bridge_mirror_constantCoeff F
  rw [pow_one, bridge_mirror_spec.2.1, pow_one, mul_one] at h
  rw [bridge_pull_apply]
  exact h

/-- The pull-back commutes with inverses of series with nonzero constant coefficient. -/
theorem bridge_pull_inv {F : ℚ⟦X⟧} (hF : constantCoeff F ≠ 0) :
    bridgePull F⁻¹ = (bridgePull F)⁻¹ :=
  bridge_map_inv hF (bridgePull : ℚ⟦X⟧ →+* ℚ⟦X⟧)

/-- The pull-back along the mirror map is injective. -/
theorem bridge_pull_injective : Function.Injective bridgePull := by
  intro F G h
  rw [bridge_pull_apply, bridge_pull_apply] at h
  exact bridge_subst_injective bridge_mirror_constantCoeff
    (by rw [bridge_mirror_spec.2.1]; exact one_ne_zero) h

/-- The pull-back of `F(X^d)` is `F(q(h)^d)`. -/
theorem bridge_pull_expand (d : ℕ) [NeZero d] (F : ℚ⟦X⟧) :
    bridgePull (bridgeExpand d F) = PowerSeries.subst (bridgeMirror ^ d) F := by
  rw [bridge_pull_apply, expand_apply,
    PowerSeries.subst_comp_subst_apply (HasSubst.X_pow (NeZero.ne d)) bridge_mirror_hasSubst,
    PowerSeries.subst_pow bridge_mirror_hasSubst, PowerSeries.subst_X bridge_mirror_hasSubst]

/-- The pull-back of a composite `F ∘ φ` (`φ(0) = 0`) is `F ∘ φ(q(h))`. -/
theorem bridge_pull_subst {φ : ℚ⟦X⟧} (hφ : constantCoeff φ = 0) (F : ℚ⟦X⟧) :
    bridgePull (PowerSeries.subst φ F) = PowerSeries.subst (bridgePull φ) F := by
  rw [bridge_pull_apply, bridge_pull_apply,
    PowerSeries.subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hφ)
      bridge_mirror_hasSubst]

/-- **Chain rule along the mirror map**: `W θ_h (F(q(h))) = (θF)(q(h))`. -/
theorem bridge_pull_theta (F : ℚ⟦X⟧) :
    bridgeWh * bridgeTheta (bridgePull F) = bridgePull (bridgeTheta F) := by
  have hch := bridge_theta_subst bridge_mirror_constantCoeff F
  rw [← bridge_pull_apply, ← bridge_pull_apply] at hch
  apply mul_left_cancel₀ bridge_mirror_ne_zero
  linear_combination bridgeWh * hch +
    bridgePull (bridgeTheta F) * bridge_mirror_spec.2.2

/-- Chain rule along `q(h)^d`: `W θ_h (F(q(h)^d)) = d (θF)(q(h)^d)`. -/
theorem bridge_pull_theta_expand (d : ℕ) [NeZero d] (F : ℚ⟦X⟧) :
    bridgeWh * bridgeTheta (bridgePull (bridgeExpand d F)) =
      (d : ℚ⟦X⟧) * bridgePull (bridgeExpand d (bridgeTheta F)) := by
  rw [bridge_pull_theta, bridge_theta_expand, map_mul, map_natCast]

/-- If `θF = L F`, then `W θ_h F(q(h)) = L(q(h)) F(q(h))`. -/
theorem bridge_pull_logD {F L : ℚ⟦X⟧} (h : bridgeLogD F L) :
    bridgeWh * bridgeTheta (bridgePull F) = bridgePull L * bridgePull F := by
  rw [bridge_pull_theta, h, map_mul]

end Ising3D
