import Ising.Shared.ModularForms.LevelSix.Mirror
import Ising.Shared.ModularForms.LevelSix.Candidates

/-!
# The level-six bridge: the Eisenstein series along the mirror map

For `d = 1, 2, 3, 6` the Eisenstein series `E₂(q^d)`, `E₄(q^d)`, `E₆(q^d)`, evaluated at the
mirror map `q = q(h)`, are explicit polynomials in `h`, `u = latticePeriodU` and `θu`:
`E₂(q^d) = (12/d) P u θu + α_d u²`, `E₄(q^d) = β_d u⁴`, `E₆(q^d) = γ_d u⁶`.
The proof is the uniqueness theorem `ramSys_eq_subst` for the pulled-back `d`-scaled Ramanujan
system, applied to the candidates of `IsingNonDFinite.BridgeCandidates`.

* `bridge_ramSys_convert`: from the multiplied form `c W θY = d R` to `θY = W⁻¹ (d/c) R`;
* `bridge_eis_subst`: the identification, as `E_k.subst (q(h)^d)`;
* `bridge_eis_pull`, `bridge_eis_pull_one`: the same for `bridgePull (bridgeExpand d E_k)`;
* `bridge_eis_pull_E2_comb`: `E₂(q) - 2E₂(q²) - 3E₂(q³) + 6E₂(q⁶) ↦ 2 (1 - 18h + 9h²) u²`;
* `bridge_eis_pull_E4_comb`: `E₄(q) - 4E₄(q²) + 9E₄(q³) - 36E₄(q⁶) ↦ -30 A u⁴`.
-/

open PowerSeries

namespace Ising3D

/-- From the multiplied form of an equation of the pulled-back Ramanujan system to the form
with `ω = W⁻¹`: if `c W θY = d R` with `c ≠ 0`, then `θY = W⁻¹ (d/c) R`. -/
theorem bridge_ramSys_convert {W Y R : ℚ⟦X⟧} (hW : W⁻¹ * W = 1) (d : ℕ) {c : ℚ} (hc : c ≠ 0)
    (h : C c * W * bridgeTheta Y = (d : ℚ⟦X⟧) * R) :
    X * derivative Y = W⁻¹ * C ((d : ℚ) / c) * R := by
  have hc' : (C c⁻¹ : ℚ⟦X⟧) * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hC : (C ((d : ℚ) / c) : ℚ⟦X⟧) = (d : ℚ⟦X⟧) * C c⁻¹ := by
    rw [div_eq_mul_inv, map_mul, map_natCast]
  rw [hC]
  change bridgeTheta Y = _
  linear_combination (W⁻¹ * C c⁻¹) * h - bridgeTheta Y * hW -
    (bridgeTheta Y * W⁻¹ * W) * hc'

/-- **`E₂(q^d)`, `E₄(q^d)`, `E₆(q^d)` along the mirror map** (`d = 1, 2, 3, 6`):
`E₂(q(h)^d) = (12/d) P u θu + α_d u²`, `E₄(q(h)^d) = β_d u⁴`, `E₆(q(h)^d) = γ_d u⁶`. -/
theorem bridge_eis_subst (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6) :
    ramSysE2.subst (bridgeMirror ^ d) = bridgeZ2 d ∧
      ramSysE4.subst (bridgeMirror ^ d) = bridgeBeta d * latticePeriodU ^ 4 ∧
      ramSysE6.subst (bridgeMirror ^ d) = bridgeGamma d * latticePeriodU ^ 6 := by
  have hd0 : 1 ≤ d := by rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨z2, z4, z6, zd⟩ := bridge_cand_low d hd
  obtain ⟨s1, s2, s3⟩ := bridge_cand_sys d hd
  rw [← map_ofNat (C (R := ℚ)) 12] at s1
  rw [← map_ofNat (C (R := ℚ)) 3] at s2
  rw [← map_ofNat (C (R := ℚ)) 2] at s3
  have hω : constantCoeff bridgeWh⁻¹ = 1 := by
    rw [constantCoeff_inv, bridge_Wh_constantCoeff, inv_one]
  have key := ramSys_eq_subst d hd0 bridgeMirror bridgeWh⁻¹ bridge_mirror_constantCoeff hω
    bridge_mirror_theta (bridgeZ2 d) (bridgeBeta d * latticePeriodU ^ 4)
    (bridgeGamma d * latticePeriodU ^ 6) ⟨z2, z4, z6⟩
    (bridge_ramSys_convert bridge_Wh_inv_mul d (by norm_num) s1)
    (bridge_ramSys_convert bridge_Wh_inv_mul d (by norm_num) s2)
    (bridge_ramSys_convert bridge_Wh_inv_mul d (by norm_num) s3)
    (by rw [zd, bridge_mirror_spec.2.1, one_pow, mul_one])
  exact ⟨key.1.symm, key.2.1.symm, key.2.2.symm⟩

/-- **The Eisenstein series pulled back along the mirror map** (`d = 1, 2, 3, 6`):
`E₂(q^d) ↦ (12/d) P u θu + α_d u²`, `E₄(q^d) ↦ β_d u⁴`, `E₆(q^d) ↦ γ_d u⁶`. -/
theorem bridge_eis_pull (d : ℕ) [NeZero d] (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6) :
    bridgePull (bridgeExpand d ramSysE2) = bridgeZ2 d ∧
      bridgePull (bridgeExpand d ramSysE4) = bridgeBeta d * latticePeriodU ^ 4 ∧
      bridgePull (bridgeExpand d ramSysE6) = bridgeGamma d * latticePeriodU ^ 6 := by
  rw [bridge_pull_expand, bridge_pull_expand, bridge_pull_expand]
  exact bridge_eis_subst d hd

/-- The Eisenstein series `E₂`, `E₄`, `E₆` themselves pulled back along the mirror map:
`E₂ ↦ 12 P u θu + α₁ u²`, `E₄ ↦ β₁ u⁴`, `E₆ ↦ γ₁ u⁶`. -/
theorem bridge_eis_pull_one :
    bridgePull ramSysE2 = bridgeZ2 1 ∧
      bridgePull ramSysE4 = bridgeBeta 1 * latticePeriodU ^ 4 ∧
      bridgePull ramSysE6 = bridgeGamma 1 * latticePeriodU ^ 6 := by
  have h := bridge_eis_subst 1 (Or.inl rfl)
  rw [pow_one] at h
  rw [bridge_pull_apply, bridge_pull_apply, bridge_pull_apply]
  exact h

/-- **The weight-two combination**: along the mirror map,
`E₂(q) - 2E₂(q²) - 3E₂(q³) + 6E₂(q⁶) = 2 (1 - 18h + 9h²) u²`
(the terms `P u θu` cancel, and `α₁ - 2α₂ - 3α₃ + 6α₆ = 2 (1 - 18h + 9h²)`). -/
theorem bridge_eis_pull_E2_comb :
    bridgePull (ramSysE2 - 2 * bridgeExpand 2 ramSysE2 - 3 * bridgeExpand 3 ramSysE2 +
        6 * bridgeExpand 6 ramSysE2) =
      2 * (1 - 18 * X + 9 * X ^ 2) * latticePeriodU ^ 2 := by
  have c1 : (C ((12 : ℚ) / ((1 : ℕ) : ℚ)) : ℚ⟦X⟧) = 12 := by
    rw [← map_ofNat (C (R := ℚ)) 12]; congr 1; norm_num
  have c2 : (C ((12 : ℚ) / ((2 : ℕ) : ℚ)) : ℚ⟦X⟧) = 6 := by
    rw [← map_ofNat (C (R := ℚ)) 6]; congr 1; norm_num
  have c3 : (C ((12 : ℚ) / ((3 : ℕ) : ℚ)) : ℚ⟦X⟧) = 4 := by
    rw [← map_ofNat (C (R := ℚ)) 4]; congr 1; norm_num
  have c6 : (C ((12 : ℚ) / ((6 : ℕ) : ℚ)) : ℚ⟦X⟧) = 2 := by
    rw [← map_ofNat (C (R := ℚ)) 2]; congr 1; norm_num
  rw [map_add, map_sub, map_sub, map_mul, map_mul, map_mul, map_ofNat, map_ofNat, map_ofNat,
    bridge_eis_pull_one.1, (bridge_eis_pull 2 (by norm_num)).1,
    (bridge_eis_pull 3 (by norm_num)).1, (bridge_eis_pull 6 (by norm_num)).1]
  simp only [bridgeZ2, bridgeAlpha, smul_eq_C_mul, c1, c2, c3, c6]
  ring

/-- **The weight-four combination**: along the mirror map,
`E₄(q) - 4E₄(q²) + 9E₄(q³) - 36E₄(q⁶) = -30 A u⁴`
(`β₁ - 4β₂ + 9β₃ - 36β₆ = -30 A`, `A = (1 - 18h + 9h²)(1 - 2h + 9h²)`). -/
theorem bridge_eis_pull_E4_comb :
    bridgePull (ramSysE4 - 4 * bridgeExpand 2 ramSysE4 + 9 * bridgeExpand 3 ramSysE4 -
        36 * bridgeExpand 6 ramSysE4) =
      -30 * bridgeAh * latticePeriodU ^ 4 := by
  rw [map_sub, map_add, map_sub, map_mul, map_mul, map_mul, map_ofNat, map_ofNat, map_ofNat,
    bridge_eis_pull_one.2.1, (bridge_eis_pull 2 (by norm_num)).2.1,
    (bridge_eis_pull 3 (by norm_num)).2.1, (bridge_eis_pull 6 (by norm_num)).2.1]
  simp only [bridgeBeta, bridgeAh]
  ring

end Ising3D
