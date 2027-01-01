import Ising.Shared.ModularForms.LevelSix.Calculus

/-!
# The level-six bridge: the even part of the lattice return product

The lattice return product `Φ` of the simple cubic lattice is even, `Φ(t) = Φ₁(t²)`, and its
defining equation `t Φ' = -(∑_{m ≥ 1} u_m t^m) Φ` becomes an equation for `Φ₁` in terms of the
lattice period `𝒫 = ∑ u_{2n} xⁿ` (`latticePeriodP`).

* `bridge_expand_injective`: `F ↦ F(X^d)` is injective;
* `bridge_phi_even`: `Φ = Φ₁(X²)`;
* `bridge_phiEven_constantCoeff`: `Φ₁(0) = 1`;
* `bridge_return_series`: `(𝒫 - 1)(t²) = ∑_{m ≥ 1} u_m t^m`;
* `bridge_phi_theta`: `θΦ = -(𝒫 - 1)(t²) Φ`;
* `bridge_phiEven_theta`: `2 θΦ₁ = -(𝒫 - 1) Φ₁`.
-/

open PowerSeries

namespace Ising3D

/-- The substitution `F ↦ F(X^d)`, `d ≥ 1`, is injective. -/
theorem bridge_expand_injective {R : Type*} [CommRing R] (d : ℕ) [NeZero d] :
    Function.Injective (bridgeExpand d : R⟦X⟧ → R⟦X⟧) := by
  intro F G h
  ext n
  have h' := congrArg (coeff (d * n)) h
  rwa [coeff_expand_mul, coeff_expand_mul] at h'

/-- **The lattice return product is even**: `Φ = Φ₁(X²)`. -/
theorem bridge_phi_even : bridgePhi = bridgeExpand 2 bridgePhiEven := by
  ext n
  rw [bridgePhi, coeff_map, coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left k two_pos, bridgePhiEven, coeff_mk]
    rfl
  · rw [cubicPhi_coeff_odd (Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 h)), map_zero]

/-- `Φ₁(0) = 1`. -/
theorem bridge_phiEven_constantCoeff : constantCoeff bridgePhiEven = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, bridgePhiEven, coeff_mk, mul_zero,
    coeff_zero_eq_constantCoeff_apply, cubicPhi_constantCoeff, Int.cast_one]

/-- The return series in terms of the lattice period: `(𝒫 - 1)(t²) = ∑_{m ≥ 1} u_m t^m`. -/
theorem bridge_return_series :
    bridgeExpand 2 (latticePeriodP - 1) = cubicReturnSeries ℚ := by
  ext m
  rw [coeff_expand, cubicReturnSeries_coeff]
  split_ifs with h h0 h0
  · subst h0
    simp [latticePeriodP_constantCoeff]
  · obtain ⟨k, rfl⟩ := h
    have hk : k ≠ 0 := fun hk ↦ h0 (by rw [hk])
    rw [Nat.mul_div_cancel_left k two_pos, map_sub, latticePeriodP_coeff_return, coeff_one]
    simp only [hk, ↓reduceIte, sub_zero]
  · exact absurd (h0 ▸ dvd_zero 2) h
  · rw [cubicReturn_odd (Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 h)), Nat.cast_zero]

/-- The defining equation of the lattice return product over `ℚ`:
`θΦ = -(𝒫 - 1)(t²) Φ`. -/
theorem bridge_phi_theta :
    bridgeTheta bridgePhi = -bridgeExpand 2 (latticePeriodP - 1) * bridgePhi := by
  rw [bridge_return_series, bridgePhi, cubicPhi_map]
  exact cubicPhiRat_derivative

/-- **The even part of the lattice return product**: `2 θΦ₁ = -(𝒫 - 1) Φ₁`. -/
theorem bridge_phiEven_theta :
    2 * bridgeTheta bridgePhiEven = -(latticePeriodP - 1) * bridgePhiEven := by
  apply bridge_expand_injective 2
  have h := bridge_phi_theta
  rw [bridge_phi_even, bridge_theta_expand] at h
  rw [map_mul, map_mul, map_neg, map_ofNat]
  exact_mod_cast h

end Ising3D
