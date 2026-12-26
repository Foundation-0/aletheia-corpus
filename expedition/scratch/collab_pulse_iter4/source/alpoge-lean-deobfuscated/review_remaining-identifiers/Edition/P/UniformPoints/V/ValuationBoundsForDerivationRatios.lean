/- Reading edition
Shows compatibility of residue values with division and derives bounds for the valuation
of m divided by Θ from height and power inequalities.
-/

import P.AdditionalResults.R.ResidueJacobianLiftingCriterion
set_option autoImplicit false

namespace UniformPoints2.DerivationRatioBounds.C
open UniformBounds2 UniformBounds2.ValuationDescent2.ForwardStep DerivationHeights.Frame2.J
theorem level_function_div {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} (lo : IsLocalHom φ) {a a' : L} {b b' : S}
    (h : LevelFunction φ a b) (h' : LevelFunction φ a' b') (n : b' ≠ 0) : LevelFunction φ (a / a') (b / b') := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨m', rfl⟩ := h'
  obtain ⟨v, e⟩ := (lo.1 _ n.isUnit).exists_right_inv
  have e1 : a / a' = a * v := by rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (congrArg Subtype.val e : a' * v = 1)]
  have e2 := congrArg φ e
  rw [map_mul, map_one] at e2
  rw [e1, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right e2, ← map_mul]
  exact ⟨mul_mem m v.2, rfl⟩
theorem curve_valuation_ratio_cases {S τ : Type} [Field S] [Fintype τ] {v : τ → S} (n : ∀ i, v i ≠ 0) (γ : τ → ℕ) (g P J : S) {θ : S} (hThetaNe13 : θ ≠ 0) (r : ℕ) :
    g / (∏ i, v i) * ∏ i, v i = g ∧ g ^ r * P / (∏ i, v i ^ γ i) * (J / ∏ i, v i) / θ * θ = g ^ r * P / (∏ i, v i ^ (γ i + 1)) * J ∧
      g / (∏ i, v i) * J = g * (J / ∏ i, v i) := by
  refine ⟨div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => n i), ?_, by ring⟩
  simp only [div_mul_cancel₀ _ hThetaNe13, pow_succ, Finset.prod_mul_distrib]
  ring
variable (conductor_bounds_of_weight_zero_quotient : localJacobianBoundProperties) {k L σ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {u : σ → L} {E : σ → Derivation k L L}
  (f : TranscendenceBasisWithDualDerivations u E) {U : ValuationSubring L} (d : IsDiscreteValuationRingOver k U) {Θ a b m : L} (hThetaNe14 : Θ ≠ 0) (hThetaMax : ∀ g, HasLogJacobianValuationBound E U 1 g 1 → U.valuation g ≤ U.valuation Θ) {n r : ℕ}
  (H : ∀ β ≠ (0 : L), U.valuation a < U.valuation β ^ n ∨ U.valuation a ≤ U.valuation β ^ n ∧ HasLogJacobianValuationBound E U 1 (b * Θ) (U.valuation β ^ r) →
    HasLogJacobianValuationBound E U 1 m (U.valuation β))
include conductor_bounds_of_weight_zero_quotient f d hThetaNe14 hThetaMax
theorem valuation_div_le_of_height_conductor_bound {β : L} (hBetaNe16 : β ≠ 0) (h : HasLogJacobianValuationBound E U 1 m (U.valuation β)) : U.valuation (m / Θ) ≤ U.valuation β := by
  have p := (Valuation.pos_iff U.valuation).2 hBetaNe16
  have := hThetaMax _ (((conductor_bounds_of_weight_zero_quotient k L f.fg σ u E f U d).2.2 _ _ _ h).2.2 β⁻¹ 1 (by rw [map_inv₀, inv_mul_cancel₀ p.ne']))
  rw [map_mul, map_inv₀, inv_mul_le_iff₀ p] at this
  rwa [map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 hThetaNe14)]
include H
theorem b1 {γ : U.ValueGroup} (hGammaNe : γ ≠ 0) (h : U.valuation a < γ ^ n) : U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have hBetaNe16 := (Valuation.ne_zero_iff _).1 hGammaNe
  exact valuation_div_le_of_height_conductor_bound conductor_bounds_of_weight_zero_quotient f d hThetaNe14 hThetaMax hBetaNe16 (H β hBetaNe16 (.inl h))
theorem b2 (hJacobianOrBasis : jacobianBoundOrAdaptedBasis) (n0 : 0 < n) {γ : U.ValueGroup} (hGammaNe : γ ≠ 0) (h : U.valuation a ≤ γ ^ n) (h' : U.valuation b ≤ γ ^ r) :
    U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have hBetaNe16 := (Valuation.ne_zero_iff _).1 hGammaNe
  obtain ⟨-, hCondLower, hCondUpper⟩ := conductor_bounds_of_weight_zero_quotient k L f.fg σ u E f U d
  by_cases c : HasLogJacobianValuationBound E U 1 Θ 1
  · exact valuation_div_le_of_height_conductor_bound conductor_bounds_of_weight_zero_quotient f d hThetaNe14 hThetaMax hBetaNe16 (H β hBetaNe16 (.inr ⟨h, (hCondUpper _ _ _ c).2.2 b _ (by rwa [mul_one])⟩))
  obtain ⟨z, i, hiSpec, un⟩ := (hJacobianOrBasis k L f.fg σ u E f U d).resolve_left fun x => c (x Θ)
  have p := (Valuation.pos_iff U.valuation).2 un.1
  have q := (Valuation.pos_iff U.valuation).2 hThetaNe14
  have t := H (β / z i) (div_ne_zero hBetaNe16 un.1) (.inl (h.trans_lt (pow_lt_pow_left₀ (by
    rw [map_div₀, lt_div_iff₀ p]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 hGammaNe) un.2.1) zero_le n0.ne')))
  rw [hCondLower z i _ _ _ hiSpec un, pow_one] at c t
  rw [one_mul, not_le] at c
  have s := un.2.2 (map_log_jacobian_det E z / Θ) (by rwa [map_div₀, div_lt_one₀ q])
  rw [map_div₀, div_le_iff₀ q] at s
  rw [map_div₀, div_le_iff₀ q]
  refine (t.trans (mul_le_mul_right s _)).trans_eq ?_
  rw [map_div₀, ← mul_assoc, div_mul_cancel₀ _ p.ne']
end UniformPoints2.DerivationRatioBounds.C
