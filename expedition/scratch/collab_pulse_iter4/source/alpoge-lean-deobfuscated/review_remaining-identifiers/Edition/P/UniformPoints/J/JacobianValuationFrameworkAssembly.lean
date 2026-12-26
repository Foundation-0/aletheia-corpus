/- Reading edition
Combines a left-base supplement, place structure, coordinate weights, a derivation basis
and valuation bounds into the Jacobian-determinant valuation framework used for later
height estimates.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.D.DerivationsOnValuationRings

set_option autoImplicit false
namespace UniformPoints2.ValuationDerivation
open UniformBounds2 BoundContext DerivationHeights.Frame2.J Set

theorem jacobian_valuation_bound_of_inputs (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (dichotomy3 : UniformBounds2.jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) (coordBounds : UniformBounds2.localJacobianBoundProperties) (local_jacobian_valuation_criterion : UniformPoints2.chartWronskianProperties) : UniformPoints2.sectionImprovementStep := by
  rintro k K _ _ _ _ fg σ _ _ z D f ι _ x O b J π m c e g w ⟨a, x1⟩ ⟨prodB, minimalActivityWeight, u, i, d, hu⟩ hBracketGen un hWeightedBound le
  obtain ⟨o, -, -, up, -⟩ := hAdaptedBasisProps k K fg σ O u i d
  obtain ⟨hDerivMem, hDerivBound, -⟩ := local_jacobian_valuation_criterion k K fg σ z D f O _ o.2 hBracketGen
  obtain ⟨g1, g2⟩ := jacobian_update_formula hDualDerivations dichotomy3 shiftDerivation coordBounds f prodB (y := fun a => x (J a) / x b) (fun j => ⟨J j, rfl⟩) hu hDerivMem hWeightedBound
  have vb : 0 < O.valuation (x b) := (Valuation.pos_iff _).2 prodB
  have l : ∀ j, O.valuation (x j) ≤ O.valuation (x b) := fun j => by
    have := (O.valuation_le_one_iff _).2 (minimalActivityWeight j)
    rwa [map_div₀, div_le_one₀ vb] at this
  have n0 : x b ^ c * w ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ prodB) (pow_ne_zero _ hDerivMem)
  have hValPos : 0 < O.valuation (x b ^ c * w ^ m) := (Valuation.pos_iff _).2 n0
  rcases lt_or_ge (O.valuation (g / (x b ^ c * w ^ m))) 1 with q | q
  · refine ⟨_, g2, ?_⟩
    have p : IsValuationUniformizer O (Function.update u i π i) := by rwa [Function.update_self]
    obtain ⟨-, D', f', ch, hDual⟩ := logJacobian_ne_zero_and_exists_derivation hDualDerivations shiftDerivation f (up π un) p
    have hDrop := drop o.2 (hDual i) un (by simpa using f'.dual i i) (N := e) (by
      rw [map_div₀, le_div_iff₀ hValPos, ← map_pow, ← map_mul, ← mul_assoc]
      exact le) q
    have wl : O.valuation w ≤ O.valuation (map_log_jacobian_det D (Function.update u i π)) := by
      simpa using ((coordBounds k K fg σ z D f O o).2.1 _ i 1 w 1 (up π un) p).1 ⟨_, hBracketGen.1, by simp [w]⟩
    rw [← Function.update_idem (a := i) π _ u, ch (Function.update _ _ _), update_transcendence_coordinate f'.dual,
      show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 1) * (w * π ^ e) by ring, map_mul, map_mul _ (_ * _), map_mul _ w, map_mul _ (map_log_jacobian_det D _), map_pow _ π]
    exact mul_le_mul' le_rfl (mul_le_mul' wl hDrop)
  · refine ⟨_, g1, ?_⟩
    rw [map_div₀, one_le_div₀ hValPos] at q
    rw [show π ^ e * x b ^ (c + 4 * Fintype.card σ) * w ^ (m + 2) = π ^ e * (x b ^ c * w ^ m) * (x b ^ (2 * Fintype.card σ) * w) ^ 2 by ring, map_mul, map_mul _ g, map_mul, map_pow]
    exact mul_le_mul' ((mul_le_of_le_one_left' (pow_le_one' un.2.1.le e)).trans q) le_rfl
end UniformPoints2.ValuationDerivation
