/- Reading edition
Combines field descent, tensor and power hypotheses with coordinate height comparison and
a Galois action assumption to establish the required uniform conclusion.
-/

import P.UniformPoints.L.LieDomainReductionStatements
import P.UniformPoints.D.DescentToFinitelyGeneratedCoefficients

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ReductionAndGaloisComparison.V
open UniformBounds2
open Coordinates4 (Qbar)
theorem fiber_power_bound_of_growth_bases (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (down : UniformBounds2.GeneralTypeDescends) (hBaseChange : UniformBounds2.BaseChangeProperties2) (pow : UniformBounds2.GenericCompositumExists) (cmp : UniformBounds2.HolomorphicCoordinateHeightComparison) (is_galois_of_algebraic_alg_closed : UniformBounds2.GeneralTypeSubfieldsBoundedByDescent) : UniformPoints2.V.FiberPowerBoundFromGrowthBases := by
  intro coordWeight of_lie_slices_and_uniform_bounds minimalBreakpoints en k Ω R _ _ _ _ _ _ _ _ s q d t y θ P x _ interp g tb ty top p0 e le n hn
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have := charZero_of_algebra k (AlgebraicClosure k)
  have c1 : Fintype.card (Fin q ⊕ Fin d) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have c2 : s ≤ (s + 1) ^ (s + 1) := (Nat.le_succ s).trans (Nat.le_self_pow (Nat.succ_ne_zero s) _)
  refine reduction_main (q := Qbar) (s := s) sub down hBaseChange pow cmp is_galois_of_algebraic_alg_closed (IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := AlgebraicClosure k)).toRingHom (le_add_self.trans le) ((ack_pos _ _).trans_le hn)
    (fun k₀ _ _ P₀ f tr l Ω₀ R₀ _ _ _ _ _ _ t₀ y₀ thetaBase d₀ interpBase g₀ => ?_) Ω R t y θ ⟨tb.1, ty.1, top, p0, e⟩ interp g
  have := charZero_of_algebra Qbar k₀
  have := charZero_of_algebra k₀ Ω₀
  obtain ⟨hScaledIndexLe, hTagCapacity, hIndexCardLe, hCostLeSize⟩ := d₀.vertexProduct
  obtain ⟨D, hD, -⟩ := (hDualDerivations Ω₀ R₀ hCostLeSize _ y₀ hTagCapacity).1
  obtain ⟨hPolyBounds, hTopGram, hRatioBound, hFourthPower⟩ := basis_finrank_and_height_of_relation d₀.algebraic_independent_generators d₀.top d₀.ne d₀.ev (l.trans c2)
  obtain ⟨m, m0, u, h⟩ := en k₀ ((s + 1) ^ (s + 1)) (minimalBreakpoints (of_lie_slices_and_uniform_bounds coordWeight) k₀ _ f (tr.trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos s)
    (Fintype.card_option.trans_le (Nat.succ_le_succ c1)))))) Ω₀ R₀ _ _ t₀ y₀ D hIndexCardLe hScaledIndexLe hD interpBase g₀ ⟨c1.trans c2, hPolyBounds, hTopGram, thetaBase, hRatioBound, hFourthPower⟩
  exact ⟨m, m0, (le_ack_8_of_le_ackIterate rfl u).trans hn, h⟩
end UniformPoints2.ReductionAndGaloisComparison.V
