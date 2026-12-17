/- Reading edition
Combines growth estimates for submodule powers, box criteria and intermediate field
hypotheses to establish the uniform bound required for transcendence degree descent.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.B.BoxBoundsAndTranscendenceDescent
set_option autoImplicit false

namespace UniformPoints2.BoxDescent.W
open UniformBounds2 UniformPoints2.W Submodule
theorem computable_bound_of_box_estimates (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hTaylorExpansion : UniformBounds2.TaylorExpansionProperties) (polynomialGrowth_proof : UniformBounds2.PowerDimensionGrowth) (zeta_zeros_proof : UniformBounds2.ZetaTheory) (ord : UniformBounds2.VanishingOrderBounds) (hVanishingDescent : UniformBounds2.HighOrderVanishingDescent) (vanishing_series_generate_ideal_proof : UniformBounds2.VanishingSeriesGenerateIdeal) (cn : UniformBounds2.FilteredOrderCountingBound) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (sum_option_split : UniformBounds2.BoxStabilityProperties) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties)
    (tow : UniformBounds2.box_gives_logT_and_growth) : UniformPoints2.W.computableLevelFromGrowth := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * GeneralTypeDescentAndProducts.growthConstant n))) := ⟨_, fun _ => rfl⟩
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), fun n m => ?_, ?_⟩
  · have k : Control 7 10 (n + m) (n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n) :=
      .mul (.mul (.branchSelector .pairSub) (.mul .discriminant_estimates_le_bound (.pow .discriminant_estimates_le_bound .pairSub))) (.pow (.succ_of_scale_by_q (.mul (.mul .discriminant_estimates_le_bound (.pow .discriminant_estimates_le_bound .pairSub)) .discriminant_estimates_le_bound)) .pairSub)
    have b : Control 7 20 (n + m) (a n) := by
      rw [ha, GeneralTypeDescentAndProducts.growthConstant]
      exact .add .discriminant_estimates_le_bound (.mul .discriminant_estimates_le_bound (.mul (.pow .discriminant_estimates_le_bound .pairSub) (.mul (.mul .discriminant_estimates_le_bound .pairSub) (.mul .discriminant_estimates_le_bound k.mono))))
    exact Control.mono (j := 30) (.pow (.add (.succ_of_scale_by_q (.mul .discriminant_estimates_le_bound b.mono)) (.add (.succ_of_scale_by_q (.mul (.mul (.succ_of_scale_by_q (.mul .discriminant_estimates_le_bound b.mono)) .pairSub) .pairSub)) b.mono)) (.succ_of_scale_by_q .pairSub))
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ hfSpec g gt cd μ hMuSpec w b hBSpec l r
  obtain ⟨i, i0, ne, -⟩ := (derivation_space_properties_proof k K fg σ z D f 0).2.2.2.2.2 gt
  exact exists_bounded_level_of_trdeg_lt sub sum_option_split derivation_space_properties_proof tow (box_descent_bound hDualDerivations hTaylorExpansion polynomialGrowth_proof zeta_zeros_proof ord hVanishingDescent vanishing_series_generate_ideal_proof cn n) (ha n) m0 h (n + 1) k k K σ z D hfSpec f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ hMuSpec ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ hMuSpec, (sum_option_split k k K _ i).1 ne⟩
    ⟨w, b, hBSpec, l, by rwa [growthRate, span_eq]⟩
end UniformPoints2.BoxDescent.W
