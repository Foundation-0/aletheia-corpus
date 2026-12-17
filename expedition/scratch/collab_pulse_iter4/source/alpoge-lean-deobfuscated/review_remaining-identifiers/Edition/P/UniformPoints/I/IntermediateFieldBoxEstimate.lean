/- Reading edition
Combines auxiliary bounds to construct a nontrivial intermediate field and powers of a
subspace satisfying a box condition with an explicit exponential estimate.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.AdditionalResults.P.PowerSeriesBoxBoundAssembly
import P.UniformPoints.A.AlgebraicBaseChangeAndDimension
set_option autoImplicit false

namespace UniformPoints2.IntermediateFieldBounds.C
open IntermediateField UniformBounds2 UniformBounds2.GeneralTypeDescentAndProducts
theorem exists_intermediate_field_box_bound (hRelativePowerGrowth : UniformPoints2.C.RelativeGrowthOfPowerBounds) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hTaylorExpansion : UniformBounds2.TaylorExpansionProperties) (polynomialGrowth_proof : UniformBounds2.PowerDimensionGrowth) (zeta_zeros_proof : UniformBounds2.ZetaTheory) (ord : UniformBounds2.VanishingOrderBounds) (hVanishingDescent : UniformBounds2.HighOrderVanishingDescent) (vanishing_series_generate_ideal_proof : UniformBounds2.VanishingSeriesGenerateIdeal) (cn : UniformBounds2.FilteredOrderCountingBound) : UniformPoints2.C.IntermediateFieldBoxExtraction := by
  intro k K _ _ _ _ f hAlgClosedIn n hnSpec n0 U fU hUSpec
  obtain ⟨n', t, ht, e⟩ := exists_transcendenceBasis_fin2 f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans hnSpec)
  obtain ⟨D, hD, -⟩ := (hDualDerivations k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (hTaylorExpansion.1 k K f _ t D hD).1
  have hb := eq_zero_of_zsmul_eq_zero fU hUSpec fun a => (ht.isEmpty_iff_isAlgebraic.2 a).false ⟨0, n0⟩
  have hUNeBot : U ≠ ⊥ := fun z => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  obtain ⟨j, hj, a, ha, cp, hs⟩ := (ord k K hAlgClosedIn _ t D τ _ ty fU).2.2 1 one_pos (2 ^ n') (by positivity) ((ord k K hAlgClosedIn _ t D τ U ty fU).1 1 ((one_pow _).trans_lt hb))
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos one_pos hj).trans_le ha)
  obtain ⟨F, hFSpec, hFBound, hF⟩ := hVanishingDescent k K hAlgClosedIn _ t D τ _ ty (fU.pow j) a a0 hs
  have hFgF : FinitelyGeneratedExtension k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.IntermediateFieldTheory.fg_of_le_of_fg le_top f))
  obtain ⟨q, t', ht', e'⟩ := exists_transcendenceBasis_fin2 hFgF
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact hFSpec (bot_unique fun x m => hAlgClosedIn x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (hDualDerivations k F hFgF _ t' ht').1
  obtain ⟨τ', ty'⟩ := (hTaylorExpansion.1 k F hFgF _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n' := ((trdeg_add_eq k F).trans hnSpec).le
  obtain ⟨j', p', N, hNSpec, l⟩ := low polynomialGrowth_proof zeta_zeros_proof vanishing_series_generate_ideal_proof cn f hAlgClosedIn ty' le_rfl (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (fU.pow j) (pow_ne_zero j hUNeBot)
    (ratios_generate_pow hUNeBot hUSpec hj) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, hFSpec, hFBound, j, hj, 2 * 2 ^ n' * a, by positivity, j', p', N, hRelativePowerGrowth k K hAlgClosedIn _ t D τ _ ty (fU.pow j) _ cp, by rwa [pow_mul], ?_⟩
  exact (mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left _ l).trans ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (factorial_pow_prod_le_two_pow n'))))
end UniformPoints2.IntermediateFieldBounds.C
