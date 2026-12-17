/- Reading edition
Combines several previously stated analytic, valuation and Galois hypotheses to derive the
embedded relation statement from the corresponding dot implication statement.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.A.AlgebraicExtensionJacobianComparison
set_option autoImplicit false

noncomputable section
namespace UniformBounds2.AlgebraicExtensionComparison
open IntermediateField BoundContext DerivationHeights.Frame2.J Set

theorem generalType_criterion_of_inputs (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (eta : UniformBounds2.derivationPreservationEtaleAdjoin) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) (norm2 : UniformBounds2.GaloisEquivThetaRatios) : UniformBounds2.GeneralTypeOfHeightBounds := by
  intro k K L _ _ _ _ _ _ _ _ σ ι κ _ _ _ _ z D x M w g coordForm hHorizontal al M0 hRegular hw hg
  have charZeroK : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hTowerTop : FinitelyGeneratedExtension k K := fg_of_algebraic_tower_fg x coordForm.fg
  obtain ⟨z₀, b₀⟩ := exists_transcendenceBasis2 K coordForm.tb
  obtain ⟨D₀, f₀, -⟩ := (hDualDerivations k K hTowerTop σ z₀ b₀).1
  have c0 : map_log_jacobian_det D (algebraMap K L ∘ z₀) ≠ 0 := ((hDualDerivations k L coordForm.fg σ _ (up b₀)).2 z D coordForm).1
  obtain ⟨e, e0, N, hNSpec, hN⟩ := norm2 K L al _ (div_ne_zero hRegular (pow_ne_zero M c0))
  refine (hundred_le_lam k K hTowerTop σ z₀ D₀ f₀ κ x).2 hHorizontal (M * e) (mul_pos M0 e0) N hNSpec fun pt hPt => ?_
  obtain ⟨h, h0, h1, h2⟩ := top L pt x
  rcases hJacobianOrBasis k K hTowerTop σ z₀ D₀ f₀ pt hPt with a | ⟨u, i, hUnit22, un⟩
  · obtain ⟨b, hb⟩ := pt.valuation_surjective (max 1 (pt.valuation N * ht x pt))
    obtain ⟨u, u1, hUBound⟩ := a b
    exact ⟨u, u1, one2 (mul_pos M0 e0) (le_max_left _ _) (hb.ge.trans hUBound)⟩
  have key : ∀ O : ValuationSubring L, O.comap (algebraMap K L) = pt →
      O.valuation (g / map_log_jacobian_det D (algebraMap K L ∘ z₀) ^ M) ≤ O.valuation (algebraMap K L (map_log_jacobian_det D₀ u ^ M / h)) := fun O o => by
    have hCoordWeight : IsValuationAdaptedBasis k O (algebraMap K L ∘ u) i := ⟨up hUnit22.1, valuation_algebraMap_lt_one2 o hUnit22.2.1, fun P p0 p1 => valuation_aeval_eq_one_extend o (hUnit22.2.2 P p0 p1)⟩
    obtain ⟨localWitness, -, -, -, hFifth, -⟩ := hAdaptedBasisProps k L coordForm.fg σ O _ i hCoordWeight
    obtain ⟨y, hYMem, hy⟩ := hg O localWitness
    obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := hDualDerivations k L coordForm.fg σ _ hCoordWeight.1
    obtain ⟨D₁, f₁, -⟩ := (hDualDerivations k K hTowerTop σ u hUnit22.1).1
    rw [(ch z D coordForm).2 D₂ f₂ y, jacobian_algebraMap_chain_rule b₀ f₀.dual D u, map_mul, map_mul] at hy
    rw [map_div₀, map_div₀, map_div₀, map_pow, map_pow, map_pow]
    refine div_pow_le_of_le_prod hy (fun l => ?_) (h2 O) ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h0)) ((Valuation.ne_zero_iff _).2 c0)
    by_cases c : ∀ i, algebraMap K L (w l i) ∈ O
    · obtain ⟨θ, χ, t, hThetaSpec⟩ := hw l
      refine (jacobian_val_le_of_perm_bound y fun τ => Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 ?_).trans (le_max_left _ _)
      obtain ⟨δ₂, r₂⟩ := exists_int_derivation_restrict (D₂ (τ b))
      obtain ⟨δ₁, r₁⟩ := exists_int_derivation_restrict (D₁ (τ b))
      have k₁ := shiftDerivation k K hTowerTop σ pt u i δ₁ hUnit22 un fun a m _ => by
        rw [r₁]
        exact derivation_mem_of_mem f₁.dual pt _ a m
      rw [← r₂]
      refine eta K L O θ χ δ₂ (hThetaSpec O localWitness.2 c) ?_ (y b) (t.ge trivial) (hYMem b)
      rintro _ ⟨a, rfl⟩ m
      rw [r₂, upper_companion hUnit22.1 f₁.dual D₂ f₂.dual, ← r₁]
      exact (mem_hom_iff_intertwines o).2 (k₁ a trivial ((mem_hom_iff_intertwines o).1 m))
    · exact valuation_le_max_maxValuation o un.2.2 c ((hFifth D₂ f₂ y).2 hYMem)
  have fin := hN pt _ key
  rw [map_div₀, map_pow, h1] at fin
  exact ⟨u, (hAdaptedBasisProps k K hTowerTop σ pt u i hUnit22).2.1, le_inv_mul_pow_of_le_div_pow e0 (le_max_left _ _) fin⟩

end UniformBounds2.AlgebraicExtensionComparison
