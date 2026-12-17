/- Reading edition
Combines analytic and height estimates to derive a dimension bound and uses periodicity
hypotheses to obtain an indexed scheme stabilizer bound.
-/

import P.SpecialPoints.E.EffectiveStabilizerBoundFramework
import P.PureShimura.E.EffectiveConstantStepBounds
import P.PureShimura.C.CombinedEffectiveConstantAssembly
import P.PureShimura.E.EffectiveModularFormSpanningBound
import P.PureShimura.E.EffectiveStabilizerDescentAssembly
import P.PureShimura.M.MultiplicityEstimateAssembly

set_option autoImplicit false
namespace PureShimuraBounds2.EffectiveStabilizerBounds.C
open PureShimura2 Setup6 Auxiliary56
theorem derive_analytic_dimension_bound (aut : Siegel2.F.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (tensor2 : SubdataAndModularForms.ModelDimensionFormula) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (local_chart_from_base : HasLocalProductExpansion.LocalWeakSpecialCharts) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (S : Scheme2) : EffectiveStabilizerBounds.analyticDimensionBound S :=
    fun n R specLinear hn ⟨_, a₀, nu⟩ ⟨_, a₁, ch⟩ ⟨_, a₂, ta⟩ => by
  have r := gradedModularAlgebraAxioms_holds overflow_le_bucket_capacity
  have b : ExistsGoodChart S := derivation_package_of_inputs S overflow_le_bucket_capacity section_improvement_holds
  obtain ⟨_, p, hPSpec⟩ := AlgebraicIdempotentExists.Q.effective_spanning_bound_of_charts specLinear cn tensor2 height_bound_of_offdiag a₀ a₁ a₂ nu ch ta
  obtain ⟨_, q, cl⟩ := Auxiliary56.A.exists_bounded_constant2 specLinear cn height_bound_of_offdiag r b hn
  have t : 2 * n ≤ A 1 R := segmentProfile specLinear (constantLift specLinear (by decide)) hn
  exact flipFirstBlock (Auxiliary56.A.exists_combined_constant (hundred_le_lam (j := 12) specLinear) Auxiliary56.A.integrality_holds2 (height_estimate_holds E.SmallIntegralKernel.small_integral_kernel_rank_bound Auxiliary56.A.exists_galois_basis) box_stability_holds (vanishing_order_bound_holds Auxiliary56.A.exists_galois_basis vanishing_degree_reduction_statement) r b
    vanishing_axioms_hold (order_ideal_axioms_hold S) (Auxiliary56.A.span_bounded_elements_eq_top aut cn height_bound_of_offdiag r b) (C₂ := 2 * n + 8) (standardProductBasis hn) (up (ad specLinear t (constantLift specLinear (by decide)))) (up q) (up t) p
    (fun e => Auxiliary56.A.bound_step_of_torsion Auxiliary56.A.fin (Auxiliary56.A.finite_rank_holds Auxiliary56.A.exists_galois_basis Auxiliary56.A.fin (G.integrality_statement_of_algebraic_closure H.hSqrtPos)) (coefficient_bound_step e)) (fun _ _ => by omega) cl
    (Auxiliary56.A.absolute_bound_double conditional_small_point_count_holds r b vanishing_axioms_hold (order_ideal_axioms_hold S) (Auxiliary56.A.jacobian_det_ne_zero_of_relations local_chart_from_base height_bound_of_offdiag overflow_le_bucket_capacity energyBounds r) n) hPSpec)
theorem derive_indexed_scheme_bound (pf : AlgebraicIdempotentExists.ValuationDecayExponentBound) (hSmul3 : AlgebraicIdempotentExists.AdaptedPointTransferByGaloisCompatibility) (continuous_automorphy_det : AlgebraicIdempotentExists.ConjugateModularFormTransfer) (integral_homogeneous_descent_of_fin : AlgebraicIdempotentExists.integralHomogeneousDescent) (sigma_equivariant : AlgebraicIdempotentExists.transferAcrossDomain) (pl : AlgebraicIdempotentExists.FaithfulEmbeddingsFromColumns) (S : Scheme2) : EffectiveStabilizerBounds.indexedSchemeStabilizerBound S :=
    fun D n R cr specLinear hn ⟨_, a₁, hFirstSpec⟩ ⟨_, a₂, hSecondSpec⟩ ⟨_, a₃, hk⟩ =>
  have t : ∀ {j}, 2 ≤ A j R := constantLift specLinear (by decide)
  flipFirstBlock (AlgebraicIdempotentExists.Q.effective_witness_of_descent_and_aux (hundred_le_lam (j := 4) specLinear) S X.isogeny_conjugation_holds vanishing_axioms_hold pl AlgebraicIdempotentExists.Q.weightLevelSet W.BoundedIntegralClosure.bounded_integrality_closure cr (standardProductBasis hn) (standardProductBasis a₁) (standardProductBasis a₂)
    (ad specLinear (ad specLinear (segmentProfile specLinear t (scale2 specLinear (standardProductBasis hn) t)) (segmentProfile specLinear t (standardProductBasis a₃))) (constantLift specLinear (by decide))) hFirstSpec hSecondSpec
    (AlgebraicIdempotentExists.Q.effective_descent_of_stabilizer S pf hSmul3 continuous_automorphy_det integral_homogeneous_descent_of_fin AlgebraicIdempotentExists.Q.weightLevelSet sigma_equivariant hk))
end PureShimuraBounds2.EffectiveStabilizerBounds.C
