/- Reading edition
Derives special-set statements, extension bounds and growth bounds from the combined
hypotheses and uniform theta bounds, culminating in a polynomial size bound for Lie
algebras.
-/

import P.MixedShimura.T.ThetaHeightBoundAssemblies
import P.MixedShimura.E.EffectiveSiegelBounds
import P.MixedShimura.E.ExplicitArithmeticBoundAssembly
import P.SpecialSubvarieties.L.LieAlgebraSizeHeightStatement
import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.MixedShimura.E.ExplicitReductionBoundsAssembly
import P.MixedShimura.E.ExplicitThetaHeightBoundAssembly
import P.AdditionalResults.I.IteratedBoundsForLieCongruences
import P.MixedShimura.T.ThetaFourTermRelation
import P.MixedShimura.C.CombinedHypothesisAssembly
set_option autoImplicit false
noncomputable section
namespace ZilberPink3.L
open Siegel2 MixedShimura2 MixedShimura2.MixedArithmeticBounds
theorem special_of_combined (h : CombinedHypotheses) : Special2.ThetaHeightQuadraticStatement := I.height_parallelogram_bound h.h0 h.h1 ValuationGaloisDescent.tropical_bound_exponent_le_six I.hyPolar h.nz
theorem extension_bound_of_combined (x : Ext) (h : CombinedHypotheses) : SpecialPointTorsionOrderBound :=
  have hCombinedEstimate := EffectiveSiegelBounds.effective_lift_proof ParabolicLieAlgebraBounds.integer_solution_bound_explicit
  assemble_top_statement x h.h0 h.h1 (ValuationGaloisDescent.hBranchBound x h.h0 h.h1 h.equivC) (NormalizerSizePolyBound.lattice_and_height_imply_result h.h0) (ValuationGaloisDescent.height_bound_of_nonvanishing h.nz x h.h0 h.h1 h.equivC (PointedDifferentialAlgebra.vector_space_bound_holds x.fr.hOneLeL4))
    (SymmetricPairingLemmas.hCTwoNe hCombinedEstimate) (relationSpaceConjugacy_of_ext x) (height_bound2 x) (effective_normal_form_proof ParabolicLieAlgebraBounds.integer_solution_bound_explicit x.zero_add_shift_eq_mixed_add_zero.1 x.zero_add_shift_eq_mixed_add_zero.2.1) (assemble_final_from_parts x h.h0 h.h1 (special_of_combined h) h.equivC bounded_lie_generators_exist h.pt
      (explicit_bound_of_paired_row_product (ThetaMatrixArithmetic.paired_row_product_of_base_input ThetaMatrixArithmetic.exists_galois_enclosure_with_lifts)) (assemble_theta_field_bounds h.h0 h.h1 (special_of_combined h) h.neg_one_zpow_mul_self3 h.nz h.hRelStep2 (bounded_degree_relation_exists h.h1 h.p1 h.cartanForm_map_one) h.theta_structure_properties)
      (statement_of_frame_trace x.fr GrowthBounds.lie_congruence_divisibility) (ext_implies_lift_statement x) (MixedArithmeticBoundsProof.hCOneNe x.fr.existsSubspace hCombinedEstimate))
theorem growth_bound_of_theta_bounds (go : UniformThetaBoundsAndRelations) {g M : ℕ} (l : logT 6 g M) : MixedLevelBounds g M (GrowthBounds.E 95 M) :=
  ⟨(go g M l).pure.1.1, (go g M l).low, ⟨_, _, (go g M l).good⟩,
    _, _, (go g _ (l.of_dvd2 (pow_pos l.1 2) (dvd_pow_self M two_ne_zero))).good⟩
theorem heightLieStatement_holds (x : Ext) (h : CombinedHypotheses) (go : UniformThetaBoundsAndRelations) : lieSizeHeightBound2 := by
  intro g M l r R hRange T k _ y hy
  obtain ⟨c, b, lc⟩ := extension_bound_of_combined x h g M _ (growth_bound_of_theta_bounds go (l.mono (by norm_num) le_rfl)) r R hRange.1 ((Nat.le_add_left r g).trans hRange.2)
  refine (lc T k y hy).imp fun N a => ⟨a.1, a.2.trans (pow_le_pow_right₀ ?_ (GrowthBounds.up b))⟩
  have : 0 ≤ Special2.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
theorem special_statement_of_combined (x : Ext) (h : CombinedHypotheses) (go : UniformThetaBoundsAndRelations) {g M : ℕ} (l : logT 6 g M) : Special2.LieSizeBound g M := fun r =>
  (extension_bound_of_combined x h g M _ (growth_bound_of_theta_bounds go l) r _ (Nat.le_add_right _ r) (Nat.le_add_left r _)).imp fun _ a => a.2
end ZilberPink3.L
