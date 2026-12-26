/- Reading edition
Combines height, modular polynomial, theta symmetry and nonvanishing inputs to obtain
Galois descent and the second-step bound statement for theta coordinates.
-/

import P.MixedShimura.E.ExplicitReductionBoundsAssembly
import P.MixedShimura.E.ExplicitThetaHeightBoundAssembly
import P.MixedShimura.A.AssemblingBoundedGeneratorInputs
import P.MixedShimura.I.InductiveRecursionBounds
import P.MixedShimura.U.UniformSiegelReductionConstant
import P.MixedShimura.T.TraceExponentialFinalAssembly
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Siegel2 MixedShimura2.Special2 MixedShimura2.MixedArithmeticBounds
theorem galois_descent_statement_holds (E : Ext) (h0 : GlobalSections2) (h1 : HeightAxioms) (equivC : ThetaSymmetry) (nz : ThetaNonvanishing4) : TraceExponentialHeightBound := ValuationGaloisDescent.height_bound_of_nonvanishing nz E h0 h1 equivC (vector_space_bound_holds E.fr.hOneLeL4)
theorem second_step_of_inputs (E : Ext) (extInput : WeaklySpecialLatticeStatement) (hRegular18 : ProductCompatibilityStatement) (g2 : GaloisTransportUnique) (h0 : GlobalSections2) (h1 : HeightAxioms) (equivC : ThetaSymmetry) (nz : ThetaNonvanishing4) : GenusDescentStep :=
  have hCoreApply := atypical_framework_holds E hRegular18 block_diagonal_factorization_proof coordinate_embedding_properties
  second_step_of_all_inputs E g2 h0 (combined_statement_of_ext E hRegular18 (reduction_of_ext2 exists_uniform_reduction_constant E)) (bounded_generators_of_ext E symmetric_trace_basis_holds (vector_space_bound_holds E.fr.hOneLeL4) (reduction_bound_of_ext exists_uniform_reduction_constant E) (ValuationGaloisDescent.projectorTransport_of_ext E)) hCoreApply
    (bounded_product_decomposition_of_criterion extInput hRegular18 E projector_symplectic_normal_form hCoreApply) (ValuationGaloisDescent.hBranchBound E h0 h1 equivC) (Assembly7.final_height_assembly E h0 h1 symmetric_trace_basis_holds hCoreApply (galois_descent_statement_holds E h0 h1 equivC nz))
    (product_pair_bound_reduction_holds E extInput hRegular18 coordinate_embedding_properties hCoreApply)
theorem level_bound_of_height_bound (E : Ext) (h0 : GlobalSections2) (wt : WeightedTensor) (ackermannBound2 : boundedRowTransition) (hRegular18 : ProductCompatibilityStatement) (rc : ConjugatePlaceStatement) (gatherAt : MaximalThetaPlaceStatement) (d1 : SpecialUpToSmallSubStatement) (d2 : GenusDescentStep)
    {j : ℕ} (hj : j ≤ 55) (lw : ∀ g M, ZilberPink3.logT 8 g M → Lw g M)
    (cast_val_of_dvd : ∀ g M, ZilberPink3.logT 8 g M → ∀ r R, ZilberPink3.layeredSizeAtMost g r M R → LambdaSystemBound g r M (GrowthBounds.E j R)) : ZilberPink3.HeightGapAlternative := by
  intro g M lv r R hR2
  have hM : M ≤ R := (GrowthBounds.le_E 95 M).trans hR2.1
  have hR : GrowthBounds.ScaleAtLeast65536 R := le_trans (Nat.le_add_left _ g) ((GrowthBounds.le_E 8 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans hR2.2
  have la : ∀ a ≤ g, ZilberPink3.logT 8 a M := fun a ha =>
    ⟨lv.1, (Nat.factorial_dvd_factorial (GrowthBounds.E_mono 8 (Nat.add_le_add_right ha _))).trans lv.2⟩
  obtain ⟨c, hc, h⟩ := full_recursion_bound E h0 wt ackermannBound2 hRegular18 rc gatherAt d1 d2 (hR.E 55) (GrowthBounds.le_E_of_le _ ((Nat.le_add_left r g).trans hR2.2))
    (GrowthBounds.le_E_of_le _ hM) g (GrowthBounds.le_E_of_le _ hg) fun a ha => ⟨lw a M (la a ha), fun m n R₀ x y => cast_val_of_dvd a M (la a ha) r R
      ⟨hR2.1, (Nat.add_le_add_right ha r).trans hR2.2⟩ m n R₀ x ((GrowthBounds.E_mono_index hj R).trans y)⟩
  rw [GrowthBounds.E_comp] at hc h
  have b : GrowthBounds.slotDegree (198 * (g + 1)) (GrowthBounds.E (71 + 55) R) ≤ GrowthBounds.E 128 R := by
    have := GrowthBounds.ultrafilterProd (n := 2 * (g + 1)) (hR.E 126) (GrowthBounds.le_E_succ_of_Le (k := 125) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
    rwa [GrowthBounds.E_comp, ← mul_assoc] at this
  refine ⟨c, GrowthBounds.up (hc.trans b), fun A A2 R' l1 hRPrime 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  obtain ⟨B, hB, h⟩ := h A A2
  obtain ⟨r1, r2⟩ := h 𝔲 T T' k y y' hu hT hT'
  refine ⟨r1.imp_left fun w => laurent_poly_mono w (fun _ x => ⟨x, trivial⟩) le_rfl,
    r2.imp (fun w => laurent_poly_mono w (fun _ x => ⟨x.1, trivial, x.2⟩) le_rfl) fun w => subspace_point_bound_mono w (hB.trans ?_)⟩
  have x1 := b.trans (GrowthBounds.E_mono 128 l1)
  have hCeilLe := Nat.ceil_le.2 hRPrime
  have := GrowthBounds.E_mono 31 (GrowthBounds.le_E_succ_of_Le (k := 128) (hR.mono l1) ((GrowthBounds.Le.pairSub x1).add (GrowthBounds.Le.parameterCoord hCeilLe)))
  rw [GrowthBounds.E_comp] at this
  exact GrowthBounds.up this
end MixedShimura2.PointedDifferentialAlgebra
