/- Reading edition
Shows every admissible subspace at a point is realised as the translated image of a
smaller datum under a rational intertwining matrix of full rank.
-/

import P.SpecialSubvarieties.H.HBranchStatementInterfaces
import P.SpecialSubvarieties.D.DerivedSubspacesOfLieSlices

set_option autoImplicit false
namespace ShimuraComponentBounds.SubdomainRealization
open Matrix PureShimura2 PureShimura2.L PureShimura2.Lie PureShimura2.LT PureShimura2.LT.A

theorem subdomain_realization_holds : H.SubdatumRealization := fun D U y h => by
  obtain ⟨m, L', φ, ψ, hm, -, mU, hModelEq, hChartAux, hChartCoords, -⟩ := exists_sub_lattice_model (E := ⊥) (degreeBlock_isLieSub (compatible_derived h).2.1)
  have inj : Function.Injective (intToComplex φ).mulVec := Function.LeftInverse.injective hModelEq
  have q : realMatrix (φ.map (Int.cast : ℤ → ℚ)) = graphPoint φ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ir : Function.Injective (graphPoint φ).mulVec := fun x y e => ofReal_injective2 (inj ((real_cast_int_matrix_mulVec φ x).symm.trans ((congrArg permutationTags e).trans (real_cast_int_matrix_mulVec φ y))))
  have hr : ∀ x, graphPoint φ * ad L' ℝ x = ad D.L ℝ (graphPoint φ *ᵥ x) * graphPoint φ := fun x => ext_iff_mulVec.2 fun y => ofReal_injective2 (by
    simp only [← mulVec_mulVec, ofReal_ad_mulVec, real_cast_int_matrix_mulVec, hm])
  have hMemRange : ∀ x, x ∈ project2 (D.shiftDerivation U) ↔ ∃ u, graphPoint φ *ᵥ u = x := fun x => ⟨fun a => (real_ceiling_bound ((hChartCoords powAct _).trans (congrArg ψ (conjMap_ofReal x)))).imp fun y e =>
    ofReal_injective2 (by rw [real_cast_int_matrix_mulVec, e, hChartAux _ (ofReal_mem_rationalSpan_iff.2 a)]), fun ⟨y, e⟩ => ofReal_mem_rationalSpan_iff.1 (by rw [← e, real_cast_int_matrix_mulVec]; exact mU _)⟩
  have l := realSpan_le_realSpan_iff.2 (shiftDerivation_le h)
  obtain ⟨b, i, j⟩ := exists_derived_decomposition h h.2.2
  obtain ⟨J', rfl⟩ := (hMemRange b).1 i
  obtain ⟨p, e⟩ := affine_slice_eq (J' := J') h.1 ir hr (ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, ad_mul_vec_antisymm, mem_realSpan_centralizer_iff.1 (realSpan_inf.le j).2 _ (l ((hMemRange _).2 ⟨v, rfl⟩)), neg_zero, zero_mulVec])
    (fun x a => ir ((eq_zero_of_ad_kills_derived h ((hMemRange _).2 ⟨x, rfl⟩) fun w c => by
      obtain ⟨w, rfl⟩ := (hMemRange w).1 c
      rw [mulVec_mulVec, ← hr, a, Matrix.mul_zero, zero_mulVec]).trans (mulVec_zero _).symm)) hMemRange l h.2.2 ad_mem_reduceInteger_shift
  have t : project2 (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) = project2 (D.shiftDerivation U) := by
    rw [← Submodule.map_top, map_real_span_mem, q]
    exact Submodule.ext fun x => ⟨fun ⟨u, _, e⟩ => (hMemRange x).2 ⟨u, e⟩, fun a => ((hMemRange x).1 a).imp fun u e => ⟨mem_realSpan_top, e⟩⟩
  refine ⟨⟨m, L', J', p⟩, φ.map Int.cast, (LinearMap.finrank_range_of_inj (f := (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) fun x y e => ratCast_matrix_injective (inj
    ((rat_cast_int_matrix_mulVec φ x).symm.trans ((congrArg ratVecToComplex e).trans (rat_cast_int_matrix_mulVec φ y))))).trans (Module.finrank_fin_fun ℚ), fun x => ext_iff_mulVec.2 fun y =>
      ratCast_matrix_injective (by simp only [← mulVec_mulVec, rat_cast_ad_mulVec, rat_cast_int_matrix_mulVec φ, hm]), le_antisymm (realSpan_le_realSpan_iff.1 t.le) (realSpan_le_realSpan_iff.1 t.ge), ?_, ?_⟩ <;> rw [q]
  exacts [j, e]
end ShimuraComponentBounds.SubdomainRealization
