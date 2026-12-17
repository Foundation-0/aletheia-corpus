/- Reading edition
Shows rational vectors whose adjoint preserves a normal subspace lie in its sum with its
centralizer, and assembles a subspace transport statement from inverse matching.
-/

import P.PureShimura.S.ScalarExtensionToSequenceQuotientRing
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.UniformStatement
open Matrix PureShimura2.Datum2

theorem norm2 (overflow_le_bucket_capacity : F.SpecialLieStructure) {D : Datum2} {U : RationalSubspace D.n} {y : Vec2 D.n ℝ} (hn : D.TorsionMatrixCompatibility U y) {w : Vec2 D.n ℚ}
    (h : ∀ s ∈ U, ad D.L ℚ s *ᵥ w ∈ U) : w ∈ U ⊔ D.lieCenter U := by
  obtain ⟨N, p, k⟩ := (overflow_le_bucket_capacity D U y hn).1
  obtain ⟨d, A, _, q, e, -⟩ := exists_common_denominator_vec w w
  obtain ⟨b, b1, b2⟩ := k A
  rw [← natCast_smul_mem_iff q, ← natCast_smul_mem_iff p, ← e, ← add_sub_cancel (matrixCentralizer b) (_ • _)]
  refine Submodule.add_mem_sup b1 (L.mem_centralizer_iff2.2 fun s a => PrimeFiltrationFamily.trace_form_nondegenerate hn ?_ fun t c => ?_)
  · rw [mulVec_sub, e, mulVec_smul, mulVec_smul]
    exact sub_mem (U.smul_mem _ (U.smul_mem _ (h s a))) (hn.2.1 s a _ b1)
  rw [L.killing_ad_mulVec_left, b2 _ (hn.2.1 s a t c), neg_zero]

theorem widthFactor (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (c2 : F.hTwoLeC) (m0 : FrobeniusNorm) : ValuativeCertificate := by
  intro D T σ x' x u U U' B m ht hg hx' hUSpec ht' mono
  obtain ⟨u', w, -⟩ := (m0 D T σ x' x u m).1
  have key : ∀ a ∈ U', ∀ y ∈ hStab2 (U ⊔ D.lieCenter U), ad D.L firstCoordsSubmodule (smooth_hypersurfaces_result u *ᵥ auxWidth a) *ᵥ y ∈ hStab2 U := fun a k y l => by
    obtain ⟨_, c, δ, h, e⟩ := mono a k
    rw [w.h.ad_mulVec_eq_conj w.i, adjoint_ratEmbed, e, map_sum, Matrix.mul_sum, Matrix.sum_mul, sum_mulVec]
    refine sum_mem fun i _ => ?_
    have : ∀ N, ∃ β ∈ D.level2 3, act2 β x ∈ D.subspaceSlice U x ∧ (0 < N → sameValueAt N (u N * (δ i).1) (β.1 * u N)) := fun N => by
      rcases N.eq_zero_or_pos with rfl | p
      · exact ⟨1, one_mem _, (PrimeFiltrationFamily.arithmeticAction_one_apply x).symm ▸ hg.1, fun p => absurd p (lt_irrefl 0)⟩
      obtain ⟨_, a, v, m₁, r⟩ := hUSpec N p _ ((h i).2 x' hx')
      obtain ⟨β, b, rfl, s⟩ := (m0 D T σ x' x u m).2.1 _ (h i).1 _ v m₁
      exact ⟨β, b, a, fun _ => sameValueAt_trans (sameValueAt_mul2 (sameValueAt_symm r) congr_refl2) (s N p)⟩
    choose β b1 b2 first_index_card_le_two_pow_T using this
    have e := limMatrix_eq_of_congr first_index_card_le_two_pow_T
    rw [limMatrix_mul, limMatrix_mul, preservesLie_complexify] at e
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, map_sub, ratEmbed_one, mul_sub, mul_one, sub_mul, castMap2, e,
      mul_assoc, w.i, mul_one, ← limMatrix_const_one, ← limMatrix_sub]
    refine (hStab2 U).smul_of_tower_mem _ (mul_le' (fun a k => ?_) y l)
    rw [← limVec_const, ← limVec_mulVec]
    refine limVec_mem_baseChange fun N => ?_
    obtain ⟨s, s1, z, hzMem, e⟩ := Submodule.mem_sup.1 k
    obtain ⟨f1, f2⟩ := c2 D U x _ (b1 N) ht (hg.2 _ (b1 N) (b2 N))
    rw [show matrixCentralizer (((β N).1 - 1) *ᵥ a) = castMap2 (β N) *ᵥ matrixCentralizer a - matrixCentralizer a by
      rw [sub_mulVec, one_mulVec, castMap2, ← int_cast_mulVec_rat]; exact funext fun _ => Int.cast_sub _ _, ← e, mulVec_add, f2 z hzMem,
      add_sub_add_right_eq_sub]
    exact sub_mem (f1.le ⟨s, s1, rfl⟩) s1
  refine mapsSubspace_of_ratVectors w.c (((minLie D U' x').2 ht').2.1.ge.trans (Submodule.span_le.2 ?_ :
    _ ≤ (((hStab2 U).comap (smooth_hypersurfaces_result u).mulVecLin).restrictScalars ℚ).comap auxWidth))
  rintro _ ⟨a, k, b, l, rfl⟩
  show smooth_hypersurfaces_result u *ᵥ auxWidth _ ∈ hStab2 U
  rw [← ratEmbed_mulVec, ← adjoint_ratEmbed, w.h.monoElt]
  refine key a k _ fun φ => norm2 overflow_le_bucket_capacity ht.1 fun s c => ?_
  rw [← dual_comp_ratEmbed_mulVec, ← adjoint_ratEmbed, L.ad_mul_vec_antisymm]
  exact neg_mem (key b l _ (ratEmbed_mem_baseChange_iff.2 (Submodule.mem_sup_left c))) φ

end PureShimura2.LinearGroup.UniformStatement
