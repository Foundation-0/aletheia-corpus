/- Reading edition
Relates diagonal reflections to coordinate projections, builds rational involutions and
Galois selector projections in the bounded integral span, and combines these to establish
equation height bounds.
-/

import P.PureShimura.G.GaloisDescentForLieRepresentations
import P.PureShimura.S.SubLieAlgebraPeriodDomainReduction
import P.PureShimura.R.RationalLieLatticeTransport

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex
open PureShimura2.LieFrameReduction (IsRootOfBoundedPoly weights5 IsIntegralMatrix2 degree4 blockProjectionMatrix totalVariationDistance HasLocalProductExpansion fiberTranslationCentralizer Condition IsAdmissibleConjugator logT TrivialAnticommutant firstCoordsSubmodule EquationHeightBound)
open PureShimura2.W (reindexRat realSquareMatrix boundedIntegralGeneratorData)
open PureShimura2.SubdataAndModularForms (hMem8)
variable {D : Datum2} {J : Vec2 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : IsIntegralAutomorph → ι → ℤ}
  {𝔪 subspace3 : Submodule ℂ (weights5 ι)} {ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι} {σ τ : IsIntegralAutomorph} {x y : Vec2 D.n ℂ} {X Y K K' : weights5 ι} {U : Finset ι}
  {t : SquareMatrix D.n ℚ}

theorem twisted_apply_eq_conj (x : Vec2 D.n ℂ) : LieFrameReduction.powAct ρ K K' x = K' * ρ x * K := (mul_assoc _ _ _).symm
omit [DecidableEq ι] in
theorem integral_matrix_mul2 (a : IsIntegralMatrix2 E X) (b : IsIntegralMatrix2 E Y) : IsIntegralMatrix2 E (X * Y) := fun p q => by
  rw [mul_apply]; exact sum_mem fun k _ => mul_mem (a p k) (b k q)
theorem reflection_eq_one_sub_two_proj (U : Finset ι) : totalVariationDistance U = 1 - (blockProjectionMatrix U + blockProjectionMatrix U) := by
  rw [totalVariationDistance, blockProjectionMatrix, ← diagonal_one, diagonal_add, diagonal_sub]
  exact congrArg diagonal (funext fun p => by split_ifs <;> norm_num)
theorem commute_reflection_iff_commute_proj : totalVariationDistance U * X = X * totalVariationDistance U ↔ blockProjectionMatrix U * X = X * blockProjectionMatrix U := by
  rw [reflection_eq_one_sub_two_proj]
  exact ⟨fun a => smul_right_injective _ (two_ne_zero (α := ℂ)) (by
    simp only [two_smul]; linear_combination (norm := noncomm_ring) -a), fun a => by linear_combination (norm := noncomm_ring) -a - a⟩
theorem exists_real_imag_decomp {n : ℕ} (w : Vec2 n ℂ) : ∃ a b : Vec2 n ℝ, w = permutationTags a + I • permutationTags b ∧
    ∀ M : SquareMatrix n ℝ, M.map ofReal *ᵥ w = w → M *ᵥ a = a ∧ M *ᵥ b = b :=
  ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by simp [permutationTags, mul_comm I], fun M e =>
    ⟨funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
      funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i)⟩⟩

variable (R : IsRootOfBoundedPoly D J E h ν 𝔪 ρ)
include R
theorem augmented_cone_bounded_root (o : IsAdmissibleConjugator E h ν 𝔪 K K') : IsRootOfBoundedPoly D J E h ν 𝔪 (LieFrameReduction.powAct ρ K K') := by
  obtain ⟨i, hInvLeft, hInvRight, u⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  have j : K'ᴴ * Kᴴ = 1 := by rw [← conjTranspose_mul, i, conjTranspose_one]
  refine ⟨R.mem, fun x y => ?_, fun k => ?_, fun x => ?_, fun x a => R.inj x fun σ => ?_, fun x => ?_, fun X a => ?_, fun σ x => ?_⟩
  · rw [twisted_apply_eq_conj, twisted_apply_eq_conj, twisted_apply_eq_conj, R.lie]
    linear_combination (norm := noncomm_ring) K' * ρ y * i * ρ x * K - K' * ρ x * i * ρ y * K
  · rw [twisted_apply_eq_conj]; exact integral_matrix_mul2 (integral_matrix_mul2 hInvRight (R.partitionEntropy k)) hInvLeft
  · rw [twisted_apply_eq_conj, twisted_apply_eq_conj, conjTranspose_mul, conjTranspose_mul]
    have := R.fiberPerm x
    generalize diagonal h = H at *
    linear_combination (norm := noncomm_ring) Kᴴ * this * K - Kᴴ * (ρ x)ᴴ * K'ᴴ * u + Kᴴ * (ρ x)ᴴ * j * H * K -
      u * K' * ρ (star x) * K + Kᴴ * H * i * ρ (star x) * K
  · have := a σ
    rw [twisted_apply_eq_conj] at this
    linear_combination (norm := noncomm_ring) K * this * K' - i * ρ (σ ∘ x) * K * K' - ρ (σ ∘ x) * i
  · rw [twisted_apply_eq_conj]; exact (o.left_combined_of_linear_input _ (R.ran x)).2
  · obtain ⟨x, b, c⟩ := R.lift _ (o.left_combined_of_linear_input X a).1
    exact ⟨x, by rw [twisted_apply_eq_conj, b]; linear_combination (norm := noncomm_ring) i' * X * K' * K + X * i',
      fun σ => (c σ).imp_right fun z => by rw [twisted_apply_eq_conj, z, mul_zero, zero_mul]⟩
  · rw [twisted_apply_eq_conj, twisted_apply_eq_conj, R.third_joint_of_generation_and_bounds, mul_smul_comm, smul_mul_assoc]
    have c := o.stabilizer_proj_eq_of_cond_indep σ
    generalize degree4 (ν σ) = G at *
    congr 1
    linear_combination (norm := noncomm_ring) -(K' * ρ x * c) + K' * c * K' * ρ x * K - i' * G * K' * ρ x * K + K' * G * i * ρ x * K
theorem twisted_eigen_iff : LieFrameReduction.weightAt (ν σ) (ρ (S σ.symm x)) ↔ ρ (S σ.symm (-B D.L (permutationTags J) (B D.L (permutationTags J) x))) = ρ (S σ.symm x) := by
  rw [map_neg, map_neg, rep_bracket_J_symm R, rep_bracket_J_symm R, ← Matrix.ext_iff]
  have c : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  generalize ρ (S σ.symm x) = X, σ.symm I = z at *
  refine forall₂_congr fun p q => ?_
  simp only [degree4, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  refine ⟨fun a => (eq_or_ne (X p q) 0).elim (fun e => by simp [e]) fun e => ?_, fun a e => Int.cast_injective (α := ℂ)
    (mul_left_cancel₀ e ?_)⟩
  · have : ((ν σ q : ℂ) - ν σ p) ^ 2 = 1 := by exact_mod_cast a e
    linear_combination X p q * this - ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
  · push_cast; linear_combination a + ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
theorem twisted_eigen_of_real {v : Vec2 D.n ℝ} (a : PureShimura2.L.weightAt D.L J v) (σ : IsIntegralAutomorph) : LieFrameReduction.weightAt (ν σ) (ρ (S σ.symm (permutationTags v))) :=
  (twisted_eigen_iff R).2 (by rw [← ofReal_ad_mulVec, ← ofReal_ad_mulVec, isOdd_iff_ad_sq.1 a, complexify_neg2, neg_neg])
variable (a2 : Siegel2.F.GaloisTransitivity)
include a2
open Classical in
theorem exists_galois_selector_projection (σ : IsIntegralAutomorph) : ∃ P ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), ∀ τ v,
    ρ (S τ (permutationTags (P *ᵥ v))) = if Place2 E (σ.trans τ) (.refl ℂ) then ρ (S τ (permutationTags v)) else 0 := by
  have cm := R.mem.2.1
  obtain ⟨θ, hThetaProp, -, hSelfAdj, hBoundOne, T, T1, -⟩ := sum_product_of_injective_placement cm
  obtain ⟨ω, hOmegaProp, hOmegaEq⟩ := exists_integral_realizing R a2 hThetaProp hSelfAdj
  have ind : ∀ s : Finset IsIntegralAutomorph, ∃ P ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), ∀ τ v,
      ρ (S τ (permutationTags (P *ᵥ v))) = (∏ z ∈ s, (θ - τ (z θ)) / (τ (σ θ) - τ (z θ))) • ρ (S τ (permutationTags v)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Submodule.subset_span ⟨1, fun z => Commute.one_left _, realMatrix_one⟩, by simp⟩
    | insert z s d ih =>
      obtain ⟨P, p1, p2⟩ := ih
      refine ⟨((σ θ).re - (z θ).re)⁻¹ • (realSquareMatrix ω * P + -(z θ).re • P), Submodule.smul_mem _ _ (add_mem ((Submodule.span_le
        (p := .comap (LinearMap.mulLeft ℝ (realSquareMatrix ω)) (Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D)))).2 ?_ p1) (Submodule.smul_mem _ _ p1)), fun τ v => ?_⟩
      · rintro _ ⟨a, b, rfl⟩
        exact Submodule.subset_span ⟨ω * a, fun z => Commute.mul_left (hOmegaProp z) (b z), ratMatrixToReal_mul ω a⟩
      · rw [smul_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, complexify_smul3, complexify_add3, complexify_smul3, show permutationTags (realSquareMatrix ω *ᵥ _) = _ from realCast_reindex_mulVec ω _]
        push_cast
        rw [re_cast_galois_of_star_fixed cm σ hThetaProp hSelfAdj, re_cast_galois_of_star_fixed cm z hThetaProp hSelfAdj, galoisMap_smul, map_add, galoisMap_smul, galoisMap_ratMatrix_mulVec, map_smul, map_add, map_smul, hOmegaEq, p2,
          Finset.prod_insert d, map_inv₀, map_sub, map_neg, div_eq_mul_inv (θ - τ (z θ))]
        module
  obtain ⟨P, p1, p2⟩ := ind (T.filter fun z => z θ ≠ σ θ)
  refine ⟨P, p1, fun τ v => (p2 τ v).trans ?_⟩
  split_ifs with a
  · have e : τ (σ θ) = θ := a θ hThetaProp hSelfAdj
    rw [Finset.prod_eq_one fun z b => by
      rw [e]; exact div_self (sub_ne_zero.2 (e.symm.trans_ne (τ.injective.ne (Finset.mem_filter.1 b).2.symm))), one_smul]
  · obtain ⟨z, b, c⟩ := T1 τ.symm
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨b, fun e => a (hBoundOne _ _ (τ.eq_symm_apply.1 (e.symm.trans c)))⟩) (by simp [c]), zero_smul]
variable (l : logT E h ν 𝔪 subspace3 U)
include l
theorem exists_projection_killing_isotropic (e : ∀ x, ρ (hMem8 t *ᵥ x) = totalVariationDistance U * ρ x * totalVariationDistance U) : ∃ P ∈ Submodule.span ℝ (realSquareMatrix '' boundedIntegralGeneratorData D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (Vec2 D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp J, reindexRat t v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥ := by
  have hMem := mem_periods_of_mem_domain R.mem.1
  obtain ⟨σ, hσ⟩ := l.nd
  obtain ⟨P, p1, p2⟩ := exists_galois_selector_projection R a2 σ
  refine ⟨P, p1, fun z => (exists_rat_vector_rep_ne_zero R).elim fun v a => a ?_, ext_iff_mulVec.2 fun v => ofReal_injective2 (eq_of_galois_images_eq R fun τ => ?_), fun W w => ?_⟩
  · have := p2 σ.symm (countable_algebraicClosure_rat v)
    rw [if_pos (show Place2 E (σ.trans σ.symm) (.refl ℂ) from fun u _ _ => σ.symm_apply_apply u), z, zero_mulVec, show permutationTags (countable_algebraicClosure_rat v) = ratVecToComplex v from rfl, galois_fixes_rat_cast,
      show permutationTags 0 = (0 : Vec2 D.n ℂ) from rfl, map_zero, map_zero] at this
    exact this.symm
  · rw [← mulVec_mulVec, p2, p2]
    split_ifs <;> rfl
  obtain ⟨V, v1, v2⟩ : ∃ V : Submodule ℂ (Vec2 D.n ℂ), (∀ x ∈ W, permutationTags x ∈ V) ∧
      ∀ N : Submodule ℂ (Vec2 D.n ℂ), (∀ x ∈ W, permutationTags x ∈ N) → ∀ x ∈ V, x ∈ N := ⟨.span ℂ (permutationTags '' W), fun x a =>
    Submodule.subset_span ⟨x, a, rfl⟩, fun N a _ b => Submodule.span_le.2 (Set.image_subset_iff.2 a) b⟩
  have hSymmMem : ∀ x ∈ V, S σ.symm x ∈ HasCompatibleGaloisLift E ρ := fun x a => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2
    (mem_galoisKernelMeet_iff.2 fun τ => (em _).imp_right fun p => by
      rw [galoisMap_galoisMap, ← (w x a).1, p2, if_neg fun q => p fun u b c => (congrArg τ (σ.symm_apply_apply u)).symm.trans (q u b c)])) x a)
  have st := hσ ((V.comap (S σ)).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X a b => by
    obtain ⟨u, u1, rfl⟩ := exists_preimage_in_meet R (l.scaleChain.2.1 a)
    obtain ⟨u, rfl⟩ : ∃ u', u = S σ.symm u' := ⟨_, (galoisMap_symm_galoisMap σ u).symm⟩
    have inj : ∀ y, S σ.symm y ∈ HasCompatibleGaloisLift E ρ → ρ (S σ.symm y) = ρ (S σ.symm u) → y = u := fun y c d => by
      rw [← galoisMap_galoisMap_symm σ y, injOn_galoisKernelMeet R c u1 d, galoisMap_galoisMap_symm]
    obtain ⟨c, d, f, g⟩ := exists_real_imag_decomp u
    have g1 := g (-(ad D.L ℝ J * ad D.L ℝ J)) (by
      rw [Matrix.map_neg _ ofReal_neg, show (ad D.L ℝ J * ad D.L ℝ J).map ofReal = _ from Matrix.map_mul (f := ofRealHom), neg_mulVec, ← mulVec_mulVec]
      erw [← ad_complexify]
      exact inj _ (by rw [map_neg, ← bracket_apply, ← bracket_apply, galoisMap_bracket, galoisMap_bracket]; exact neg_mem (bracket_mem_galoisKernelMeet R _ (bracket_mem_galoisKernelMeet R _ u1))) ((twisted_eigen_iff R).1 b))
    have g2 := g (realSquareMatrix t) (inj (hMem8 t *ᵥ u) (mem_galoisKernelMeet_iff.2 fun τ => (mem_galoisKernelMeet_iff.1 u1 τ).imp_right fun z => by
      rw [galoisMap_ratMatrix_mulVec, galoisMap_ratMatrix_mulVec, e, z, mul_zero, zero_mul]) (by rw [galoisMap_ratMatrix_mulVec, e, commute_reflection_iff_commute_proj.2 (l.scaleChain.2.2 _ a), mul_assoc, l.hBaseRep.inv.1, mul_one]))
    simp only [neg_mulVec, ← mulVec_mulVec, neg_eq_iff_eq_neg, ← isOdd_iff_ad_sq, ← mem_pp_iff_anti_fixed hMem] at g1
    have k : ∀ v ∈ D.pp J, reindexRat t v = v → ∀ x ∈ V, B D.L (permutationTags v) x ∈ V := fun v i j x m => Submodule.mem_comap.1 (v2 _
      (fun x m => Submodule.mem_comap.2 (by rw [← ofReal_ad_mulVec]; exact v1 _ ((w x m).2.2 v i j))) x m)
    rintro _ ⟨z, m, rfl⟩
    refine ⟨_, Submodule.mem_comap.2 ?_, rep_bracket R _ z⟩
    rw [galoisMap_bracket, galoisMap_galoisMap_symm, f, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (k c g1.1 g2.1 _ m) (V.smul_mem _ (k d g1.2 g2.2 _ m))
  refine eq_bot_iff.2 fun x a => ofReal_injective2 (auxNode hMem (fun y b => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2 (by
    rw [conjMap_ofReal]; exact v1 x a)) y b)) (fun y b => ?_) _ (v1 x a) fun y b => (toBilin'_apply' _ _ _).symm.trans
      (LinearMap.mem_ker.1 (v2 _ (fun y b => LinearMap.mem_ker.2 ?_) y b)))
  · obtain ⟨z, c, d⟩ := Submodule.smul_mem _ (σ.symm I) (neg_mem (st _ ⟨S σ.symm y, Submodule.mem_comap.2 (by rwa [galoisMap_galoisMap_symm]), rfl⟩))
    have f := hSymmMem _ c
    rw [galoisMap_symm_galoisMap] at f
    rw [neg_sub, ← rep_bracket_J_symm R] at d
    rw [← galoisMap_galoisMap_symm σ (B D.L _ y), ← injOn_galoisKernelMeet R f (by rw [galoisMap_bracket]; exact bracket_mem_galoisKernelMeet R _ (hSymmMem y b)) d]
    exact c
  · have c := (w _ (add_mem a b)).2.1
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, (w x a).2.1, (w y b).2.1, killing_symm y] at c
    rw [toBilin'_apply', ← killing_real_cast, show x ⬝ᵥ _ = 0 by linarith, ofReal_zero]
theorem exists_involution_realizing_reflection : ∃ t, (∀ x, ρ (hMem8 t *ᵥ x) = totalVariationDistance U * ρ x * totalVariationDistance U) ∧ D.EquivariantBasisChanges D t ∧ t * t = 1 ∧ (∀ ω ∈ boundedIntegralGeneratorData D, ω * t = t * ω) ∧
    reindexRat t J = J := by
  have R' := augmented_cone_bounded_root R l.hBaseRep
  obtain ⟨t, e⟩ := exists_rat_matrix_realizing R a2 (LinearMap.mulLeft ℂ (totalVariationDistance U) ∘ₗ LinearMap.mulRight ℂ (totalVariationDistance U)) fun v =>
    ⟨R'.ran (ratVecToComplex v), rep_entries_mem_of_supported R' (ratCast_supportedOn v), by have := rep_conjTranspose_skew R' (ratVecToComplex v); rwa [galois_fixes_rat_cast] at this⟩
  replace e : ∀ x, ρ (hMem8 t *ᵥ x) = LieFrameReduction.powAct ρ (totalVariationDistance U) (totalVariationDistance U) x := e
  have e' := fun x => (e x).trans (twisted_apply_eq_conj x)
  have hb : ∀ x y, hMem8 t *ᵥ B D.L x y = B D.L (hMem8 t *ᵥ x) (hMem8 t *ᵥ y) := fun x y => eq_of_galois_images_eq R fun σ => by
    simp only [galoisMap_ratMatrix_mulVec, galoisMap_bracket, e, rep_bracket R, rep_bracket R']
  have tt : ∀ x, hMem8 t *ᵥ hMem8 t *ᵥ x = x := fun x => eq_of_galois_images_eq R fun σ => by
    rw [galoisMap_ratMatrix_mulVec, galoisMap_ratMatrix_mulVec, e', e']
    linear_combination (norm := noncomm_ring) l.hBaseRep.inv.1 * ρ (S σ x) * totalVariationDistance U * totalVariationDistance U + ρ (S σ x) * l.hBaseRep.inv.1
  have hj : ∀ x, hMem8 t *ᵥ B D.L (permutationTags J) x = B D.L (permutationTags J) (hMem8 t *ᵥ x) := fun x => eq_of_galois_images_eq R fun σ => by
    rw [← σ.symm_symm, galoisMap_ratMatrix_mulVec, e, rep_bracket_J_symm R', rep_bracket_J_symm R, galoisMap_ratMatrix_mulVec, e]
  have t1 : t * t = 1 := ext_iff_mulVec.2 fun v => ratCast_matrix_injective (by rw [← mulVec_mulVec, ratCast_mulVec_comm, ratCast_mulVec_comm, tt, one_mulVec])
  have hReindexFix : reindexRat t J = J := ofReal_injective2 (sub_eq_zero.1 (eq_zero_of_bracket_left_zero (mem_periods_of_mem_domain R.mem.1) fun y => by
    rw [← tt y, map_sub, LinearMap.sub_apply, realCast_reindex_mulVec, ← hb, hj, sub_self]))
  have hq : Top.U.IsAdjointIntertwiner D.L D.L t := fun x => ext_iff_mulVec.2 fun v => ratCast_matrix_injective (by simp only [← mulVec_mulVec, rat_cast_ad_mulVec, ratCast_mulVec_comm t, hb])
  refine ⟨t, e', ⟨(rank_of_isUnit t (IsUnit.of_mul_eq_one _ t1)).trans (Fintype.card_fin _), rfl, hq, fun y a => ?_⟩, t1,
    fun ω a => ?_, hReindexFix⟩
  · have := Top.U.map_mem_hermitianDomain (L := D.L) (L' := D.L) (α := realMatrix t) (fun y => harm.periodPoints2 (hq.splitting_map ℝ) ((ratMatrixToReal_mul t t).symm.trans
      ((congrArg realMatrix t1).trans realMatrix_one))) ((component_eq_domain R.mem.1).ge a)
    rwa [show realMatrix t *ᵥ J = J from hReindexFix, component_eq_domain R.mem.1] at this
  · obtain ⟨f, -, -, b⟩ := exists_real_scalar_of_bounded R a
    exact ext_iff_mulVec.2 fun v => ratCast_matrix_injective (eq_of_galois_images_eq R fun σ => by
      simp only [← mulVec_mulVec, ratCast_mulVec_comm, galoisMap_ratMatrix_mulVec, e', b, mul_smul_comm, smul_mul_assoc])
omit R l
theorem cut2 : EquationHeightBound := fun D J E ι _ _ h ν 𝔪 ρ R => ⟨fun _ _ => augmented_cone_bounded_root R, fun subspace3 U K K' l o tr s1 s2 hCompat => by
  have R' := augmented_cone_bounded_root R o
  obtain ⟨t, a1, a2'⟩ := exists_involution_realizing_reflection R a2 (l 0)
  obtain ⟨t', htProp, htEq⟩ := exists_involution_realizing_reflection R' a2 (l 1)
  have a : firstCoordsSubmodule ρ (totalVariationDistance (U 0)) t := fun x => by rw [a1, mul_assoc, (l 0).hBaseRep.inv.1, mul_one]
  have b : firstCoordsSubmodule (LieFrameReduction.powAct ρ K K') (totalVariationDistance (U 1)) t' := fun x => by rw [htProp, mul_assoc, (l 1).hBaseRep.inv.1, mul_one]
  refine ⟨![t, t'], ⟨⟨s1, s2, hCompat, R.mem.1⟩, Fin.forall_fin_two.2 ⟨a2', htEq⟩, fun v c d => ofReal_injective2 (R.inj _ fun σ => ?_),
    Fin.forall_fin_two.2 ⟨exists_projection_killing_isotropic R a2 (l 0) a1, exists_projection_killing_isotropic R' a2 (l 1) htProp⟩⟩, a, b⟩
  refine tr σ.symm (ρ (S σ (permutationTags v))) (R.ran _) (twisted_eigen_of_real R ((mem_pp_iff_anti_fixed (mem_periods_of_mem_domain R.mem.1)).1 c) σ.symm) ?_ ?_
  · rw [← a, ← galoisMap_ratMatrix_mulVec, ← realCast_reindex_mulVec, show reindexRat t v = -v from d 0, complexify_neg2, map_neg, map_neg, neg_mul]
  · rw [← twisted_apply_eq_conj, ← b, ← galoisMap_ratMatrix_mulVec, ← realCast_reindex_mulVec, show reindexRat t' v = -v from d 1, complexify_neg2, map_neg, map_neg, neg_mul]⟩

end PureShimura2.LT.A
