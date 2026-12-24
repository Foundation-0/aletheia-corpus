/- Reading edition
Obtains a symmetric split gadget whose rational block is cut out by a Galois-twisted ideal
condition, and identifies the corresponding domain slice with the fixed locus of a
rational involution.
-/

import P.PureShimura.R.ReflectionInvolutionsAndEquationHeights
import P.PureShimura.C.CartanGeneratorsAndSimplicity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex
open PureShimura2.LieFrameReduction (IsRootOfBoundedPoly weights5 IsIntegralMatrix2 degree4 blockProjectionMatrix totalVariationDistance HasLocalProductExpansion fiberTranslationCentralizer Condition IsAdmissibleConjugator logT TrivialAnticommutant firstCoordsSubmodule DensePeriodSubspaceIsTop)
open PureShimura2.W (reindexRat realSquareMatrix boundedIntegralGeneratorData)
open PureShimura2.SubdataAndModularForms (hMem8)

section
variable {n r : ℕ} {L : LieLattice2 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem evalRight (a2 : Siegel2.F.GaloisTransitivity) {V : Submodule ℂ (Vec2 n ℂ)} (h : ∀ σ, ∀ v ∈ V, S σ v ∈ V) : ∃ U : RationalSubspace n, degreeBlock U = V := by
  classical
  have lt : ∀ {u v : Vec2 n ℂ} {k}, (∀ i, v i = 0 → u i = 0) → v k ≠ 0 → u k = 0 →
      (Finset.univ.filter fun i => u i ≠ 0).card < (Finset.univ.filter fun i => v i ≠ 0).card := fun {u v k} a b c =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i d => by simpa using mt (a i) (by simpa using d)).2
      ⟨k, by simpa using b, by simpa using c⟩)
  have ex : ∀ v ∈ V, ∀ k, v k ≠ 0 → ∃ w j, ratVecToComplex w ∈ V ∧ ratVecToComplex w j = 1 ∧ ∀ i, v i = 0 → ratVecToComplex w i = 0 := fun v => by
    induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
    subst hn
    intro m k d
    have z : ∀ i, v i = 0 → ((v k)⁻¹ • v) i = 0 := fun i a => by simp [a]
    have o : ((v k)⁻¹ • v) k = 1 := inv_mul_cancel₀ d
    have m' := V.smul_mem (v k)⁻¹ m
    generalize (v k)⁻¹ • v = u at *
    by_cases! c : ∀ ρ i, (S ρ u - u) i = 0
    · choose q hq using fun i => rational_of_galois_fixed a2 (c := u i) fun ρ => sub_eq_zero.1 (c ρ i)
      obtain rfl : ratVecToComplex q = u := funext hq
      exact ⟨q, k, m', o, z⟩
    · obtain ⟨ρ, j, c⟩ := c
      have z' : ∀ i, v i = 0 → (S ρ u - u) i = 0 := fun i a => show ρ (u i) - u i = 0 by simp [z i a]
      obtain ⟨w, j, a, b, e⟩ := ih _ (lt z' d (show ρ (u k) - u k = 0 by simp [o])) _ rfl (sub_mem (h ρ u m') m') j c
      exact ⟨w, j, a, b, fun i f => e i (z' i f)⟩
  refine ⟨(V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), le_antisymm (Submodule.span_le.2 (by
    rintro _ ⟨x, a, rfl⟩; exact a)) fun v => ?_⟩
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  intro m
  by_cases! c : ∀ k, v k = 0
  · rw [show v = 0 from funext c]; exact zero_mem _
  obtain ⟨k, c⟩ := c
  obtain ⟨w, j, a, b, e⟩ := ex v m k c
  rw [← sub_add_cancel v (v j • ratVecToComplex w)]
  exact add_mem (ih _ (lt (k := j) (fun i f => by simp [f, e i f]) (fun f => one_ne_zero (b.symm.trans (e j f))) (by simp [b])) _ rfl
    (sub_mem m (V.smul_mem _ a))) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, a, rfl⟩))
theorem IsSplitGadget.exists_package_with_weights {e f : Fin r → Vec2 n ℂ} {c : Fin r → ℂ} (t : IsSplitGadget L E A e f c) (cm : IsSpecialPoint E) (isActiveSlot : eligible A ∧ 0 < r) (F : GaloisCompatibility L E e f)
    {J : Vec2 n ℝ} {μ : IsIntegralAutomorph → Fin r → ℤ} (h : ∀ σ i, B L (permutationTags J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : RationalSubspace n}
    (s : Lie.Sub L (degreeBlock U)) (m : ∀ σ i, S σ (e i) ∈ degreeBlock U) (g : ∀ W, (∀ σ, ∀ x ∈ generatedLieSubmodule L e f, S σ x ∈ W) → degreeBlock U ≤ W) :
    ∃ P : RationalSlTwoFrame L J E A U, P.IsGaloisCompatible2 ∧ P.μ = μ := by
  refine ⟨⟨e, f, c, μ, isActiveSlot, fun i => ⟨t.e0 i, fun k => ⟨t.hMemSmul i k, t.hMem54 i k⟩, t.isFormula_set_eq i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.hEq6 i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => galoisMap_mem_of_generators w.1 (fun i => ⟨w.2 σ i, by
      rw [t.IsBoundedIntegral]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W hWidthBound periodVector3 σ i j => (F σ).elim
    (fun p => standard_le hWidthBound periodVector3 (bracket_mem_generated (t.galoisMap_mem_generated cm p (e_mem_generated i)) (e_mem_generated j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : Place2 E σ (.refl ℂ)
  · rcases Place2.eq_zero_of_zsmul_eq_zero cm p.symm with k | k
    · rw [((t.hMemSmul i).monoElt (t.hMem54 i)).congr k]; exact t.logHeight2 i j
    · rw [((t.hMemSmul i).monoElt (t.hMem54 i)).conj k, show S powAct (S (.refl ℂ) (B L (e i) (f i))) = _ from t.shift2 i, map_neg, LinearMap.neg_apply,
        t.logHeight2, neg_zero]
  · exact t.stabilizer_proj_eq_of_cond_indep F p (bracket_mem_generated (e_mem_generated i) (f_mem_generated i)) (bracket_mem_generated (e_mem_generated j) (f_mem_generated j))
end

variable {D : Datum2} {J : Vec2 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : IsIntegralAutomorph → ι → ℤ}
  {𝔪 subspace3 : Submodule ℂ (weights5 ι)} {ρ : Vec2 D.n ℂ →ₗ[ℂ] weights5 ι} {U : Finset ι} {t : SquareMatrix D.n ℚ} (R : IsRootOfBoundedPoly D J E h ν 𝔪 ρ) (a2 : Siegel2.F.GaloisTransitivity)
  (l : logT E h ν 𝔪 subspace3 U)
include R a2 l
theorem exists_split_gadget_cutting_out_block : ∃ (V : RationalSubspace D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : RationalSlTwoFrame D.L J E A V), P.IsGaloisCompatible2 ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ degreeBlock V ↔ ∀ σ, ρ (S σ v) ∈ subspace3) ∧ ∀ x ∈ HasCompatibleGaloisLift E ρ, ρ x ∈ subspace3 → x ∈ degreeBlock V := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, g1, g2, hComp, hCompose, hSizeBound, hGLe, ⟨hDoubleG, hDoubleBound⟩, hGenRest⟩ := l.gen
  choose x x1 scaled_C_zero_add_beta_le_C_zero_aux using fun i => exists_preimage_in_meet R (l.scaleChain.2.1 (hDoubleBound i).1)
  choose y theta_mem_projective_cone y2 using fun i => exists_preimage_in_meet R (l.scaleChain.2.1 (hDoubleBound i).2)
  have t : IsSplitGadget D.L E A x y c := ⟨fun i => (hGLe i).1, fun i z => (hGLe i).2.1 (by rw [← scaled_C_zero_add_beta_le_C_zero_aux, z, map_zero]),
    fun i => supportedOn_of_entries_mem R a2 (x1 i) (by rw [scaled_C_zero_add_beta_le_C_zero_aux]; exact (hGLe i).2.2.1), fun i => supportedOn_of_entries_mem R a2 (theta_mem_projective_cone i) (by rw [y2]; exact fun p q => (hGLe i).2.2.1 q p),
    fun i => injOn_galoisKernelMeet R (galoisMap_mem_of_fixing conj_agrees_on_field (x1 i)) (Submodule.smul_mem _ _ (theta_mem_projective_cone i)) (rep_conj_eq_of_skew R (by
      rw [map_smul, scaled_C_zero_add_beta_le_C_zero_aux, y2, mul_smul_comm]; exact (hGLe i).2.2.2.1)),
    fun i j => injOn_galoisKernelMeet R (bracket_mem_galoisKernelMeet R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [rep_bracket R, rep_bracket R, map_smul, scaled_C_zero_add_beta_le_C_zero_aux, scaled_C_zero_add_beta_le_C_zero_aux, y2, Int.cast_smul_eq_zsmul]; exact ((hGLe i).2.2.2.2.2 j).2),
    fun i j d => injOn_galoisKernelMeet R (bracket_mem_galoisKernelMeet R _ (theta_mem_projective_cone j)) (zero_mem _) (by rw [rep_bracket R, scaled_C_zero_add_beta_le_C_zero_aux, y2, (((hGLe i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ Place2 E σ (.refl ℂ) → ∀ u ∈ HasCompatibleGaloisLift E ρ, ∀ v ∈ HasCompatibleGaloisLift E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    injOn_galoisKernelMeet R (bracket_mem_galoisKernelMeet R _ b) (zero_mem _) (by rw [rep_bracket R, (mem_galoisKernelMeet_iff.1 a σ).resolve_left p]; simp)
  have hLieSub : Lie.Sub D.L (subspace3.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [monoElt, R.lie]; exact hDoubleG _ a _ b)
  have hWidthBound : generatedLieSubmodule D.L x y ≤ HasCompatibleGaloisLift E ρ := standard_le (fun u _ v b => bracket_mem_galoisKernelMeet R u b) fun i => ⟨x1 i, theta_mem_projective_cone i⟩
  have periodVector3 : generatedLieSubmodule D.L x y ≤ subspace3.comap ρ := standard_le hLieSub fun i => ⟨Submodule.mem_comap.2 (by rw [scaled_C_zero_add_beta_le_C_zero_aux]; exact (hDoubleBound i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (hDoubleBound i).2)⟩
  have hMemOfTarget : ∀ u ∈ HasCompatibleGaloisLift E ρ, ρ u ∈ subspace3 → u ∈ generatedLieSubmodule D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := hGenRest (a := (generatedLieSubmodule D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, bracket_mem_generated a b, rep_bracket R u v⟩, fun i => ⟨⟨_, e_mem_generated i, scaled_C_zero_add_beta_le_C_zero_aux i⟩, _, f_mem_generated i, y2 i⟩⟩ b
    rwa [← injOn_galoisKernelMeet R (hWidthBound c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : IsIntegralAutomorph, (subspace3.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ subspace3 := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := evalRight a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have hMemSpan : ∀ u ∈ generatedLieSubmodule D.L x y, u ∈ degreeBlock V := fun u a => (mv u).2 fun σ => (mem_galoisKernelMeet_iff.1 (hWidthBound a) σ).elim (fun p => periodVector3 (t.galoisMap_mem_generated cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl⟩ := t.exists_package_with_weights cm ⟨⟨t.two, fun i j d => (((hGLe i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, hCompose⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (theta_mem_projective_cone j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← galoisMap_galoisMap_symm σ (permutationTags J), ← galoisMap_bracket, injOn_galoisKernelMeet R (bracket_mem_galoisKernelMeet R (S σ.symm (permutationTags J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.third_joint_of_generation_and_bounds σ _).trans (by
        rw [map_smul, scaled_C_zero_add_beta_le_C_zero_aux, (hGLe i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), galoisMap_smul, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => comap_galoisMap_subalgebra hLieSub σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => galois_mem_rationalSpan σ _ (hMemSpan _ (e_mem_generated i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := exists_finite_galois_transversal R
      choose u u1 hLeMul3 using fun σ : IsIntegralAutomorph => exists_preimage_in_meet R (R.ran (S σ.symm v))
      rw [eq_of_galois_images_eq R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (hMemOfTarget _ (u1 σ) (by rw [hLeMul3]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := rep_galois_eq_zero R p (x := S σ.symm v - u σ) (by rw [map_sub, hLeMul3, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← galoisMap_galoisMap τ σ, galoisMap_galoisMap_symm] at this
  exact ⟨V, r, A, P, p1, g2, g1, hSizeBound, mv, fun u a b => hMemSpan u (hMemOfTarget u a b)⟩
omit a2 in
theorem domain_slice_eq_fixed_locus (a : firstCoordsSubmodule ρ (totalVariationDistance U) t) (i : D.EquivariantBasisChanges D t) (j : reindexRat t J = J) {V : RationalSubspace D.n} (mv : ∀ v, v ∈ degreeBlock V ↔ ∀ σ, ρ (S σ v) ∈ subspace3)
    (s : Lie.Sub D.L (degreeBlock V)) (hStable11 : ∀ v ∈ degreeBlock V, B D.L (permutationTags J) v ∈ degreeBlock V) : {x ∈ hermitianDomain2 D.L J | x - J ∈ project2 V} = W.IsTrivialOn D (realSquareMatrix t) := by
  have hIndexJ := mem_periods_of_mem_domain R.mem.1
  have hb : harm D.L (realSquareMatrix t) := Top.U.IsAdjointIntertwiner.splitting_map ℝ i.2.2.1
  replace j : realSquareMatrix t *ᵥ J = J := j
  rw [W.IsTrivialOn, ← component_eq_domain R.mem.1]
  refine Set.ext fun x => and_congr_right fun b => ⟨fun c => ?_, fun c => ?_⟩
  · rw [← sub_left_inj (a := J)]
    refine ((congrArg _ j.symm).trans (mulVec_sub _ _ _).symm).trans (ofReal_injective2 ((realCast_reindex_mulVec t _).trans (eq_of_galois_images_eq R fun σ => ?_)))
    rw [galoisMap_ratMatrix_mulVec, ← mul_one (ρ _), ← l.hBaseRep.inv.1, ← mul_assoc, a, commute_reflection_iff_commute_proj.2 (l.scaleChain.2.2 _ ((mv _).1 (ofReal_mem_rationalSpan_iff.2 c) σ)), mul_assoc, l.hBaseRep.inv.1,
      mul_one]
  obtain ⟨v, d, rfl⟩ := (hermitianDomain_complexModel_eq_image hIndexJ).1.le b
  have e : realSquareMatrix t *ᵥ v = v := (cayley_sub_mem_iff hIndexJ d (U := LinearMap.eqLocus (realSquareMatrix t).mulVecLin .id) (fun u (f : realSquareMatrix t *ᵥ u = u) w
    (g : realSquareMatrix t *ᵥ w = w) => (hb.monoElt u w).trans (by rw [f, g]; rfl)) fun w (g : realSquareMatrix t *ᵥ w = w) => (hb.monoElt J w).trans
    (by rw [j, g]; rfl)).1 (show realSquareMatrix t *ᵥ (twistedBlock D.L J v - J) = twistedBlock D.L J v - J by rw [mulVec_sub, c, j])
  refine (cayley_sub_mem_iff hIndexJ d (fun u f w g => ofReal_mem_rationalSpan_iff.1 (by rw [monoElt, ofReal_ad_mulVec]; exact s _ (ofReal_mem_rationalSpan_iff.2 f) _ (ofReal_mem_rationalSpan_iff.2 g))) fun w g =>
    ofReal_mem_rationalSpan_iff.1 (by rw [ofReal_ad_mulVec]; exact hStable11 _ (ofReal_mem_rationalSpan_iff.2 g))).2 (ofReal_mem_rationalSpan_iff.1 ((mv _).2 fun σ =>
      l.level2 σ.symm _ (R.ran _) (twisted_eigen_of_real R d.1 σ.symm) (commute_reflection_iff_commute_proj.1 ?_)))
  rw [← a, ← galoisMap_ratMatrix_mulVec, ← realCast_reindex_mulVec, show reindexRat t v = v from e]
omit R l
theorem sub2 : DensePeriodSubspaceIsTop := fun D J E ι _ _ h ν 𝔪 ρ R subspace3 U t l a i j hEntry => by
  have hIndexJ := mem_periods_of_mem_domain R.mem.1
  obtain ⟨V, r, A, P, p1, p2, hTwoPowLeAck, ⟨σ₀, hResidueLift⟩, mv, ignoreExtra⟩ := exists_split_gadget_cutting_out_block R a2 l
  obtain ⟨m, L', φ, J', h', ⟨-, z, -, im, ⟨q, q0, hq⟩, P', e1, e2⟩, inj, hm, hj, hProps⟩ := exists_reduced_subdomain hIndexJ P
  obtain ⟨α, hComplexEq, hRealEq⟩ : ∃ α : Matrix (Fin D.n) (Fin m) ℚ, intToComplex φ = hMem8 α ∧ graphPoint φ = realMatrix α := ⟨φ.map Int.cast,
    Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
  rw [hComplexEq] at inj hm hj hProps
  rw [hRealEq] at z im hq
  have hJMemComp : J' ∈ hermitianDomain2 L' J' := mem_connectedComponentIn h'
  have R' : IsRootOfBoundedPoly ⟨m, L', J', h'⟩ J' E h ν subspace3 (ρ ∘ₗ (hMem8 α).mulVecLin) := ⟨⟨hJMemComp, R.mem.2.1, l.scaleChain.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (rep_bracket R _ _), fun k => rep_entries_mem_of_supported R (x := hMem8 α *ᵥ Pi.single k 1) (by
      rw [← rat_cast_single_one, ← ratCast_mulVec_comm]; exact ratCast_supportedOn _), fun x => by have := rep_conjTranspose_skew R (hMem8 α *ᵥ x); rwa [galoisMap_ratMatrix_mulVec] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (galoisMap_ratMatrix_mulVec α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((hProps _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := exists_preimage_in_meet R (l.scaleChain.2.1 b)
      obtain ⟨x, rfl⟩ := (hProps x).1 (ignoreExtra x c b)
      exact ⟨x, rfl, fun σ => (mem_galoisKernelMeet_iff.1 c σ).imp_right (congrArg ρ (galoisMap_ratMatrix_mulVec α σ x)).symm.trans⟩, fun σ x => by
      have := rep_bracket_J_symm R σ (hMem8 α *ᵥ S σ x)
      rwa [← hj, galoisMap_ratMatrix_mulVec, galoisMap_ratMatrix_mulVec, galoisMap_bracket, galoisMap_symm_galoisMap] at this⟩
  have hEigenTransfer : ∀ (ω : SquareMatrix D.n ℚ) (ω' : SquareMatrix m ℚ) (f : ℂ), (∀ x, ρ (hMem8 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (hMem8 α *ᵥ hMem8 ω' *ᵥ x) = f • ρ (hMem8 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => ratCast_matrix_injective (eq_of_galois_images_eq R fun σ => by simp only [← mulVec_mulVec, ratCast_mulVec_comm, galoisMap_ratMatrix_mulVec, b, c])
  have qs : ∀ {k} (q : ℚ) (x : Vec2 k ℂ), hMem8 (q • 1 : SquareMatrix k ℚ) *ᵥ x = (q : ℂ) • x := fun q => linearMap_ext_of_rat_vectors (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (ratCast_mulVec_comm _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨⟨m, L', J', h'⟩, α, J - reindexRat α J', J', ⟨⟨⟨fun (b : J' = 0) => hResidueLift (funext fun k => ?_), (Top.U.hasFiniteDegreeSteps_of_frame P' h').2⟩,
    (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => ratCast_matrix_injective (inj ((ratCast_mulVec_comm α x).symm.trans
      ((congrArg ratVecToComplex e).trans (ratCast_mulVec_comm α y))))).trans (Module.finrank_fin_fun ℚ), fun x => ⟨ext_iff_mulVec.2 fun y => ratCast_matrix_injective (by
        simp only [← mulVec_mulVec, rat_cast_ad_mulVec, ratCast_mulVec_comm α, hm]), by rw [← realMatrix_mulVec_cast, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (domain_slice_eq_fixed_locus R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, add_sub_cancel _ _, ?_,
    ⟨J', hJMemComp, E, r, A, P', R.mem.2.1, e2 p1, p2, hTwoPowLeAck⟩, R'⟩
  · refine int_eq_of_imaginary_smul (x := S σ₀ (P'.e k)) ?_ (galoisMap_ne_zero ((degree_blockSum_ge P').e0 k))
    rw [← e1, ← third_joint_of_generation_and_bounds, show permutationTags J' = 0 from congrArg permutationTags b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (hProps v).1 b
    exact (hProps _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := exists_real_scalar_of_bounded R b
    exact (exists_integral_realizing R' a2 c d).imp fun ω' g => ⟨g.1, hEigenTransfer ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := exists_real_scalar_of_bounded R' b
    exact (exists_integral_realizing R a2 c d).imp fun ω' g => ⟨g.1, hEigenTransfer ω' ω f g.2 e⟩
  · simpa [mul_apply, killingMatrix2, realMatrix, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := hEntry
    obtain ⟨f, c, d, e⟩ := exists_real_scalar_of_bounded R b
    obtain ⟨v, hvSpec⟩ := exists_rat_vector_rep_ne_zero R'
    refine (exists_integral_realizing R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => ratCast_matrix_injective (eq_of_galois_images_eq R fun σ => ?_))⟩
    have := g.2 (ratVecToComplex v)
    rw [u, qs, map_smul] at this
    rw [ratCast_mulVec_comm, ratCast_mulVec_comm, galoisMap_ratMatrix_mulVec, galoisMap_ratMatrix_mulVec, e, qs, map_smul, smul_left_injective ℂ hvSpec this]

end PureShimura2.LT.A
