/- Reading edition
Studies the adjoint action, Killing form, and eigenprojectors on a bounded symmetric
domain, proving skewness, eigenvector characterisations, Hermitian metric corrections,
continuity, and frame and holomorphy axioms.
-/

import P.PureShimura.A.ArithmeticQuotientAxiomChain
import P.SpecialSubvarieties.B.BoundedFramesAndComplexProjectors
import P.SpecialSubvarieties.A.AnalyticFramesFromAdjointEigenspaces
import P.SpecialSubvarieties.A.AnalyticityFromSlicesAndDomainCharts

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.HasLocalProductExpansion
open Matrix Complex Set Filter Topology HermitianTransfer.B HermitianTransfer.FrameTransport
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix Control)
open HermitianTransfer.FrameCompactness (prob hMem8 mul_projector_eq_I_smul mul_eq_self2 conj_mul_eq projector_eq_frame_formula fiberPerm ResidueVector killingMatrix_conjTranspose_self det_ne_zero5)
open HermitianTransfer.AnalyticFrames (EntrywiseAnalyticAt x_transcendence_basis_of_generators matrix_ext_of_mul_vec eq_zero_of_i_smul_eq_neg)
variable {D : Datum2} {y : Vec2 D.n ℝ} {ξ : Vec2 D.n ℂ}

theorem point2 (h : y ∈ D.X) : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h
theorem base_proof (D : Datum2) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem ad_ofReal_eq_map (y : Vec2 D.n ℝ) : hMem8 (ad D.L ℝ y) = D.complexAdjoint y := ad_map_of_real y
theorem digitCombo_eq_baseChange (y : Vec2 D.n ℝ) : D.bracket2 y = prob (D.complexAdjoint y) := by
  rw [Datum2.bracket2, prob, sq]
  module
theorem adjoint_mulVec_tags (y b : Vec2 D.n ℝ) : D.complexAdjoint y *ᵥ permutationTags b = permutationTags (ad D.L ℝ y *ᵥ b) := funext fun i => by
  rw [← ad_ofReal_eq_map]
  simp [permutationTags, mulVec, dotProduct]
theorem projector_eq_gram_formula {k : ℕ} (hk : k = complexDimension2 D.L y) (h : y ∈ periodPoints2 D.L) {B : Matrix (Fin D.n) (Fin k) ℂ} (e : hMem8 (ad D.L ℝ y) * B = I • B)
    (r : B.rank = k) : D.bracket2 y = B * ((Bᴴ * killingMatrix2 D.L ℂ * B)⁻¹ * (Bᴴ * killingMatrix2 D.L ℂ)) := by
  subst hk
  rw [digitCombo_eq_baseChange, ← ad_ofReal_eq_map]
  exact projector_eq_frame_formula (B := B) ⟨mem_connectedComponentIn h, e, r⟩
theorem complex_dimension_sl_two (hc : Lie.Comparison2) (h : y ∈ D.X) : complexDimension2 D.L D.y₀ = complexDimension2 D.L y := by
  obtain ⟨Y, -, ⟨u, a⟩, e⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y h
  have u' := (isUnit_iff_isUnit_det _).1 u
  rw [complexDimension2, complexDimension2, ← rank_mul_eq_right_of_isUnit_det _ _ u', a, ← e, rank_mul_eq_left_of_isUnit_det _ _ u']
theorem adjoint_mulVec_residue {b : Vec2 D.n ℝ} (h : b ∈ Lie.pp D.L y) : D.complexAdjoint y *ᵥ Lie.residue_partition_sum_mem D.L y b = -I • Lie.residue_partition_sum_mem D.L y b := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := h
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [Lie.residue_partition_sum_mem, Lie.monoElt, mulVec_add, mulVec_smul, adjoint_mulVec_tags, adjoint_mulVec_tags, e, show permutationTags (-b) = -permutationTags b from funext fun _ => ofReal_neg _]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem killing_ad_skew (x v : Vec2 D.n ℂ) : v ᵥ* killingMatrix2 D.L ℂ ᵥ* ad D.L ℂ x = -((ad D.L ℂ x *ᵥ v) ᵥ* killingMatrix2 D.L ℂ) := by
  rw [vecMul_vecMul, eq_neg_of_add_eq_zero_right (ad_skew_killing x), vecMul_neg, ← vecMul_vecMul, vecMul_transpose]
theorem conjTranspose_e2_killing (ξ : Vec2 D.n ℂ) : (D.e2 ξ)ᴴ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * D.e2 (-star ξ) := by
  have a : (ad D.L ℂ ξ)ᴴ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * ad D.L ℂ (-star ξ) := by
    rw [show (ad D.L ℂ ξ)ᴴ = -(ad D.L ℂ (-star ξ))ᵀ from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply], neg_mul]
    exact neg_eq_of_add_eq_zero_right (ad_skew_killing _)
  simp only [Datum2.e2, sq, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, add_mul, mul_add,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, a, star_inv₀, star_ofNat]
  rw [← mul_assoc, a, mul_assoc]
theorem entrywiseAnalytic_e2 (ξ : Vec2 D.n ℂ) : EntrywiseAnalyticAt D.e2 ξ := by
  have a : EntrywiseAnalyticAt (ad D.L ℂ) ξ := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).analyticAt ξ).mul analyticAt_const
  unfold Datum2.e2
  simpa only [← sq] using ((EntrywiseAnalyticAt.const 1).add a).add (EntrywiseAnalyticAt.smul 2⁻¹ (a.mul a))
theorem eigen_relation {k : Type} {B : Matrix (Fin D.n) k ℂ} (w : D.complexAdjoint y *ᵥ ξ = -I • ξ) (e : D.complexAdjoint y * B = I • B) :
    D.bracket2 y * (D.e2 ξ * B) = B ∧ permutationTags y ᵥ* killingMatrix2 D.L ℂ ᵥ* (D.e2 ξ * B) = -I • ξ ᵥ* killingMatrix2 D.L ℂ ᵥ* B := by
  have c : D.complexAdjoint y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.complexAdjoint y + -I • ad D.L ℂ ξ := by
    rw [← sub_eq_iff_eq_add', Datum2.complexAdjoint, ← ad_bracket_eq_commutator, ← Datum2.complexAdjoint, w, ad_eq_ad_linear, map_smul, ad_eq_ad_linear]
  have c1 : D.complexAdjoint y * (ad D.L ℂ ξ * B) = 0 := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul]
    module
  have c2 : D.complexAdjoint y * (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) = -I • (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, c1, Matrix.mul_zero, zero_add, Matrix.smul_mul]
  have r : permutationTags y ᵥ* killingMatrix2 D.L ℂ ᵥ* D.complexAdjoint y = 0 := by
    rw [Datum2.complexAdjoint, killing_ad_skew, show ad D.L ℂ (permutationTags y) *ᵥ permutationTags y = 0 from funext fun i =>
      CharZero.eq_neg_self_iff.1 (congrFun (ad_mul_vec_antisymm (permutationTags y) (permutationTags y)) i), zero_vecMul, neg_zero]
  have z : ∀ (Z : Matrix (Fin D.n) k ℂ) (s : ℂ), s ≠ 0 → D.complexAdjoint y * Z = s • Z → permutationTags y ᵥ* killingMatrix2 D.L ℂ ᵥ* Z = 0 :=
    fun Z s s0 h => (smul_eq_zero_iff_right s0).1 (by rw [← vecMul_smul, ← h, ← vecMul_vecMul, r, zero_vecMul])
  simp only [Datum2.e2, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  constructor
  · simp only [Datum2.bracket2, sq, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, e, c1, c2, Matrix.mul_zero]
    match_scalars
    · linear_combination -I_mul_I
    · ring
  · rw [vecMul_add, vecMul_add, vecMul_smul, z _ _ I_ne_zero e, z _ _ (neg_ne_zero.2 I_ne_zero) c2, smul_zero, add_zero,
      zero_add, ← vecMul_vecMul, killing_ad_skew, ad_mul_vec_antisymm, neg_vecMul, neg_vecMul, neg_vecMul, neg_neg, ← Datum2.complexAdjoint, w,
      smul_vecMul, smul_vecMul]

theorem height_condition_of_subgroup_vanishing : FrameBoundImplication := fun hc co D => by
  obtain ⟨B, C₀, hBC, hB⟩ := x_transcendence_basis_of_generators D.mem
  have e0 : D.complexAdjoint D.y₀ * B = I • B := matrix_ext_of_mul_vec fun v => by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hB _).2 ⟨v, rfl⟩
  have hBasisProp : IsAdaptedFrame2 D.L D.y₀ D.y₀ B := ⟨base_proof D, (congrArg (· * B) (ad_ofReal_eq_map _)).trans e0, le_antisymm (rank_le_width B)
    (le_trans (by rw [hBC, rank_one, Fintype.card_fin]) (rank_mul_le_right C₀ B))⟩
  have hGramDetNeZero : (Bᴴ * killingMatrix2 D.L ℂ * B).det ≠ 0 := HermitianTransfer.FrameCompactness.blockMinGram hBasisProp
  have s0 := projector_eq_gram_formula rfl D.mem (B := B) hBasisProp.2.1 hBasisProp.2.2
  have i0 := mul_nonsing_inv_cancel_left _ (Bᴴ * killingMatrix2 D.L ℂ) hGramDetNeZero.isUnit
  have hInvMul := nonsing_inv_mul _ hGramDetNeZero.isUnit
  have s1 : D.bracket2 D.y₀ = B * ((Bᴴ * killingMatrix2 D.L ℂ * B)⁻¹ * Bᴴ) * killingMatrix2 D.L ℂ := by simp only [s0, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc] at hInvMul
  generalize (Bᴴ * killingMatrix2 D.L ℂ * B)⁻¹ * (Bᴴ * killingMatrix2 D.L ℂ) = C at s0 i0 hInvMul
  generalize (Bᴴ * killingMatrix2 D.L ℂ * B)⁻¹ * Bᴴ = H at s1
  have hFiberEq : ∀ y, parameterFiber D B y = D.e2 (D.co D.y₀ y) * B := fun _ => rfl
  have idx5 : ∀ (g : SquareMatrix D.n ℂ) y, (C * (g * parameterFiber D B y)).det = D.idx5 g y := fun g y => by
    have := det_one_add_mul_comm B ((C * (g * parameterFiber D B y) - 1) * C)
    rw [Matrix.mul_assoc _ C, hInvMul, Matrix.mul_one, add_sub_cancel] at this
    rw [← this, Datum2.idx5, s0, hFiberEq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    congr 1
    abel
  refine ⟨B, fun F => I • permutationTags D.y₀ ᵥ* killingMatrix2 D.L ℂ ᵥ* (of F * (C * of F)⁻¹ * H), fun F => (C * of F).det, _,
    norm_pos_iff.2 hGramDetNeZero, fun F => ?_, ⟨C, fun _ => rfl⟩, fun y hy => ?_⟩
  · have a := (EntrywiseAnalyticAt.const C).mul (EntrywiseAnalyticAt.of2 F)
    exact ⟨a.det, fun d => AnalyticAt.pi fun i => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (analyticAt_const (v := (permutationTags D.y₀ ᵥ* killingMatrix2 D.L ℂ) k)).mul ((((EntrywiseAnalyticAt.of2 F).mul (a.inv2 d)).mul (EntrywiseAnalyticAt.const H)) k i))⟩
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  have c1 := ((co D _ (base_proof D)).2.2 b hb).1
  have w := adjoint_mulVec_residue hb.1
  have f1 := ((hc _ D.L _ D.mem).2.2.2.2.2.2 b hb).2.1 B hBasisProp
  rw [← c1] at w f1
  generalize Lie.constrainedValue D.L D.y₀ b = y at hy w f1
  clear hb c1 hB hBC
  replace f1 : IsAdaptedFrame2 D.L D.y₀ y (parameterFiber D B y) := f1
  obtain ⟨hWidthBound, periodVector3⟩ := eigen_relation w e0
  have c2 : C * parameterFiber D B y = 1 := by
    have := congrArg (C * ·) hWidthBound
    simp only [s0, ← Matrix.mul_assoc C, hInvMul, Matrix.one_mul] at this
    rw [hFiberEq, ← Matrix.mul_assoc]
    exact this
  have g1 : ((parameterFiber D B y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B y).det ≠ 0 := HermitianTransfer.FrameCompactness.blockMinGram f1
  have s2 := projector_eq_gram_formula (complex_dimension_sl_two hc hy) (point2 hy) (B := parameterFiber D B y) f1.2.1 f1.2.2
  have k : ∀ F : Matrix (Fin D.n) (Fin (complexDimension2 D.L D.y₀)) ℂ, D.bracket2 y * F = parameterFiber D B y * (C * (D.bracket2 y * F)) := fun F => by
    obtain ⟨Z, z⟩ : ∃ Z, D.bracket2 y * F = parameterFiber D B y * Z := ⟨_, (congrArg (· * F) s2).trans (Matrix.mul_assoc _ _ _)⟩
    rw [z, ← Matrix.mul_assoc C, c2, Matrix.one_mul]
  have g2 : ((parameterFiber D B y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B y).det = (Bᴴ * killingMatrix2 D.L ℂ * B).det * D.idx5 (D.e2 (-star (D.co D.y₀ y))) y := by
    rw [← idx5, ← det_mul, ← Matrix.mul_assoc _ C, i0, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ, ← conjTranspose_e2_killing, ← Matrix.mul_assoc,
      ← conjTranspose_mul]
    rfl
  have hDetEq : ((parameterFiber D B y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B y).det * (C * (D.bracket2 y * B)).det = star (Bᴴ * killingMatrix2 D.L ℂ * B).det := by
    rw [← det_mul, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc, digitCombo_eq_baseChange, ← ad_ofReal_eq_map, conj_mul_eq (B := parameterFiber D B y) (fiberPerm y) f1.2.1,
      ← det_conjTranspose,
      ← Matrix.mul_one (Bᴴ * _ * B), ← c2, ← Matrix.mul_assoc, i0]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, killingMatrix_conjTranspose_self, Matrix.mul_assoc]
  refine ⟨f1, (congrArg (IsAdaptedFrame2 D.L D.y₀ y) (k B)).mpr (mul_right3 f1 (right_ne_zero_of_mul
    (hDetEq.trans_ne (star_ne_zero.2 hGramDetNeZero)))), ?_, (congrArg _ g2).trans (norm_mul _ _), fun g => idx5 g y, fun F f => ?_⟩
  · have := congrArg norm hDetEq
    rw [g2, norm_mul, norm_mul, norm_star, mul_assoc, mul_eq_left₀ (norm_ne_zero_iff.2 hGramDetNeZero), mul_comm] at this
    exact this
  have hKOfF := k (of F)
  rw [digitCombo_eq_baseChange, ← ad_ofReal_eq_map, mul_eq_self2 (D := hMem8 _) f.2.1] at hKOfF
  clear k g1 g2 hDetEq s2 c2 hWidthBound idx5 i0 hInvMul s0 hGramDetNeZero hBasisProp e0 f1
  have d : (C * of F).det ≠ 0 := det_ne_zero5 (le_antisymm (rank_le_card_width _) (by
    rw [Fintype.card_fin]
    exact (f.2.2.symm.trans (congrArg rank hKOfF)).trans_le (rank_mul_le_right _ _)))
  refine ⟨?_, _, d, hKOfF, rfl⟩
  have hOfFEq : of F * (C * of F)⁻¹ = D.e2 (D.co D.y₀ y) * B := (congrArg (· * _) hKOfF).trans
    (mul_nonsing_inv_cancel_right _ _ d.isUnit)
  have hVecMulEq : D.co D.y₀ y ᵥ* killingMatrix2 D.L ℂ ᵥ* D.complexAdjoint D.y₀ = I • D.co D.y₀ y ᵥ* killingMatrix2 D.L ℂ := by
    rw [Datum2.complexAdjoint, killing_ad_skew, ← Datum2.complexAdjoint, w, smul_vecMul, neg_smul, neg_neg]
  refine vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℂ) D.mem).isUnit) ?_
  simp only [hOfFEq]
  rw [← vecMul_vecMul _ _ H, periodVector3, smul_vecMul (-I), smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
    vecMul_vecMul _ B, vecMul_vecMul _ (B * H), ← s1, Datum2.bracket2, sq, vecMul_neg, vecMul_smul, vecMul_add, vecMul_smul,
    ← vecMul_vecMul _ (D.complexAdjoint _), hVecMulEq, smul_vecMul, hVecMulEq]
  match_scalars
  linear_combination -I_mul_I

theorem range_projector_iff_eigen (h : y ∈ periodPoints2 D.L) : (ξ ∈ LinearMap.range (D.pm y).mulVecLin ↔ D.complexAdjoint y *ᵥ ξ = -I • ξ) ∧
    (D.complexAdjoint y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ) := by
  have a : D.complexAdjoint y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ := fun w => by
    simp only [Datum2.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, w, mulVec_smul]
    match_scalars
    linear_combination -I_mul_I
  refine ⟨⟨?_, fun w => ⟨ξ, a w⟩⟩, a⟩
  rintro ⟨v, rfl⟩
  have c := ResidueVector h
  rw [ad_ofReal_eq_map, pow_three] at c
  rw [mulVecLin_apply, mulVec_mulVec, ← smul_mulVec]
  congr 1
  simp only [Datum2.pm, sq, mul_smul_comm, mul_sub, c]
  match_scalars
  · ring
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
theorem re_mem_pp_of_eigen2 (w : D.complexAdjoint y *ᵥ ξ = -I • ξ) : (fun i => (ξ i).re) ∈ Lie.pp D.L y ∧ Lie.residue_partition_sum_mem D.L y (fun i => (ξ i).re) = ξ := by
  rw [← ad_ofReal_eq_map] at w
  have a : ad D.L ℝ y *ᵥ (fun i => (ξ i).re) = fun i => (ξ i).im := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg re (congrFun w i)
  have b : ad D.L ℝ y *ᵥ (fun i => (ξ i).im) = -fun i => (ξ i).re := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg im (congrFun w i)
  refine ⟨show (1 + ad D.L ℝ y ^ 2) *ᵥ _ = 0 by rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec, a, b, add_neg_cancel],
    funext fun i => ?_⟩
  rw [Lie.residue_partition_sum_mem, Lie.monoElt, a]
  exact Complex.ext (by simp [permutationTags]) (by simp [permutationTags])
theorem re_residue_eq (y b : Vec2 D.n ℝ) : (fun i => (Lie.residue_partition_sum_mem D.L y b i).re) = b := funext fun i => by simp [Lie.residue_partition_sum_mem, permutationTags]
theorem isHermitian_metric_correction (h : y ∈ periodPoints2 D.L) {b : Vec2 D.n ℝ} (hb : b ∈ Lie.pp D.L y) :
    (Lie.extendModuli D.L y * (1 - ad D.L ℝ b ^ 2)).IsHermitian := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := hb
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  have c1 := ad_bracket_eq_commutator (L := D.L) y b
  have c2 := ad_bracket_eq_commutator (L := D.L) y (ad D.L ℝ y *ᵥ b)
  have finiteness_branch_of_auxiliary_results := h.1
  have hTransposeAux := ad_skew_killing (L := D.L) b
  have q : (Lie.extendModuli D.L y)ᵀ = Lie.extendModuli D.L y := h.2.1.eq
  rw [e, ad_eq_ad_linear (-b), map_neg, ← ad_eq_ad_linear, c1] at c2
  have t : Lie.extendModuli D.L y * ad D.L ℝ b = (ad D.L ℝ b)ᵀ * Lie.extendModuli D.L y := by
    rw [Lie.extendModuli, two_smul]
    generalize (ad D.L ℝ b)ᵀ = N' at hTransposeAux
    generalize ad D.L ℝ b = N at c2 hTransposeAux
    generalize ad D.L ℝ y = A at c2 finiteness_branch_of_auxiliary_results
    have z0 : A * A * N * (A * A) + A * A * N * (A * A) = -(A * N * A) := by
      linear_combination (norm := noncomm_ring) A * c2 * A + finiteness_branch_of_auxiliary_results * N * A + A * N * finiteness_branch_of_auxiliary_results
    have hANAEq : A * N * A + A * N * A = -(A * A * N * (A * A)) := by
      linear_combination (norm := noncomm_ring) A * z0 * A - finiteness_branch_of_auxiliary_results * N * (A * A * A + A * A * A) + A * N * finiteness_branch_of_auxiliary_results + A * N * finiteness_branch_of_auxiliary_results
    have z : A * N * A = 0 := smul_right_injective _ (three_ne_zero' ℝ) (by
      show (3 : ℝ) • _ = (3 : ℝ) • _
      linear_combination (norm := module) hANAEq + hANAEq - z0)
    have hNSumZero : N + A * A * N + N * (A * A) = 0 := by linear_combination (norm := noncomm_ring) z + z - c2
    linear_combination (norm := noncomm_ring) hTransposeAux * (1 + (A ^ 2 + A ^ 2)) - killingMatrix2 D.L ℝ * (hNSumZero + hNSumZero)
  refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
  rw [mul_sub, mul_one, sq, ← mul_assoc, t, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, q,
    mul_assoc]
theorem continuous_ad2 {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous (ad D.L R) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem continuous_digitLinearCombo : Continuous D.bracket2 := by
  have a : Continuous D.complexAdjoint := continuous_ad2.comp (continuous_pi fun i => continuous_ofReal.comp (continuous_apply i))
  exact (((a.const_smul I).add (a.pow 2)).const_smul (2 : ℂ)⁻¹).neg

theorem chartBound_scale : PeriodTopologyImplication := fun hc co fr D => by
  obtain ⟨B, T, d, _, -, hAnalytic2, -, h⟩ := fr D
  obtain ⟨hFirst, -, hThird, cl, -⟩ := hc _ D.L _ D.mem
  have c1 := fun b hb => ((co D _ (base_proof D)).2.2 b hb).1
  have im : D.co D.y₀ '' D.X = Lie.residue_partition_sum_mem D.L D.y₀ '' Lie.boundedDomain D.L D.y₀ := by
    rw [Datum2.X, ← hFirst.image_eq, image_image]
    exact image_congr c1
  have cr : Continuous fun (ξ : Vec2 D.n ℂ) i => (ξ i).re := by fun_prop
  have hContComp := (continuous_ad2 (D := D) (R := ℝ)).comp cr
  refine ⟨ContinuousOn.congr (f := fun y => T (D.bracket2 y * of B :)) (fun y hy => ?_)
    fun y hy => ((h y hy).2.2.2.2.2 _ (h y hy).2.1).1.symm, ?_, cl, ⟨{ξ | ∀ v ∈ Metric.sphere (0 : Vec2 D.n ℝ) 1,
      0 < v ⬝ᵥ (Lie.extendModuli D.L D.y₀ * (1 - ad D.L ℝ (fun i => (ξ i).re) ^ 2)) *ᵥ v}, ?_, ?_⟩,
    fun ξ => Lie.constrainedValue D.L D.y₀ fun i => (ξ i).re, ?_, fun y hy => ?_⟩
  · exact (ContinuousAt.comp (f := fun y => (D.bracket2 y * of B : Matrix _ _ ℂ)) ((hAnalytic2 _).2 (norm_ne_zero_iff.1
      (left_ne_zero_of_mul_eq_one (h y hy).2.2.1))).continuousAt
        (continuous_digitLinearCombo.matrix_mul continuous_const).continuousAt).continuousWithinAt
  · rw [im]
    refine (hThird.isCompact_closure.image ?_).isBounded.subset (image_mono subset_closure)
    unfold Lie.residue_partition_sum_mem Lie.monoElt permutationTags mulVec dotProduct
    fun_prop
  · have := continuous_snd.dotProduct (((continuous_const (y := Lie.extendModuli D.L D.y₀)).mul ((continuous_const (y := 1)).sub
      ((hContComp.comp (continuous_fst (Y := Vec2 D.n ℝ))).pow 2))).matrix_mulVec continuous_snd)
    exact isOpen_iff_eventually.2 fun ξ u => (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      fun v hWitness => (this.tendsto (ξ, v)).eventually_const_lt (u v hWitness)
  · rw [im]
    refine Subset.antisymm (forall_mem_image.2 fun b hb => ⟨fun v hWitness => ?_, (range_projector_iff_eigen D.mem).1.2 (adjoint_mulVec_residue hb.1)⟩)
      fun ξ ⟨u, w⟩ => ?_
    · rw [re_residue_eq]
      exact hb.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, hWitness⟩)
    obtain ⟨a, e⟩ := re_mem_pp_of_eigen2 ((range_projector_iff_eigen D.mem).1.1 w)
    refine ⟨_, ⟨a, PosDef.of_dotProduct_mulVec_pos (isHermitian_metric_correction D.mem a) fun v hWitness => ?_⟩, e⟩
    have n := norm_pos_iff.2 hWitness
    have := u (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
  · have c2 := (continuous_const (y := (1 : SquareMatrix D.n ℝ))).sub hContComp
    simp only [Lie.constrainedValue, Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, smul_mulVec]
    refine (c2.matrix_det.continuousOn.inv₀ ?_).smul
      ((c2.matrix_adjugate.mul (continuous_const.add hContComp)).matrix_mulVec continuous_const).continuousOn
    rw [im]
    rintro _ ⟨b, hb, rfl⟩
    have := hb.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, ← mul_assoc, det_mul] at this
    exact (congrArg (fun b => (1 - ad D.L ℝ b).det) (re_residue_eq _ b)).trans_ne (right_ne_zero_of_mul this)
  · obtain ⟨b, hb, rfl⟩ := hFirst.surjOn hy
    simp only [c1 b hb, re_residue_eq]

theorem holomorphic_axioms_of_frame : HolomorphicAxiomsImplication := fun fr ch D => by
  obtain ⟨B, T, d, _, -, hAnalytic2, -, h⟩ := fr D
  obtain ⟨c1, -, -, ⟨O, o, e⟩, ψ, c2, finiteness_branch_of_auxiliary_results⟩ := ch D
  have p : Differentiable ℂ fun ξ => D.pm D.y₀ *ᵥ ξ := (D.pm D.y₀).mulVecLin.toContinuousLinearMap.differentiable
  have fx : ∀ ξ ∈ D.co D.y₀ '' D.X, D.pm D.y₀ *ᵥ ξ = ξ := fun ξ u => (range_projector_iff_eigen D.mem).2 ((range_projector_iff_eigen D.mem).1.1 (e.le u).2)
  have nb : ∀ ξ ∈ D.co D.y₀ '' D.X, (fun ξ => D.pm D.y₀ *ᵥ ξ) ⁻¹' (D.co D.y₀ '' D.X) ∈ 𝓝 ξ := fun ξ u =>
    mem_of_superset ((o.preimage p.continuous).mem_nhds (mem_of_eq_of_mem (s := O) (fx ξ u) (e.le u).1))
      fun x v => e.ge ⟨v, x, rfl⟩
  refine ⟨fun g => ⟨_, fun ξ _ => ((((EntrywiseAnalyticAt.const (D.bracket2 D.y₀ * g)).mul (entrywiseAnalytic_e2 ξ)).mul (EntrywiseAnalyticAt.const (D.bracket2 D.y₀))).add
    (EntrywiseAnalyticAt.const (1 - D.bracket2 D.y₀))).det.differentiableAt.differentiableWithinAt, fun _ _ => rfl⟩,
    fun f ⟨φ, f1, f2⟩ => ⟨(f1.continuousOn.comp c1 (mapsTo_image _ _)).congr f2,
      ⟨_, fun ξ u => HermitianTransfer.DomainAnalyticity.hAnalytic2 (f1.comp p.differentiableOn (mapsTo_preimage _ _)) (nb ξ u),
        fun y hy => (f2 y hy).trans (congrArg φ (fx _ ⟨y, hy, rfl⟩).symm)⟩, fun γ a => ?_⟩, fun ι f f1 f2 => ?_⟩
  · have k := fun y hy => (h _ (a.2.le ⟨y, hy, rfl⟩)).2.2.2.2.2 _ (frame_of_aut a (h y hy).1)
    refine ⟨_, f1.comp (f := fun ξ => T (hgZero2 ℂ γ * (D.e2 ξ * of B) :)) (forall_mem_image.2 fun y hy => ?_)
      (forall_mem_image.2 fun y hy => ⟨_, a.2.le ⟨y, hy, rfl⟩, (k y hy).1.symm⟩),
      fun y hy => (f2 _ (a.2.le ⟨y, hy, rfl⟩)).trans (congrArg φ (k y hy).1.symm)⟩
    obtain ⟨u, u0, -, u1⟩ := (k y hy).2
    exact (AnalyticAt.comp (f := fun ξ i j => (hgZero2 ℂ γ * (D.e2 ξ * of B)) i j) ((hAnalytic2 _).2 (u1.trans_ne u0))
      ((EntrywiseAnalyticAt.const _).mul ((entrywiseAnalytic_e2 _).mul (EntrywiseAnalyticAt.const _))).stack).differentiableAt.differentiableWithinAt
  · choose φ f1 hCombined3 using f1
    refine ⟨fun ξ => ∑' i, φ i (D.pm D.y₀ *ᵥ ξ), fun ξ u => ?_, fun y hy => tsum_congr fun i =>
      (hCombined3 i y hy).trans (congrArg _ (fx _ ⟨y, hy, rfl⟩).symm)⟩
    obtain ⟨w, hWidthBound, periodVector3⟩ := f2 (1 + (‖ψ (D.pm D.y₀ *ᵥ ξ)‖ + 1))
    refine (HermitianTransfer.DomainAnalyticity.analytic_at_tsum_of_summable_bound (fun i => ((f1 i).comp p.differentiableOn (mapsTo_preimage _ _)).mono inter_subset_left)
      (inter_mem (nb ξ u) (((c2.comp p.continuous.continuousOn (mapsTo_preimage _ _)).continuousAt
        (nb ξ u)).norm.eventually_le_const (lt_add_one _))) hWidthBound ?_).differentiableAt.differentiableWithinAt
    rintro i x ⟨⟨y, hy, v⟩, b⟩
    refine (congrArg norm ((hCombined3 i y hy).trans (congrArg _ v)).symm).trans_le (periodVector3 i y hy (add_le_add_right ?_ _))
    exact (congrArg norm ((finiteness_branch_of_auxiliary_results y hy).symm.trans (congrArg ψ v))).trans_le b

end PureShimura2.HasLocalProductExpansion
