/- Reading edition
Shows theta functions at Kronecker-expanded period matrices factor as products, computes
determinants, and transfers intertwining relations between period columns, block matrices
and their Kronecker expansions.
-/

import P.PureShimura.T.ThetaNonvanishingAndRationalCasts
import P.PureShimura.S.SpectralAndBlockMatrixLemmas
import P.PureShimura.K.KroneckerAmplificationOfSiegelData
import P.Siegel.M.MatrixCastAndRealSpan

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.T
open Matrix Complex Siegel2
open Siegel2.GaloisActionOnDomainPoints hiding hMem8 realSquareMatrix matrixCentralizer
open W (IsBoundedAlgebraic HasBoundedRepresentative)
open W.CramerKernelSpan HasPermutationExpansion
open Polynomial (aeval)
variable {g G r : ℕ} {τ τ' : CoordinateFamily g} (ε : Fin G ≃ Fin g × Fin r)

theorem theta_kronecker_prod (hτ : τ ∈ siegelProof g) (y : SymplecticIndex G → ℂ) : complexEquality (tensorEmbed ε ℂ τ) y = ∏ k, complexEquality τ (valClosure (hIdem4 ε) y k) := by
  let e : (Fin G → ℤ) ≃ (Fin r → Fin g → ℤ) := ⟨valClosure ε, fun n i => n (ε i).2 (ε i).1, fun n => by ext; simp [valClosure],
    fun n => by ext; simp [valClosure]⟩
  simp only [complexEquality]
  rw [← (tsum_prod_eq_prod_tsum5 _ fun k => summable_norm_term2 hτ (valClosure (hIdem4 ε) y k)).2, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [term, ← ex_sum_eq_prod, dot_product_eq_sum_slices ε, slice_mul_vec_tensor_embed, Finset.sum_add_distrib, Finset.sum_div]
  rfl
theorem theta_const_kronecker_prod (hτ : τ ∈ siegelProof g) (M : ℕ) (c : LayeredIndex G M) : thetaConstantAtLevel M (tensorEmbed ε ℂ τ) c = ∏ k, thetaConstantAtLevel M τ (valClosure (hIdem4 ε) c k) := by
  simp only [thetaConstantAtLevel, epsilon_eq_first_offset_mul_ratio, theta_kronecker_prod ε hτ]
  rfl
theorem kronecker_eq_block_diagonal {ι κ μ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [CommRing R]
    (e : μ ≃ ι × κ) (A : Matrix ι ι R) : tensorEmbed e R A = shiftedVertexProduct e R (diagonal fun _ => A) := by
  ext i j
  rw [tensor_embed_apply, shiftedVertexProduct_apply, diagonal_apply]
  split_ifs <;> rfl
theorem det_kronecker_pow (A : CoordinateFamily g) : (tensorEmbed ε ℂ A).det = A.det ^ r := by
  rw [generatorPencil_eq_kronecker_submatrix, det_submatrix_equiv_self, det_kronecker]
  simp

def blockProjectionMatrix (τ : CoordinateFamily g) : MatrixFamily g ℂ := fromBlocks 0 τ 0 1
theorem block_intertwine_of_period {X : MatrixFamily g ℂ} {W : CoordinateFamily g} (h : X * periodGraphInclusion τ = periodGraphInclusion τ' * W) : X * blockProjectionMatrix τ = blockProjectionMatrix τ' * fromBlocks 0 0 0 W := by
  rw [blockProjectionMatrix, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← periodGraphInclusion, h, periodGraphInclusion, fromRows_mul, fromRows_zero, Matrix.mul_zero,
    ← fromRows_zero, fromCols_fromRows_eq_fromBlocks, blockProjectionMatrix, fromBlocks_multiply]
  simp
theorem period_intertwine_of_block {X Y : MatrixFamily g ℂ} (h : X * blockProjectionMatrix τ = blockProjectionMatrix τ' * Y) : X * periodGraphInclusion τ = periodGraphInclusion τ' * Y.toBlocks₂₂ := by
  rw [blockProjectionMatrix, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← periodGraphInclusion, ← fromBlocks_toBlocks Y, blockProjectionMatrix, fromBlocks_multiply,
    ← fromCols_fromRows_eq_fromBlocks, fromCols_ext_iff] at h
  rw [h.2, periodGraphInclusion, fromRows_mul]
  simp
theorem kronecker_block_embed (τ : CoordinateFamily g) : tensorEmbed (hIdem4 ε) ℂ (blockProjectionMatrix τ) = blockProjectionMatrix (tensorEmbed ε ℂ τ) := by rw [blockProjectionMatrix, tensor_embed_from_blocks, map_zero, map_one, blockProjectionMatrix]
theorem kronecker_intertwine {X : MatrixFamily g ℂ} {W : CoordinateFamily g} (h : X * periodGraphInclusion τ = periodGraphInclusion τ' * W) :
    tensorEmbed (hIdem4 ε) ℂ X * periodGraphInclusion (tensorEmbed ε ℂ τ) = periodGraphInclusion (tensorEmbed ε ℂ τ') * tensorEmbed ε ℂ W := by
  have := congrArg (tensorEmbed (hIdem4 ε) ℂ) (block_intertwine_of_period h)
  rw [map_mul, map_mul, kronecker_block_embed, kronecker_block_embed, tensor_embed_from_blocks] at this
  exact period_intertwine_of_block this
theorem period_mul_cancel {W W' : CoordinateFamily g} (h : periodGraphInclusion τ * W = periodGraphInclusion τ * W') : W = W' := by
  simpa [periodGraphInclusion, fromRows_mul] using congrArg toRows₂ h
theorem bounded_theta_action_matrices {α : MatrixFamily g ℚ} {Δ : CoordinateFamily g} (h : hMem8 α * periodGraphInclusion τ = periodGraphInclusion τ' * Δ) (h0 : Δ.det ≠ 0) :
    rationalSymplecticAction α τ = τ' ∧ (hMem8 α).toBlocks₂₁ * τ + (hMem8 α).toBlocks₂₂ = Δ := by
  rw [← fromBlocks_toBlocks (hMem8 α), periodGraphInclusion, periodGraphInclusion, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul] at h
  refine ⟨?_, h.2⟩
  change ((hMem8 α).toBlocks₁₁ * τ + (hMem8 α).toBlocks₁₂) * ((hMem8 α).toBlocks₂₁ * τ + (hMem8 α).toBlocks₂₂)⁻¹ = _
  rw [h.1, h.2, mul_nonsing_inv_cancel_right _ _ h0.isUnit]
theorem dual_period_intertwine (h : τ.IsSymm) (h' : τ'.IsSymm) {X : MatrixFamily g ℂ} {Λ : CoordinateFamily g} (e : periodGraphQuotient τ' * X = Λ * periodGraphQuotient τ) :
    -(J (Fin g) ℂ * Xᵀ * J (Fin g) ℂ) * periodGraphInclusion τ' = periodGraphInclusion τ * Λᵀ ∧ ∃ W : CoordinateFamily g, X * periodGraphInclusion τ = periodGraphInclusion τ' * W := by
  have k : ∀ σ : CoordinateFamily g, σ.IsSymm → J (Fin g) ℂ * (periodGraphQuotient σ)ᵀ = periodGraphInclusion σ := fun σ h => by
    rw [periodGraphQuotient, transpose_fromCols, J, fromBlocks_mul_fromRows, periodGraphInclusion, transpose_neg, h.eq]
    simp
  refine ⟨?_, (X * periodGraphInclusion τ).toRows₂, ?_⟩
  · rw [← k _ h', ← Matrix.mul_assoc, neg_mul, mul_assoc, J_squared, mul_neg, neg_neg, mul_one, Matrix.mul_assoc,
      ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc, k _ h]
  · have : periodGraphQuotient τ' * (X * periodGraphInclusion τ) = 0 := by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows]
      simp
    generalize X * periodGraphInclusion τ = Y at this ⊢
    rw [← fromRows_toRows Y, periodGraphQuotient, fromCols_mul_fromRows, Matrix.one_mul, neg_mul, add_neg_eq_zero] at this
    refine Eq.trans ?_ (fromRows_mul _ _ _).symm
    rw [Matrix.one_mul, ← this, fromRows_toRows]

theorem exists_symplectic_map_tensorEmbed (F F' : MatrixFamily g ℤ) (hF : F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ)) (d0 : F'.det ≠ 0) {Λ W : CoordinateFamily g}
    (h1 : GaloisActionOnDomainPoints.hMem8 F' * periodGraphInclusion τ' = periodGraphInclusion τ * Λ) (h2 : GaloisActionOnDomainPoints.hMem8 F * periodGraphInclusion τ = periodGraphInclusion τ' * W) (h3 : (Λ * W).det ≠ 0)
    (T : SquareMatrix r (Polynomial ℤ)) {q : ℕ} (hq : 0 < q) (t1 : Tᵀ = T) (t2 : (T * T).map (aeval (F' * F)) = diagonal fun _ => q ^ 2 • (F' * F)) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, (∀ i j, (α i j).den ∣ q * F'.det.natAbs) ∧ rationalSymplecticAction α (tensorEmbed ε ℂ τ) = tensorEmbed ε ℂ τ' ∧
      (Λ.det ^ r * ((hMem8 α).toBlocks₂₁ * tensorEmbed ε ℂ τ + (hMem8 α).toBlocks₂₂).det) ^ 2 = (Λ * W).det ^ r := by
  have hIntertwine : GaloisActionOnDomainPoints.hMem8 (F' * F) * periodGraphInclusion τ = periodGraphInclusion τ * (Λ * W) := by
    rw [map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have f1 : F * J (Fin g) ℤ = J (Fin g) ℤ * F'ᵀ := by
    simp only [hF, transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, ← mul_assoc,
      J_squared, one_mul]
  have hSymplectic : F' * F * J (Fin g) ℤ = J (Fin g) ℤ * (F' * F)ᵀ := by
    rw [transpose_mul, mul_assoc, f1, ← mul_assoc, ← mul_assoc, hF, neg_mul, mul_assoc _ (J _ _), J_squared, mul_neg, neg_neg,
      mul_one]
  obtain ⟨U, hU⟩ : ∃ U, U = shiftedVertexProduct (hIdem4 ε) ℤ (T.map (aeval (F' * F))) := ⟨_, rfl⟩
  have u1 : U * U = (q : ℤ) ^ 2 • tensorEmbed (hIdem4 ε) ℤ (F' * F) := by
    rw [hU, ← map_mul, ← Matrix.map_mul, t2, ← kronecker_eq_block_diagonal, ← map_smul, ← Nat.cast_pow, natCast_zsmul]
  have hJComm : J (Fin G) ℤ * Uᵀ = U * J (Fin G) ℤ := by
    have : Uᵀ = shiftedVertexProduct (hIdem4 ε) ℤ (T.map (aeval (F' * F)ᵀ)) := by
      ext i j
      rw [hU, transpose_apply, shiftedVertexProduct_apply, shiftedVertexProduct_apply, map_apply, map_apply, ← aeval_transpose, transpose_apply, ← transpose_apply T, t1]
    rw [this, hU, ← tensor_embed_symplectic_form ε, kronecker_eq_block_diagonal, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, aeval_mul_comm_of_intertwine hSymplectic]
  obtain ⟨Y, hYEq⟩ : ∃ Y : CoordinateFamily G, GaloisActionOnDomainPoints.hMem8 U * periodGraphInclusion (tensorEmbed ε ℂ τ) = periodGraphInclusion (tensorEmbed ε ℂ τ) * Y := by
    refine ⟨_, period_intertwine_of_block (Y := shiftedVertexProduct (hIdem4 ε) ℂ (T.map (aeval (fromBlocks 0 0 0 (Λ * W))))) ?_⟩
    have : GaloisActionOnDomainPoints.hMem8 U = shiftedVertexProduct (hIdem4 ε) ℂ (T.map (aeval (GaloisActionOnDomainPoints.hMem8 (F' * F)))) := by
      ext i j
      rw [hU, GaloisActionOnDomainPoints.intToComplex_apply, shiftedVertexProduct_apply, shiftedVertexProduct_apply, map_apply, map_apply, ← GaloisActionOnDomainPoints.intToComplex_apply, map_aeval11]
    rw [this, ← kronecker_block_embed, kronecker_eq_block_diagonal, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, aeval_mul_comm_of_intertwine (block_intertwine_of_period hIntertwine)]
  have u4 : Y * Y = (q : ℂ) ^ 2 • tensorEmbed ε ℂ (Λ * W) := period_mul_cancel (τ := tensorEmbed ε ℂ τ) (by
    rw [← Matrix.mul_assoc, ← hYEq, Matrix.mul_assoc, ← hYEq, ← Matrix.mul_assoc, ← map_mul, u1, GaloisActionOnDomainPoints.complexMatrix_smul, complex_matrix_tensor_embed, Matrix.smul_mul,
      kronecker_intertwine ε hIntertwine, Matrix.mul_smul]
    norm_cast)
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have d1 : (F'.det : ℂ) ≠ 0 := by exact_mod_cast d0
  have hDetNeZero : (tensorEmbed ε ℂ Λ).det ≠ 0 := by rw [det_kronecker_pow]; exact pow_ne_zero _ (left_ne_zero_of_mul (det_mul Λ W ▸ h3))
  have e1 : (Λ.det ^ r * ((q : ℂ)⁻¹ • ((tensorEmbed ε ℂ Λ)⁻¹ * Y)).det) ^ 2 = (Λ * W).det ^ r := by
    rw [← det_kronecker_pow ε, ← det_mul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ hDetNeZero.isUnit, sq, ← det_mul, smul_mul_smul_comm, u4,
      smul_smul, ← det_kronecker_pow ε]
    congr 1
    convert one_smul ℂ _
    field_simp
  obtain ⟨a1, a2⟩ := bounded_theta_action_matrices (α := ((q * F'.det : ℤ) : ℚ)⁻¹ • intToRat (tensorEmbed (hIdem4 ε) ℤ F'.adjugate * U)) (τ := tensorEmbed ε ℂ τ)
    (τ' := tensorEmbed ε ℂ τ') (Δ := (q : ℂ)⁻¹ • ((tensorEmbed ε ℂ Λ)⁻¹ * Y)) (by
      rw [complexMatrix_smul, complexMatrix_intCast, map_mul, Matrix.smul_mul, Matrix.mul_assoc, hYEq, ← mul_nonsing_inv_cancel_left _ Y hDetNeZero.isUnit,
        ← Matrix.mul_assoc (periodGraphInclusion _), ← kronecker_intertwine ε h1, ← complex_matrix_tensor_embed, ← Matrix.mul_assoc, ← Matrix.mul_assoc (GaloisActionOnDomainPoints.hMem8 _), ← map_mul, ← map_mul,
        adjugate_mul, map_smul, map_one, GaloisActionOnDomainPoints.complexMatrix_smul, map_one, nonsing_inv_mul_cancel_left _ _ hDetNeZero.isUnit, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
      congr 1
      generalize F'.det = d at d1
      push_cast
      field_simp) (fun h0 => pow_ne_zero r h3 (by rw [← e1, h0]; simp))
  refine ⟨_, SymplecticGroup.mem_iff.2 ?_, fun i j => ?_, a1, a2 ▸ e1⟩
  · have : tensorEmbed (hIdem4 ε) ℤ F'.adjugate * U * J (Fin G) ℤ * (tensorEmbed (hIdem4 ε) ℤ F'.adjugate * U)ᵀ = (q * F'.det : ℤ) ^ 2 • J (Fin G) ℤ := by
      rw [transpose_mul, ← mul_assoc, mul_assoc _ _ Uᵀ, hJComm, ← mul_assoc, mul_assoc _ U U, u1, ← tensor_embed_symplectic_form ε, tensor_embed_transpose, ← map_smul, ← map_mul,
        ← map_mul, ← map_mul, ← map_smul, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, f1, mul_assoc, ← transpose_mul, adjugate_mul, transpose_smul,
        transpose_one, mul_smul_comm, mul_one, smul_smul, smul_smul]
      congr 2
      ring
    have n0 : ((q * F'.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (Int.natCast_ne_zero.2 hq.ne') d0
    rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← intToRat_J, ← ratCast_transpose, ← rat_matrix_mul, ← rat_matrix_mul, this, intToRat_smul,
      smul_smul, smul_smul, Int.cast_pow]
    convert one_smul ℚ _
    field_simp
  · rw [Matrix.smul_apply, intToRat, map_apply, smul_eq_mul, ← div_eq_inv_mul, Rat.intCast_div_eq_divInt]
    simpa [Int.natAbs_mul] using Int.natCast_dvd.1 (Rat.den_dvd _ (q * F'.det))

theorem first_joint_of_inputs : LinearDescentAssembly := fun exceptionRateNNReal cf g => by
  obtain ⟨c₀, r, hExponentSpec, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, exceptionRateNNReal⟩ := exceptionRateNNReal (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, exceptionRateNNReal⟩ := exceptionRateNNReal M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3), fun τ hτ τ' hτ' φ N B Λ hB ⟨hGenericFiber, ⟨q₀, q0, hSelf, hq⟩, hAscending, hLiftId⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : intToRat F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := dual_period_intertwine hτ.1 hτ'.1 (X := GaloisActionOnDomainPoints.hMem8 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← complexMatrix_intCast, hF, complexMatrix_smul, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : GaloisActionOnDomainPoints.hMem8 F' * periodGraphInclusion τ' = periodGraphInclusion τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, hTauCondition, hTauSpec, -⟩ := (complex_structure_properties g).1 τ hτ
    obtain ⟨-, hOtherTauCondition, hOtherTauSpec, -⟩ := (complex_structure_properties g).1 τ' hτ'
    have c1 : GaloisActionOnDomainPoints.realSquareMatrix F * hcLe2 τ = hcLe2 τ' * GaloisActionOnDomainPoints.realSquareMatrix F := by rw [← toR_intCast_eq_real, hF, toR_smul, smul_mul_assoc, mul_smul_comm, hLiftId]
    have c2 : extendModuli τ * GaloisActionOnDomainPoints.realSquareMatrix (F' * F) = (GaloisActionOnDomainPoints.realSquareMatrix F)ᴴ * extendModuli τ' * GaloisActionOnDomainPoints.realSquareMatrix F := by
      rw [extendModuli, extendModuli, ← eq_neg_of_add_eq_zero_left hTauCondition, ← eq_neg_of_add_eq_zero_left hOtherTauCondition, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, realCast_J, intToReal_transpose]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have hRealDetNeZero : (GaloisActionOnDomainPoints.realSquareMatrix F).det ≠ 0 := by
      rw [← toR_intCast_eq_real, hF, toR_smul, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [hGenericFiber, q0.ne']
    obtain ⟨k1_2, k2, hLower8⟩ := spec hTauSpec (c2 ▸ hOtherTauSpec.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 hRealDetNeZero.isUnit))) x (by convert hx using 2; exact ofReal_realMatrix _)
    refine ⟨k1_2, k2, hLower8.trans ?_⟩
    have : (intToRat (F' * F)).trace = q₀ ^ 2 * symplecticTrace φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, intToRat_smul, rat_matrix_mul, rat_matrix_mul, rat_matrix_mul, ratCast_transpose, intToRat_J, hF, symplecticTrace]
      simp
      ring
    rw [← toR_intCast_eq_real, ThetaAndLieBounds.T.trace_to_real2, this]
    have : (q₀ : ℚ) ^ 2 * symplecticTrace φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left hAscending (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have hSpectrumNonzeroNormLe : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨k1_2, k2, hLower8⟩ := sp x hx
    exact ⟨fun h => by simp [h] at k2, by rwa [← abs_re_eq_norm.2 k1_2, abs_of_pos k2]⟩
  obtain ⟨d1, -, d2⟩ := det_isIntegral_bound _ _ hSpectrumNonzeroNormLe subset_rfl
  obtain ⟨e1, e2, hEProp⟩ := det_isIntegral_bound _ (((q₀ : ℂ) • Λ)ᵀ * W) hSpectrumNonzeroNormLe fun x hx => by
    obtain ⟨v, v0, hEigenvectorEq⟩ := norm_charpoly_root_le.1 hx
    refine norm_charpoly_root_le.2 ⟨periodGraphInclusion τ *ᵥ v, fun h => v0 (funext fun i => by simpa [periodGraphInclusion] using congrFun h (.inr i)), ?_⟩
    change GaloisActionOnDomainPoints.hMem8 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, hEigenvectorEq, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, hAlphaSpec⟩ := exists_symplectic_map_tensorEmbed ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ siegelProof g, ∀ i : LayeredIndex g M, thetaConstantAtLevel M (tensorEmbed ε ℂ σ) (fun j => i (hIdem4 ε j).1) = thetaConstantAtLevel M σ i ^ r := fun σ h i => by
    rw [theta_const_kronecker_prod ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [valClosure])
  obtain ⟨-, t, t0, ht⟩ := (exceptionRateNNReal _ (tensor_embed_mem_siegel ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [theta_const_kronecker_prod ε hτ, Finset.prod_mul_distrib] using
        abelianProd Finset.univ _ (fun _ => B) fun k _ => hs (valClosure (hIdem4 ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((hMem8 α).toBlocks₂₁ * tensorEmbed ε ℂ τ + (hMem8 α).toBlocks₂₂).det = Δ at hAlphaSpec ht
  rw [det_transpose, det_smul, Fintype.card_fin] at hAlphaSpec
  have hNNonneg : (0 : ℝ) ≤ N := N.cast_nonneg
  have hTwoLeBase : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans hTwoLeBase
  have hCubeAddTwoLeBaseCube : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have hCombinedPowerBound : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have hScaledDetLePow : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have hBaseLePow := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have hLinearSumLePow : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (doubleCoverPoly _ _ hTwoLeBase)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) hBaseLePow) (r.cast_nonneg (α := ℝ))]
    have hPoweredSumLePow := (pow_le_pow_left₀ (by positivity) hLinearSumLePow c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have hCubicTermLePow := hCubeAddTwoLeBaseCube.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (doubleCoverPoly _ _ hTwoLeBase)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hPoweredSumLePow
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) hExponentSpec
  have hDeltaNeZero : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← hAlphaSpec, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => bounded_of_pow_bounded hExponentSpec (by positivity) (mono ?_ hCombinedPowerBound)⟩
  · rw [h, zero_pow hExponentSpec.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, hDeltaNeZero, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ)) (natPow_isBoundedAlgebraic q₀ (g * r)) ?_) (ht (.inr fun j => i (hIdem4 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hSelf.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)
  · convert mul (bounded_of_pow_bounded (B := (g * r : ℕ) * (N ^ 3 : ℕ)) two_pos (by positivity)
      (hAlphaSpec.symm ▸ mono (pow ⟨e2, fun σ => (hEProp σ).trans (pow_le_exp_mul2 _ _)⟩ r) ?_))
      (ht (.inl fun j => i (hIdem4 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · rw [Fintype.card_fin, Nat.cast_mul, mul_left_comm, mul_assoc]

end PureShimura2.SubdataAndModularForms.T
