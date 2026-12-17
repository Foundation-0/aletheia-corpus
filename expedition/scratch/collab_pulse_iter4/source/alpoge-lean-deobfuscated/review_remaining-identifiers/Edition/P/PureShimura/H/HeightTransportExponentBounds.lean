/- Reading edition
Provides elementary power comparisons and composition of bounded embeddings, then
assembles them to show height-dominated families transfer with exponents polynomial in the
bound.
-/

import P.PureShimura.S.SubalgebraInvolutionTransport

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SameWeightHeightLe
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A PureShimura2.SubdataAndModularForms.U PureShimura2.ModularFunctionBounds.GaloisTransferData Submodule
open scaleFactor5.SpanProjection (IsAdCompatible basePoint_mem restrictedStabilizer hxBound3)
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn FrameworkConditions approxClosure)
open N.A (cartanInnerProduct IsZeroWeightSupported cartanForm_smul)
open N.NilpotentOrbitDegeneration (killingBilin twistTerm mk_eq_of_eventuallyEq)
open NormedSpace (exp)
open scoped N.NilpotentOrbitDegeneration
theorem le_pow_of_le_exponent {W a : ℕ} (t : 2 ≤ W) {i : ℕ} (l : a ≤ i) : a ≤ W ^ i := Nat.lt_two_pow_self.le.trans
  ((Nat.pow_le_pow_left t a).trans (Nat.pow_le_pow_right (by omega) l))
theorem pow_le_pow_of_le3 {W i j : ℕ} (t : 2 ≤ W) (l : i ≤ j) : W ^ i ≤ W ^ j := Nat.pow_le_pow_right (by omega) l
theorem exists_uniform_embedding_bound (overflow_le_bucket_capacity : F.SpecialLieStructure) (sp : LinearGroup.BoundedSymplecticDiagonalization) (w : boundedBasisAndDisplacement) (h : nearbyBoundedFixedPoint) {D₀ H₀ : Datum2} {t₀ φ₀ backMap c₀ q} (Y : EmbeddingData D₀ H₀ t₀ φ₀ backMap c₀ q) (tt : t₀ * t₀ = 1)
    (s₀ : isIrreducibleDatum D₀) (n : ℕ) : ∃ k, ∀ W D ι l, withinBounds n W D → AdmissibleExtension D₀ D ι W W → Intertwines3 ι l t₀ → ∃ H φ ψ ι',
      BoundedEmbeddingData n (W ^ k) D H l φ ψ (realMatrix ι *ᵥ c₀) q ∧ φ * ι' = ι * φ₀ ∧ AdmissibleExtension H₀ H ι' (W ^ k) (W ^ k) := by
  by_cases h₀ : ∀ ω ∈ boundedIntegralGeneratorData D₀, ω * t₀ = t₀ * ω
  swap
  · exact ⟨0, fun W D ι l _ b x => (h₀ (x.stabilizer_proj_eq_of_cond_indep b s₀)).elim⟩
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨R, z⟩, ⟨M, d₀⟩, ⟨finiteness_branch_of_auxiliary_results, h⟩, scaleIndex, w⟩ := GaloisTransferData.ext s₀ h₀, GaloisTransferData.ext s₀ Y.componentInterval, Y.xs2, exists_denom_bound φ₀, exists_reduced_point2 h n, hbStep w n
  obtain ⟨i, hQAndInvLe, hSumLeIndex⟩ : ∃ i : ℕ, (q ≤ i ∧ q⁻¹ ≤ i) ∧ 3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R)) ≤ i :=
    ⟨max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) _, ⟨Nat.ceil_le.1 (by omega), Nat.ceil_le.1 (by omega)⟩, le_max_right _ _⟩
  refine ⟨i * ((3 + (finiteness_branch_of_auxiliary_results + 1) * (scaleIndex + 1)) * (n * n + n + 1)), fun W D ι l o b xl => ?_⟩
  have t := o.2.2.2
  obtain ⟨⟨l', a1, a2, a3⟩, π, p1, p2, hPiSpec⟩ := e1 D ι W W b, e2 D ι W W b
  obtain rfl := Intertwines3.eq b xl ⟨a1, a2⟩ rfl
  obtain ⟨H, φ, ψ, rfl, f1, d1, sat, hm, hPhiAux, hPsiAux⟩ := exists_sub_datum_embedding Y tt b xl ⟨p1, p2⟩ overflow_le_bucket_capacity sp
  obtain ⟨Λ, e, hLambdaAux⟩ := exists_transported_embedding Y tt s₀ o.2.1 b xl ⟨p1, p2⟩ f1 hm hPhiAux hPsiAux
  have u : ∀ c, (W + 2) ^ c ≤ W ^ (3 * c) := pow_le_pow_bound (b := 0) t le_rfl W.zero_le
  have hIndexLePow : (i : ℚ) ≤ (W ^ i : ℕ) := Nat.cast_le.2 (le_pow_of_le_exponent t le_rfl)
  have dl := denomBound_mono a3 ((u _).trans (pow_le_pow_of_le3 (j := i) t (by omega)))
  have dp := denomBound_mono (sat _ _ _ hPiSpec) ((u _).trans (pow_le_pow_of_le3 (j := i) t (by omega)))
  have hSatBound := denomBound_mono (sat _ _ _ (e ▸ denomBound_mul b.1 d₀)) (((Nat.mul_le_mul_left W (le_pow_of_le_exponent t le_rfl)).trans_eq (pow_succ' W M).symm).trans
    (pow_le_pow_of_le3 (j := i) t (by omega)))
  have hOneLeQMulPow := (inv_le_iff_one_le_mul₀ Y.q0).1 (hQAndInvLe.2.trans hIndexLePow)
  have hMulVecMemSpan : realMatrix ι *ᵥ c₀ ∈ span ℝ (scaledOrbitSet D l (W ^ i)) := (span_le (p := comap (realMatrix ι).mulVecLin (span ℝ (scaledOrbitSet D l (W ^ i))))).2 (by
    rintro _ ⟨⟨a, rfl⟩, a1, a2⟩
    obtain ⟨k, hK6, hKBound, d⟩ := denomBound_exists_scaled_lift b.1
    have a3 := transport_mem_fixed_centralizer tt b xl a1
    have m := Y.mem_hom_iff_intertwines basePoint_mem
    have v := pairForm_scaled_transport s₀ o.2.1 b (realMatrix φ₀ *ᵥ H₀.y₀ + c₀) (frameZeroSet a)
    have m' := (height_bound_of_offdiag (b.2.2.2.1 _ m.1)).nonneg8 (realMatrix ι *ᵥ frameZeroSet a)
    rw [domainPairMatrix_eq_quadForm, domainPairMatrix_eq_quadForm, localForm_eq_neg_killing_of_commute (v := frameZeroSet a) (a1.2 _ m.2)] at v
    change realMatrix ι *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) ∈ span ℝ _
    refine (smul_mem_iff _ (Nat.cast_ne_zero.2 hK6.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(d a).imp fun z e => (congrArg countable_algebraicClosure_rat e).trans
      ((ratCast_smul _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (realMatrix_mulVec_cast ι _).symm)), smul_mem _ _ a3, ?_⟩)
    refine ((localForm_eq_neg_killing_of_commute ((smul_mem _ (k : ℝ) a3).2 _ ((cast_mulVec_intertwine xl.1 _).trans (congrArg _ m.2)))).symm.trans (cartanForm_smul _ _)).trans_le ?_
    rw [Nat.cast_pow]
    exact (mul_le_pow_add5 o.eq_zero_of_zsmul_eq_zero (sq_le_pow_double o.eq_zero_of_zsmul_eq_zero k.cast_nonneg ((Nat.cast_le.2 hKBound).trans_eq (pow_one _).symm)) ((le_mul_of_one_le_left m'
      (Nat.one_le_cast.2 (hNormLeR s₀))).trans (v.trans_le ((mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)).trans
      (mul_le_pow_add5 o.eq_zero_of_zsmul_eq_zero (natCast_le_pow2 o.1 o.eq_zero_of_zsmul_eq_zero) (natCast_le_pow2 le_rfl o.eq_zero_of_zsmul_eq_zero) R.cast_nonneg)))) m').trans (pow_le_pow_of_le6 o.eq_zero_of_zsmul_eq_zero (by omega))) z
  replace o := o.mono (Nat.le_self_pow (by omega : i ≠ 0) W)
  replace hIndexLePow := hQAndInvLe.1.trans hIndexLePow
  rw [pow_mul]
  generalize W ^ i = W at o hIndexLePow dl dp hSatBound hOneLeQMulPow hMulVecMemSpan
  obtain ⟨x, m, hXSpec⟩ := h W D l _ o Λ.i dl (EmbeddingData.mem_hom_iff_intertwines Λ basePoint_mem)
  obtain ⟨P, B⟩ := w D _ x (o.mono (Nat.le_self_pow finiteness_branch_of_auxiliary_results.succ_ne_zero W)) hXSpec
  obtain ⟨y, m', rfl⟩ := EmbeddingData.exists_preimage_of_fixed Λ m.1 m.2
  obtain ⟨k, hK6, down2⟩ := EmbeddingData.down2 Λ dp hOneLeQMulPow m'
  have hWLePow := Nat.le_self_pow (by omega : 3 + (finiteness_branch_of_auxiliary_results + 1) * (scaleIndex + 1) ≠ 0) W
  have hn : H.n ≤ n := (Λ.S.hom.2.1.ge.trans (rank_le_height _)).trans o.1
  have hAuxEstimate := (additional_joint_input_proof hn (o.2.2.2.trans hWLePow) m' fun u _ => by
    rw [Nat.cast_pow, pow_add, pow_mul, ← Nat.cast_pow W (finiteness_branch_of_auxiliary_results + 1), ← smul_mem_iff _ hK6, ← EmbeddingData.trace_duality_and_real_span Λ u]
    exact span_mono (Set.image_subset_iff.2 fun v a => by exact down2 _ v a) (apply_mem_span_image_of_mem_span (k • (realMatrix ψ).mulVecLin)
      (span_boxRow_of_reduction B (mem_top (x := realMatrix φ *ᵥ u))))).trans
    (Nat.cast_le.2 (pow_le_pow_of_le3 (o.2.2.2.trans hWLePow) (Nat.le_succ _)))
  replace hWLePow := hWLePow.trans (Nat.le_self_pow (n * n + n).succ_ne_zero _)
  rw [pow_mul]
  exact ⟨H, φ, ψ, _, ⟨Λ, o.mono hWLePow, ⟨hn, Λ.S.hom.1, hAuxEstimate, o.2.2.2.trans hWLePow⟩, d1, sat _ _, denomBound_mono dp hWLePow, denomBound_mono dl hWLePow,
    hIndexLePow.trans (Nat.cast_le.2 hWLePow), hOneLeQMulPow.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hWLePow) Y.q0.le), span_bounded_mono hWLePow hMulVecMemSpan⟩, e,
    hLambdaAux _ _ (denomBound_mono hSatBound hWLePow) hAuxEstimate⟩
theorem compose_bounded_embedding {D₀ D : Datum2} {ι α} {N X B W : ℕ} (b : AdmissibleExtension D₀ D ι N X) (a : D.EquivariantBasisChanges D α) (c : ∀ ω ∈ boundedIntegralGeneratorData D, ω * α = α * ω) (d : hasBoundedDenominator B α)
    (l : B * N ≤ W) (l' : X ≤ W) : AdmissibleExtension D₀ D (α * ι) W W := ⟨denomBound_mono (denomBound_mul d b.1) l,
  growthRate.2 fun u v e => growthRate.1 b.2.1 (growthRate.1 a.1 (by simpa only [mulVec_mulVec] using e)), fun x => by
    rw [Matrix.mul_assoc, b.2.2.1, ← Matrix.mul_assoc, a.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
  fun y m => ((mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (ratMatrixToReal_mul α ι).symm) ▸ a.2.2.2 _ (b.2.2.2.1 y m) :),
  b.2.2.2.2.1.trans (Nat.cast_le.2 l'), fun v _ => by
    rw [← one_mulVec v, ← mul_inv_cancel2 a, ← mulVec_mulVec]
    refine mem_comap.1 (gen b (P := comap α.mulVecLin _) (fun ω w x => ?_) (α⁻¹ *ᵥ v))
    exact mem_comap.2 (subset_span ⟨ω, x, w, by simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, c ω w]⟩)⟩
theorem hStepBound19 (overflow_le_bucket_capacity : F.SpecialLieStructure) (sp : LinearGroup.BoundedSymplecticDiagonalization) (w : boundedBasisAndDisplacement) (z : boundedIntegralKernelStatement) (cn : SmallPointGapAndCounting) (h : nearbyBoundedFixedPoint) : subdatumConstruction := fun D₀ t₀ H₀ φ₀ c₀ s₀ i₀ tt S n => by
  obtain ⟨q, q0, k⟩ := S.killingMatrix2
  have Y : EmbeddingData D₀ H₀ t₀ φ₀ ((q • killingMatrix2 H₀.L ℚ)⁻¹ * (φ₀ᵀ * killingMatrix2 D₀.L ℚ)) c₀ q := ⟨S, i₀, q0, k, mul_nonsing_inv_cancel_left _ _ (by
    rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ q0.ne') (killing_det_ne_zero H₀.mem)).isUnit)⟩
  obtain ⟨⟨c1, a⟩, ⟨c2, b⟩, finiteness_branch_of_auxiliary_results, c⟩ := exists_uniform_embedding_bound overflow_le_bucket_capacity sp w h Y tt s₀ n, stepIndex w h cn n, height_bound_of_coordinate_selection w z n
  refine ⟨(2 * c1 + 1) * (c2 + finiteness_branch_of_auxiliary_results + 1), q, fun D ι X t B α l s o e x i f => ?_⟩
  have g := commute_of_cast_mem i.2.1
  have t2 := Nat.le_self_pow two_ne_zero (X + B + 2)
  have e' := compose_bounded_embedding (W := (X + B + 2) ^ 2) e i.1 g i.2.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have xl : Intertwines3 (α * ι) l t₀ := ⟨by rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, (x 0).1, Matrix.mul_assoc], fun ω v =>
    (scaleParameter.1 i.1.1).mul_right_cancel (by
      rw [mul_assoc, f, ← mul_assoc, g ω v, mul_assoc, (x 0).2 ω v, ← mul_assoc, ← f, mul_assoc, mul_assoc, g ω v])⟩
  obtain ⟨H, φ, ψ, ι', I, p, r⟩ := a _ D _ l ⟨o, s, e'.2.2.2.2.1, by omega⟩ e' xl
  rw [← pow_mul] at I r
  have u : ∀ V T, X + B + 2 ≤ V → T ≤ V → (X + B + 2) ^ (2 * c1) ≤ V ^ (2 * c1 + 1) ∧ T ≤ V ^ (2 * c1 + 1) ∧
      ∀ j ≤ c2 + finiteness_branch_of_auxiliary_results + 1, (V ^ (2 * c1 + 1)) ^ j ≤ V ^ ((2 * c1 + 1) * (c2 + finiteness_branch_of_auxiliary_results + 1)) := fun V T v v' =>
    ⟨(Nat.pow_le_pow_left v _).trans (pow_le_pow_of_le3 (by omega) (by omega)), v'.trans (Nat.le_self_pow (by omega) V), fun j l =>
      (pow_mul _ _ _).ge.trans (pow_le_pow_of_le3 (by omega) (Nat.mul_le_mul_left _ l))⟩
  have u0 := (u _ _ le_rfl le_rfl).1.trans ((pow_one _).ge.trans ((u _ _ le_rfl le_rfl).2.2 1 (by omega)))
  refine ⟨H, φ, ι', I.L.S, I.d1, p, ⟨denomBound_mono r.1 u0, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1.trans (Nat.cast_le.2 u0), r.2.2.2.2.2⟩,
    I.L.k, I.L.i, (involution_and_hom Y tt e' xl).1, denomBound_mono I.dl u0, fun Γ V v => ?_, fun y m T => ?_⟩
  · obtain ⟨u1, hLeMul3, hUpper37⟩ := u (X + V + B + 2) V (by omega) (by omega)
    obtain ⟨Γ', v', k⟩ := b _ D H l φ ψ _ q Γ (I.mono u1) ⟨v.1, v.2.1, v.2.2.trans hLeMul3⟩
    exact ⟨Γ', ⟨v'.1, v'.2.1, v'.2.2.trans (hUpper37 _ (by omega))⟩, fun γ m e => (I.upper_companion (v.1 m) e).imp fun _ a =>
      ⟨a.2, (arithmetic_action_of_mem _ _).trans (I.galois_level_statement_of_inputs (v.1 m) e)⟩, k⟩
  obtain ⟨u1, hLeMul3, hUpper37⟩ := u (X + B + T + 2) T (by omega) (by omega)
  exact (c _ D H l φ ψ _ q (I.mono u1) y m).imp (fun a s => mono27 (a (mono27 s hLeMul3)) (hUpper37 _ (by omega)))
    fun a s => mono27 (a (mono27 s hLeMul3)) (hUpper37 _ (by omega))

end PureShimura2.ModularFunctionBounds.SameWeightHeightLe
