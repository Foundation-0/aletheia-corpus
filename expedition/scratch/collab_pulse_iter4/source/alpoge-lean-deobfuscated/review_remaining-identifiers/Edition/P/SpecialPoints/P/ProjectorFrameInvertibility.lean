/- Reading edition
Shows that an idempotent commuting with the adjoint action and killing the complex
structure annihilates the frames, making the combined frame and dual frame mutually
inverse and compatible with automorphisms.
-/

import P.SpecialPoints.K.KillingFormFrameConjugation

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
open PureShimura2 PureShimura2.L Matrix Complex
variable {D : Datum2} (K : scaleFactor5.LocalAlgebraicChart D) {e Ψ g g' g₂ g₂' z z' : SquareMatrix D.n ℂ} {J J' J₂ conjJ : SquareMatrix K.N ℂ} (m : CentralProjectionAndInverse e Ψ) (p : CoordinateFamily e g g' J J')
include m
omit K in
theorem CentralProjectionAndInverse.pp : e * D.bracket2 D.y₀ = 0 ∧ e * D.pm D.y₀ = 0 ∧ D.pm D.y₀ * e = 0 := by
  have a : D.complexAdjoint D.y₀ * e = 0 := (m.c _).symm.trans m.hyPos
  simp only [Datum2.bracket2, Datum2.pm, sq, mul_neg, mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, sub_mul, mul_assoc, mul_mul_of_mul_eq m.hyPos, m.hyPos, a,
    zero_mul, mul_zero, smul_zero, add_zero, sub_zero, neg_zero, and_self]
theorem CentralProjectionAndInverse.annihilates_chart_matrices : e * killingLift K = 0 ∧ e * K.B = 0 ∧ K.A * e = 0 :=
  ⟨by rw [← conj_proj_mul_lift, mul_mul_of_mul_eq m.pp.1, Matrix.zero_mul], by rw [← K.op.2.2.2.2, mul_mul_of_mul_eq m.pp.2.1, Matrix.zero_mul],
    by rw [← A_mul_proj_eq_self, Matrix.mul_assoc, m.pp.2.2, Matrix.mul_zero]⟩
omit K in
theorem CentralProjectionAndInverse.e2 {x : Vec2 D.n ℂ} (h : e *ᵥ x = 0) : e * D.e2 x = e ∧ D.e2 x * e = e := by
  have a : e * ad D.L ℂ x = 0 := matrix_ext_of_dot_mul_vec fun u v => by
    rw [← mulVec_mulVec, ad_mul_vec_antisymm, mulVec_neg, mulVec_mulVec, m.c, ← mulVec_mulVec, h, mulVec_zero, neg_zero, zero_mulVec]
  have b := (m.c x).symm.trans a
  simp only [Datum2.e2, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_mul_of_mul_eq a, a, b, zero_mul, mul_zero,
    smul_zero, add_zero, and_self]
include p
theorem projection_orthogonality : e * R (g * (killingLift K * Jᵀ)) (g * (K.B * J')) = 0 ∧ (R' (g * (killingLift K * Jᵀ)) (g * (K.B * J')))ᵀ * killingMatrix2 D.L ℂ * e = 0 :=
  frames_annihilated_of_mul_zero m.c (by rw [mul_mul_of_mul_eq p.eg.1, mul_mul_of_mul_eq (m.annihilates_chart_matrices K).1, Matrix.zero_mul]) (by rw [mul_mul_of_mul_eq p.eg.1, mul_mul_of_mul_eq (m.annihilates_chart_matrices K).2.1, Matrix.zero_mul])
theorem projection_annihilation_and_invariance : let S := S' (g * (killingLift K * Jᵀ)) (g * (K.B * J')); e * S = 0 ∧ S * e = 0 ∧ e * (g * Ψ * g') = e ∧ g * Ψ * g' * e = e ∧
    S * (g * Ψ * g') = 1 - e ∧ g * Ψ * g' * S = 1 - e := by
  intro S
  have a : e * S = 0 := (mul_mul_of_mul_eq (projection_orthogonality K m p).1 _).trans (Matrix.zero_mul _)
  have b : S * e = 0 := (Matrix.mul_assoc _ _ _).trans (by rw [(projection_orthogonality K m p).2, Matrix.mul_zero])
  have u := mul_eq_one_comm.1 p.gg
  have c : g * Ψ * g' * (S + e) = 1 := by
    rw [← mul_one (S + e), ← p.gg, ← mul_assoc (S + e), add_mul, frame_product_conj_of_isAut p.hm p.gg, p.eg.1.trans p.eg.2.symm, ← mul_add, frame_product_lift_formula K p.inv_mul5,
      sub_add_eq_add_sub, mul_assoc, mul_assoc, mul_assoc, mul_mul_of_mul_eq u, one_mul, mul_mul_of_mul_eq m.hOrderAux, one_mul]
  have d := mul_eq_one_comm.1 c
  have f : e * (g * Ψ * g') = e := by
    have := congrArg (e * ·) d
    simpa only [← mul_assoc e (S + e), mul_add, a, m.hIdem4, zero_add, mul_one] using this
  have f' : g * Ψ * g' * e = e := by
    have := congrArg (· * e) c
    simpa only [mul_assoc _ (S + e), add_mul, b, m.hIdem4, zero_add, one_mul] using this
  exact ⟨a, b, f, f', by rw [← d, add_mul, f, add_sub_cancel_right], by rw [← c, mul_add, f', add_sub_cancel_right]⟩
theorem one2 : augmentedFrameMatrix K e g J J' * dualFrameMatrix K e Ψ g g' J J' = 1 := by
  rw [augmentedFrameMatrix, dualFrameMatrix, fromCols_mul_fromRows, ← Matrix.mul_assoc, m.hIdem4]
  exact (congrArg (· + e) (projection_annihilation_and_invariance K m p).2.2.2.2.1).trans (sub_add_cancel _ _)
theorem rel (q : CoordinateFamily e g₂ g₂' J₂ conjJ) (h : harm D.L z) (u : z * z' = 1) (hs : g₂ * (killingLift K * J₂ᵀ) = z * (g * (killingLift K * Jᵀ)))
    (hy : g₂ *ᵥ permutationTags D.y₀ = z *ᵥ g *ᵥ permutationTags D.y₀) : e * z = z * e ∧ augmentedFrameMatrix K e g₂ J₂ conjJ = (z * (1 - e) + e) * augmentedFrameMatrix K e g J J' ∧
      dualFrameMatrix K e Ψ g₂ g₂' J₂ conjJ * (z * (1 - e) + e) = dualFrameMatrix K e Ψ g g' J J' ∧
        (z * (1 - e) + e)ᵀ * killingMatrix2 D.L ℂ * (z * (1 - e) + e) = killingMatrix2 D.L ℂ := by
  have hReverseMulEqOne := mul_eq_one_comm.1 q.gg
  have ht : g₂ * (K.B * conjJ) = z * (g * (K.B * J')) := by
    obtain ⟨k, hk⟩ : ∃ k, k = g₂' * (z * g) := ⟨_, rfl⟩
    have hKPreserves : harm D.L k := hk ▸ (q.hm.inv2 q.gg).mul (h.mul p.hm)
    have hKillingMatrixEq := hKPreserves.killingMatrix2 (g' := g' * (z' * g₂)) (by rw [hk]; simp only [mul_assoc, mul_mul_of_mul_eq p.gg, mul_mul_of_mul_eq u, one_mul, hReverseMulEqOne])
    have hKCommutesAdjoint : k * D.complexAdjoint D.y₀ = D.complexAdjoint D.y₀ * k := by
      have := hKPreserves (permutationTags D.y₀)
      rwa [show k *ᵥ permutationTags D.y₀ = permutationTags D.y₀ by rw [hk, ← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec, hReverseMulEqOne, one_mulVec]] at this
    have hKCommutesPm : k * D.pm D.y₀ = D.pm D.y₀ * k := by
      simp only [Datum2.pm, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, mul_mul_of_mul_eq hKCommutesAdjoint, hKCommutesAdjoint]
    have hTransposeIntertwine : killingLift K * J₂ᵀ = k * (killingLift K * Jᵀ) := by rw [hk, Matrix.mul_assoc, Matrix.mul_assoc, ← hs, mul_mul_of_mul_eq hReverseMulEqOne, Matrix.one_mul]
    have hJTwoMulAK : J₂ * (K.A * k) = J * K.A := by
      have := congrArg (fun M => Mᵀ * (killingMatrix2 D.L ℂ * k)) hTransposeIntertwine
      rw [mul_assoc] at hKillingMatrixEq
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc, hKillingMatrixEq, mul_mul_of_mul_eq (lift_transpose_mul_killing K), lift_transpose_mul_killing] using this
    have ak' : K.A * k = conjJ * (J * K.A) := by rw [← hJTwoMulAK, mul_mul_of_mul_eq q.inv_mul5, Matrix.one_mul]
    have : k * (K.B * J') = K.B * conjJ := by
      conv_lhs => rw [← K.op.2.2.2.2, Matrix.mul_assoc, mul_mul_of_mul_eq hKCommutesPm, ← K.exists_fourth_roots.2]
      simp only [Matrix.mul_assoc, mul_mul_of_mul_eq ak', mul_mul_of_mul_eq K.exists_fourth_roots.1, Matrix.one_mul, mul_eq_one_comm.1 p.inv_mul5, Matrix.mul_one]
    rw [← this, hk]; simp only [Matrix.mul_assoc, mul_mul_of_mul_eq q.gg, Matrix.one_mul]
  obtain ⟨a1, a2, a3, hPMatrixCondition, hPMatrixBound, hPMatrixCompat⟩ := projection_annihilation_and_invariance K m p
  obtain ⟨hQSignLeft, hQSignRight, hQSignCondition, hQMatrixCondition, hQMatrixBound, hQMatrixCompat⟩ := projection_annihilation_and_invariance K m q
  obtain ⟨c1, c2⟩ := projection_orthogonality K m p
  have hQRelation := (projection_orthogonality K m q).2
  rw [augmentedFrameMatrix, dualFrameMatrix, augmentedFrameMatrix, dualFrameMatrix]
  rw [hs, ht] at hQSignLeft hQSignRight hQMatrixBound hQMatrixCompat hQRelation ⊢
  have s := frame_product_conj_of_isAut (s := g * (killingLift K * Jᵀ)) (τ := g * (K.B * J')) h u
  generalize g * Ψ * g' = σ, g₂ * Ψ * g₂' = σ₂, S' (g * (killingLift K * Jᵀ)) (g * (K.B * J')) = S,
    S' (z * (g * (killingLift K * Jᵀ))) (z * (g * (K.B * J'))) = S₂ at *
  have d1 : e * (z * (1 - e)) = 0 := by rw [← hPMatrixBound, mul_mul_of_mul_eq s.symm, mul_assoc, mul_mul_of_mul_eq hQSignLeft, zero_mul]
  have d2 : (1 - e) * (z * e) = 0 := by rw [← hQMatrixCompat, mul_assoc, mul_mul_of_mul_eq s, mul_assoc, a2, mul_zero, mul_zero]
  have hECommutesZ : e * z = z * e := by
    rw [mul_sub, mul_sub, mul_one, sub_eq_zero] at d1
    rw [sub_mul, one_mul, sub_eq_zero] at d2
    exact d1.trans d2.symm
  have hComplementMulEZero : (1 - e) * e = 0 := by rw [sub_mul, one_mul, m.hIdem4, sub_self]
  have hZCommutesComplement : z * (1 - e) = (1 - e) * z := by rw [mul_sub, sub_mul, hECommutesZ, mul_one, one_mul]
  have hKillingInvariant := h.killingMatrix2 u
  have hComplementSelfAdjoint : (1 - e)ᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * (1 - e) := by rw [transpose_sub, transpose_one, sub_mul, transpose_mul_killing_eq_killing_mul m.c, mul_sub, one_mul, mul_one]
  refine ⟨hECommutesZ, ?_, ?_, ?_⟩
  · rw [mul_fromCols, (frames_mul_of_isAut h).1, Matrix.add_mul, Matrix.mul_assoc z, Matrix.sub_mul, c1, Matrix.one_mul, sub_zero, add_zero, add_mul,
      mul_assoc, hComplementMulEZero, mul_zero, zero_add, m.hIdem4]
  · have t : σ₂ * (z * (1 - e)) = z * ((1 - e) * σ) := by
      conv_lhs => rw [← hPMatrixBound, mul_mul_of_mul_eq s.symm, mul_assoc, mul_mul_of_mul_eq hQMatrixCompat, ← mul_assoc, ← hZCommutesComplement, mul_assoc]
    rw [fromRows_mul, mul_add e, d1, zero_add, m.hIdem4, Matrix.mul_assoc _ σ₂, mul_add, t, hQMatrixCondition, Matrix.mul_add, hQRelation, add_zero, (frames_mul_of_isAut h).2,
      transpose_mul, Matrix.mul_assoc _ zᵀ, Matrix.mul_assoc _ (zᵀ * _), mul_mul_of_mul_eq hKillingInvariant, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_sub, c2, Matrix.mul_one, sub_zero]
  · have t : (z * (1 - e))ᵀ * killingMatrix2 D.L ℂ * e = 0 := by rw [hZCommutesComplement, transpose_mul, mul_assoc, mul_assoc, mul_mul_of_mul_eq hComplementSelfAdjoint, mul_assoc, hComplementMulEZero, mul_zero, mul_zero]
    rw [transpose_add, add_mul, add_mul, mul_add, t, transpose_mul_killing_eq_killing_mul m.c, mul_assoc _ e, mul_add e, d1, zero_add, m.hIdem4, transpose_mul,
      mul_assoc _ zᵀ, mul_assoc _ (zᵀ * _), mul_mul_of_mul_eq hKillingInvariant, mul_mul_of_mul_eq hComplementSelfAdjoint, mul_assoc, mul_sub (1 - e), hComplementMulEZero, add_zero, ← mul_add]
    simp
theorem expAdFlow (v : Vec2 D.n ℂ) : ((∃ u, g *ᵥ killingLift K *ᵥ u = v) ↔ ∃ u, (augmentedFrameMatrix K e g J J' * WeightedSlTwoNormEstimate K) *ᵥ u = v) ∧
    (K.A *ᵥ g' *ᵥ v = 0 ↔ ∃ u, (augmentedFrameMatrix K e g J J' * LogarithmicSupports K) *ᵥ u = v) := by
  have u := mul_eq_one_comm.1 p.gg
  have a : augmentedFrameMatrix K e g J J' * WeightedSlTwoNormEstimate K = g * (killingLift K * (Jᵀ * (K.Bᵀ * killingMatrix2 D.L ℂ))) := by
    simp only [augmentedFrameMatrix, R, WeightedSlTwoNormEstimate, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  have t : K.A * (g' * augmentedFrameMatrix K e g J J') = fromCols (fromCols (fromCols 0 J') 0) 0 := by
    rw [augmentedFrameMatrix, (frames_mul_of_isAut p.hm).1, mul_fromCols, mul_mul_of_mul_eq u, Matrix.one_mul, mul_fromCols, A_mul_frame_eq_block, ← p.eg.2, mul_mul_of_mul_eq u, one_mul, (m.annihilates_chart_matrices K).2.2]
  refine ⟨⟨fun ⟨w, h⟩ => ⟨killingLift K *ᵥ J'ᵀ *ᵥ w, ?_⟩, fun ⟨w, h⟩ => ⟨_, by rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec]⟩⟩,
    fun h => ⟨dualFrameMatrix K e Ψ g g' J J' *ᵥ v, ?_⟩, fun ⟨w, h⟩ => ?_⟩
  · rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (K.Bᵀ * _) (killingLift K), killing_mul_lift_eq_one, one_mulVec, mulVec_mulVec w Jᵀ,
      ← transpose_mul, p.inv_mul5, transpose_one, one_mulVec]
  · have o : augmentedFrameMatrix K e g J J' *ᵥ dualFrameMatrix K e Ψ g g' J J' *ᵥ v = v := by rw [mulVec_mulVec, one2 K m p, one_mulVec]
    generalize dualFrameMatrix K e Ψ g g' J J' *ᵥ v = w at o
    rw [← o, mulVec_mulVec w, mulVec_mulVec w, t, fromCols_mulVec,         fromCols_mulVec, fromCols_mulVec] at h
    simp only [zero_mulVec, add_zero, zero_add] at h
    have := congrArg (J *ᵥ ·) h
    simp only [mulVec_mulVec, mul_eq_one_comm.1 p.inv_mul5, one_mulVec,     mulVec_zero] at this
    rw [← mulVec_mulVec, ← o]
    refine congrArg _ (funext fun c => ?_)
    rw [LogarithmicSupports, mulVec_diagonal]
    rcases c with ((c | c) | c) | c
    exacts [one_mul _, (zero_mul _).trans (congrFun this c).symm,          one_mul _, one_mul _]
  · rw [← h, mulVec_mulVec w, mulVec_mulVec w, ← Matrix.mul_assoc g', ← Matrix.mul_assoc, t]
    refine (congrArg (· *ᵥ w) (Matrix.ext fun i c => ?_)).trans (zero_mulVec w)
    rw [LogarithmicSupports, mul_diagonal]
    rcases c with ((c | c) | c) | c <;> simp

end PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
