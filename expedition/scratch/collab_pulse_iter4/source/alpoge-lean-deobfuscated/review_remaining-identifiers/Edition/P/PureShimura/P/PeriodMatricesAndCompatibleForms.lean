/- Reading edition
Relates period matrices in the Siegel domain to fibers and Gram determinants, defines
arithmetically compatible holomorphic forms, and bounds integrality and heights of
conjugated complex structure matrices.
-/

import P.PureShimura.C.CongruenceActionPairSubgroup

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 intMatrixToReal_inv_mul toR_intCast2 up)
open EntrywiseAnalyticAt.P (base_point_mem_domain det_lift_mul_gram degree4 E liftToGenericFiber)
open HasLocalProductExpansion (parameterFiber)
open W (SubFamily)
open PureShimura2.SubdataAndModularForms.T (doubleCoverPoly)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y v : Vec2 D.n ℝ} {ξ : Vec2 D.n ℂ}
  {σ : CoordinateFamily g} {T : ℝ} {B₀ : Frame2 D.L D.y₀}
abbrev intToComplex {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℤ →+* Matrix ι ι ℂ := Siegel2.GaloisActionOnDomainPoints.hMem8

theorem periodGraph_transform_integral (δ : Siegel2.SubFamily g) (h : σ ∈ siegelProof g) : intToComplex δ.1 * periodGraphInclusion σ = periodGraphInclusion (Siegel2.act2 δ.1 σ) * Siegel2.den δ.1 σ := by
  rw [← fromBlocks_toBlocks (intToComplex δ.1), periodGraphInclusion, periodGraphInclusion, fromBlocks_mul_fromRows, fromRows_mul, Siegel2.act2,
    nonsing_inv_mul_cancel_right _ _ (((gram_bounds g).2.1 δ).2 σ h).1.isUnit, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  rfl
theorem complex_structure_eq_period_projection (h : σ ∈ siegelProof g) : negProj (I • local_rules (hcLe2 σ)) = periodGraphInclusion σ * ((periodGraphQuotient (conjugateTauMatrix σ) * periodGraphInclusion σ)⁻¹ * periodGraphQuotient (conjugateTauMatrix σ)) := by
  obtain ⟨j, -, a, b⟩ := norm_charpoly_root_le h
  have e : negProj (I • local_rules (hcLe2 σ)) = (2 : ℂ)⁻¹ • (1 - I • local_rules (hcLe2 σ)) := by rw [negProj, smul_mul_smul_comm, j, I_mul_I, neg_smul_neg, one_smul]
  have k := eq_period_mul_of_left_annihilated (τ := σ) (Y := negProj (I • local_rules (hcLe2 σ))) (by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, a, smul_smul, mul_neg, I_mul_I]; simp)
  have k' : periodGraphQuotient (conjugateTauMatrix σ) * negProj (I • local_rules (hcLe2 σ)) = periodGraphQuotient (conjugateTauMatrix σ) := by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, b, smul_smul, I_mul_I, Matrix.mul_one]; module
  rw [k, ← Matrix.mul_assoc] at k'
  nth_rw 2 [← k']
  rwa [nonsing_inv_mul_cancel_left _ _ (quotient_mul_inclusion3 (conjugateTauMatrix σ) σ ▸ det_sub_conj_ne_zero h).isUnit]
section
variable (hB : IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀)
include hB
theorem exists_fiber_transfer_matrix {M : SquareMatrix D.n ℂ} (hx : x ∈ D.X) (a : N.isAutomorphismMatrix D M) (t : N.movesTo D M x y) :
    ∃ u : Matrix (Fin (W.domainComplexDimension D)) (Fin (W.domainComplexDimension D)) ℂ, M * parameterFiber D B₀ x = parameterFiber D B₀ y * u ∧ u.det = D.idx5 M x := by
  have s := HermitianTransfer.FrameCompactness.projector_eq_frame_formula hB
  have p := HermitianTransfer.FrameCompactness.mul_eq_self2 (D := HermitianTransfer.FrameCompactness.hMem8 _) hB.2.1
  rw [← EntrywiseAnalyticAt.P.ad_ofReal_eq_map, ← EntrywiseAnalyticAt.P.digitCombo_eq_baseChange] at s p
  have e := congrArg (· * of B₀) (EntrywiseAnalyticAt.P.factor_through_of_kernel bounded_frobenius_prime_holds domain_automorphism_properties3 hx a t)
  simp only [Matrix.mul_assoc, p] at e
  refine ⟨((of B₀)ᴴ * killingMatrix2 D.L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * killingMatrix2 D.L ℂ * (M * E D x * of B₀)), e.trans ?_, ?_⟩
  · rw [s]
    simp only [parameterFiber, Matrix.mul_assoc]
  · rw [det_mul, ← det_lift_mul_gram hB, ← EntrywiseAnalyticAt.P.matrixPointMap_eq_det_lift, mul_left_comm, det_nonsing_inv_mul_det _ (HermitianTransfer.FrameCompactness.blockMinGram hB).isUnit, mul_one]
theorem gram_det_ne_zero_and_projection_eq (hy : y ∈ D.X) : ((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ y).det ≠ 0 ∧
    D.bracket2 y = parameterFiber D B₀ y * (((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ y)⁻¹ * ((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ)) := by
  obtain ⟨b, m, e, e'⟩ := squareInterp base_point_mem_domain hy
  have f := ((cayley_param_bijection _ D.L _ D.mem).2.2.2.2.2.2 b m).2.1 B₀ hB
  rw [e, ← e'] at f
  exact ⟨HermitianTransfer.FrameCompactness.blockMinGram f, HasLocalProductExpansion.projector_eq_gram_formula (HasLocalProductExpansion.complex_dimension_sl_two cayley_param_bijection hy) (mem_periods_of_mem_domain hy) f.2.1 f.2.2⟩
theorem pointMap_mul_det_eq_gram_det (x y : Vec2 D.n ℝ) :
    D.idx5 (tensor2 D y) x * ((of B₀)ᴴ * killingMatrix2 D.L ℂ * of B₀).det = ((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ x).det := by
  rw [A.tensor_eq_involution, EntrywiseAnalyticAt.P.matrixPointMap_eq_det_lift, det_lift_mul_gram hB, parameterFiber, parameterFiber, conjTranspose_mul, Matrix.mul_assoc _ _ (killingMatrix2 D.L ℂ), ← killing_mul_adjoint_eq]
  simp only [Matrix.mul_assoc]
end
variable (l τ B₀) in
def ArithmeticCompatibleForms (p b : ℕ) (𝒥 : Vec2 D.n ℝ → ℂ) (C : ℂ) : Prop := C ≠ 0 ∧ ∀ x ∈ IsTrivialOn D (realSquareMatrix l), 𝒥 x ≠ 0 ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l),
  𝒥 x * star (𝒥 y) * ((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ x).det ^ p = C * (periodGraphQuotient (conjugateTauMatrix (τ y)) * periodGraphInclusion (τ x)).det ^ b
section
variable (h : ApproximableFamily D l r τ B q) (hB : IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀) {𝒥 : Vec2 D.n ℝ → ℂ} {p b : ℕ}
include h hB
theorem exists_compatible_forms_of_norm_identity (k : ModelDimensionFormula) {C : ℝ} (a : D.IsHolomorphicAtIdentity 𝒥) (C0 : 0 < C) (e : ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ‖𝒥 y‖ ^ 2 * blockMinGram D y ^ p = C * ((τ y).map im).det ^ b) :
    ∃ C, ArithmeticCompatibleForms l τ B₀ p b 𝒥 C := by
  refine ⟨C * ((of B₀)ᴴ * killingMatrix2 D.L ℂ * of B₀).det ^ p / ((2 * I) ^ g) ^ b, by simp [C0.ne', HermitianTransfer.FrameCompactness.blockMinGram hB],
    fun x hx => ⟨automorphyFactor_ne_zero h C0 e hx, fun y hy => ?_⟩⟩
  rw [← pointMap_mul_det_eq_gram_det hB, quotient_mul_inclusion3, div_mul_eq_mul_div, eq_div_iff (by simp)]
  linear_combination ((of B₀)ᴴ * killingMatrix2 D.L ℂ * of B₀).det ^ p * right_base_of_compatible_forms h k a C0 e hx hy
theorem ArithmeticCompatibleForms.ext {C : ℂ} (P : ArithmeticCompatibleForms l τ B₀ p b 𝒥 C) (hx : x ∈ IsTrivialOn D (realSquareMatrix l)) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (f : padded_tensor_map_iff l *ᵥ ξ = ξ) (m : D.pm x *ᵥ ξ = ξ) :
    𝒥 x * star (𝒥 y) * ((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ * (D.e2 ξ * parameterFiber D B₀ x)).det ^ p =
      C * (periodGraphQuotient (conjugateTauMatrix (τ y)) * ((1 + coordinateLinearMap r ξ) * periodGraphInclusion (τ x))).det ^ b := by
  refine ext1 h hx f m (F := fun ξ => 𝒥 x * star (𝒥 y) * ((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ * (D.e2 ξ * parameterFiber D B₀ x)).det ^ p)
    (G := fun ξ => C * (periodGraphQuotient (conjugateTauMatrix (τ y)) * ((1 + coordinateLinearMap r ξ) * periodGraphInclusion (τ x))).det ^ b)
    (((differentiable_det fun i j => ?_).pow p).const_mul _) (((differentiable_det fun i j => ?_).pow b).const_mul _) fun z hz => ?_
  · simp only [Datum2.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  · simp only [coordinateLinearMap, Fintype.linearCombination_apply, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  obtain ⟨c1, c2, -⟩ := ((bounded_frobenius_prime_holds D).1 x hx.1).2 z hz.1
  obtain ⟨u, u1, -⟩ := exists_fiber_transfer_matrix hB hx.1 ((domain_automorphism_properties3 D).1 _ (((domain_automorphism_properties3 D).2.2 x hx.1).2.1 _ c1)) c2
  obtain ⟨W, hWidthBound, hWProperty⟩ := sigma_equivariant h hz hx
  obtain ⟨hXProperty, g1⟩ := gram_det_ne_zero_and_projection_eq hB hx.1
  have hLeMul3 : ((parameterFiber D B₀ x)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ z).det * u.det = ((parameterFiber D B₀ x)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ x).det := by
    rw [← det_mul, Matrix.mul_assoc, ← u1, ← det_projection_mul_eq hXProperty g1, EntrywiseAnalyticAt.P.hDistLe6 hx.1 c1, EntrywiseAnalyticAt.P.digitCombo_idempotent hx.1, add_sub_cancel, det_one, one_mul]
  replace hWProperty := congrArg det hWProperty
  have a1 := (P.2 z hz).2 x hx
  have a2 := (P.2 x hx).2 x hx
  rw [det_mul, ← quotient_mul_inclusion3, ← quotient_mul_inclusion3] at hWProperty
  rw [← hWProperty, mul_pow, ← mul_assoc, ← a1, ← hLeMul3, mul_pow] at a2
  simp only [u1, hWidthBound, ← Matrix.mul_assoc, det_mul, mul_pow]
  refine mul_right_cancel₀ (mul_ne_zero (star_ne_zero.2 (P.2 x hx).1) (pow_ne_zero p (left_ne_zero_of_mul (hLeMul3 ▸ hXProperty)))) ?_
  linear_combination star (𝒥 y) * ((parameterFiber D B₀ y)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ z).det ^ p * a2 +
    star (𝒥 x) * ((parameterFiber D B₀ x)ᴴ * killingMatrix2 D.L ℂ * parameterFiber D B₀ z).det ^ p * W.det ^ b * (P.2 z hz).2 y hy
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem intToComplex_entries_mem (S : Subring ℂ) (A : Matrix ι ι ℤ) : IsSeparatelyHolomorphic S (intToComplex A) := fun _ _ => intCast_mem S _
def Condition (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := IsSeparatelyHolomorphic genericFiberMap.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ matrixTracedHeight T 1 ((d : ℂ) • (intToComplex P' * H * intToComplex P))
end
theorem exists_height_bound_reduction (sp : ComplexStructureAlgebraicBound) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (intMatrixToReal2 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (intMatrixToReal2 u)ᵀ * Q = -(Q * intMatrixToReal2 u)) →
    Condition (T ^ c) P P' (I • local_rules A) := by
  obtain ⟨c₀, sp⟩ := exists_uniform_bound_le2 sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : intMatrixToReal2 P * intMatrixToReal2 P' = 1 := by rw [← intMatrixToReal_mul3, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, intMatrixToReal2 ((P' * u * P).submatrix ε ε) = (intMatrixToReal2 P' * intMatrixToReal2 u * intMatrixToReal2 P).submatrix ε ε := fun u => by
    rw [← intMatrixToReal_mul3, ← intMatrixToReal_mul3]; rfl
  have hSubmatrixNeg : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((intMatrixToReal2 P)ᴴ * Q * intMatrixToReal2 P).submatrix ε ε) ((intMatrixToReal2 P' * A * intMatrixToReal2 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine hSubmatrixNeg ?_
      linear_combination (norm := noncomm_ring) intMatrixToReal2 P' * (hA + A * e' * A * intMatrixToReal2 P * intMatrixToReal2 P' * A + A * A * e' * A) * intMatrixToReal2 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (intMatrixToReal2 P) ∘ₗ
      LinearMap.mulLeft ℝ (intMatrixToReal2 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine hSubmatrixNeg ?_
        linear_combination (norm := noncomm_ring) (intMatrixToReal2 P)ᵀ * ((hU u m).2.2 + (intMatrixToReal2 u)ᵀ * e2 * Q + Q * e' * intMatrixToReal2 u) * intMatrixToReal2 P)
  have hEntryEq : ∀ i j, (intToComplex P' * I • local_rules A * intToComplex P) i j = I * (intMatrixToReal2 P' * A * intMatrixToReal2 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← Siegel2.GaloisActionOnDomainPoints.ofReal_realMatrix, ← Siegel2.GaloisActionOnDomainPoints.ofReal_realMatrix,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (pow_le_pow_of_le6 t (by omega))), fun i j => ?_⟩
  · convert ((intToComplex_entries_mem _ P).mul (show IsSeparatelyHolomorphic genericFiberMap.toSubring _ from fun i j => (hEntryEq i j).symm ▸ mem_conjStable_of_re_zero (d2 _ _).2)).mul (intToComplex_entries_mem _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (intToComplex P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, hEntryEq, pow_one]
    exact W.CramerKernelSpan.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((doubleCoverPoly _ _ t).trans (pow_le_pow_of_le6 t (by omega))))
theorem projective_chart_result_of_embedding (hy : y ∈ D.X) (cs : ∀ v w, (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w) ^ 2 ≤ hPolar D y v * hPolar D y w) {P : IntGL D.n} (t : 2 ≤ T) (t1 : D.n ≤ T) {k : ℕ}
    (hP : ∀ i, hPolar D y (frameZeroSet (P.1ᵀ i)) ≤ T ^ k) {w : Vec2 D.n ℤ} (hw : hPolar D y (frameZeroSet w) ≤ T ^ k) (i : Fin D.n) :
    |((P⁻¹.1 *ᵥ w) i : ℝ)| ≤ T ^ (D.n + k * D.n) := by
  have d0 : (P.1ᵀ * (killingMatrix2 D.L ℤ * P.1)).det ≠ 0 := by
    have := (isUnit_iff_isUnit_det _).1 P.isUnit |>.ne_zero
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero this (mul_ne_zero (fun z => killing_det_ne_zero (R := ℝ) D.mem (((Int.castRingHom ℝ).map_det (killingMatrix2 D.L ℤ)).symm.trans
      (by rw [z, map_zero]))) this)
  have e := congrFun (cramer_eq_adjugate_mulVec (P.1ᵀ * (killingMatrix2 D.L ℤ * P.1)) ((P.1ᵀ * (killingMatrix2 D.L ℤ * P.1)) *ᵥ P⁻¹.1 *ᵥ w)) i
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, Units.mul_inv, mul_one,
    ← mulVec_mulVec, cramer_apply, Pi.smul_apply, smul_eq_mul] at e
  have b := det_le (abv := AbsoluteValue.abs) (x := T ^ k) (A := (((P.1ᵀ * (killingMatrix2 D.L ℤ * P.1)).updateCol i
    (P.1ᵀ *ᵥ killingMatrix2 D.L ℤ *ᵥ w)).map (Int.cast : ℤ → ℝ))) fun a b => by
      rw [map_apply, updateCol_apply]
      split_ifs
      exacts [abs_le_pow_of_sq_le t ((killing_pairing_intCast (P.1ᵀ a) w ▸ cs _ _ :).trans (mul_le_pow_add8 t (hP a) hw (domainPairMatrix_nonneg2 hy _))),
        abs_le_pow_of_sq_le t ((killing_pairing_intCast (P.1ᵀ a) (P.1ᵀ b) ▸ cs _ _ :).trans (mul_le_pow_add8 t (hP a) (hP b) (domainPairMatrix_nonneg2 hy _)))]
  rw [← Int.cast_det, e, AbsoluteValue.abs_apply, Int.cast_mul, abs_mul, Fintype.card_fin, nsmul_eq_mul, ← pow_mul] at b
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs d0)).trans (b.trans (mul_le_pow_add8 t (le_trans
    (by exact_mod_cast Nat.factorial_le_pow D.n) (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _)) le_rfl (by positivity)))
theorem ReducedPositionData.mono {P : IntGL D.n} {δ : Siegel2.SubFamily g} (h : ReducedPositionData D τ y T P δ) (t : 0 < T) {T' : ℝ} (k : T ≤ T') : ReducedPositionData D τ y T' P δ :=
  ⟨fun i => (h.hP i).trans k, fun i j => (h.hIndexJ i j).trans k, fun A s i j => (h.hA A s i j).trans
    (mul_le_mul_of_nonneg_right k (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.hA A s i j)) t))⟩
theorem height_bound_of_coordinate_selection (gatherAt : Siegel2.AdaptedPolynomialBasis) (nu : NumericalBounds) (hRate3 : boundedBasisAndDisplacement) (periodInput2 : boundedIntegralKernelStatement) (sp : ComplexStructureAlgebraicBound) : UniformInLevel fun c q D _ l r τ B => ∃ m V R, residualTerm2 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), SubFamily D Z y → ∃ P δ, ReducedPositionData D τ y T P δ ∧
      Condition T P.1 P⁻¹.1 (iSmulAd D.L (permutationTags y)) ∧ Condition T δ⁻¹.1 δ.1 (I • local_rules (hcLe2 (τ y))) := fun n g q => by
  obtain ⟨c, reduction_statement⟩ := reduction_statement gatherAt hRate3 n g q
  obtain ⟨c', tr⟩ := tor nu periodInput2 n
  obtain ⟨c₁, sp⟩ := exists_height_bound_reduction sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 k1_2 h => ?_⟩
  obtain ⟨m, V, R, z, reduction_statement⟩ := reduction_statement D l r τ B n1 s1 k1_2 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, hTCondition, hTCond⟩, reduction_statement⟩ := reduction_statement Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have hPowLower := (pow_mul _ _ _).ge.trans ((pow_le_pow_of_le6 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have hMatrixBound : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, Condition ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      Condition T' P P' H := fun ⟨a, d, hBlockCondition, hBlockBound, hEntryBound⟩ => ⟨a, d, hBlockCondition, hBlockBound.trans hPowLower, fun i j => W.CramerKernelSpan.mono (hEntryBound i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, hTCond.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, reduction_statement⟩ := reduction_statement y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 hTCondition reduction_statement.hP
  obtain ⟨U', u1, hLeMul3⟩ := exists_commuting_span_bounded_height h z hy u t t2 hTCond
  obtain ⟨tauWitness, -, hTauWitnessSpec, -⟩ := (complex_structure_properties g).1 _ (signMatrix h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, reduction_statement.mono (by linarith) l1, ?_, hMatrixBound (sp _ _ _ U' _ _ _ (by simp) t' (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ) hTauWitnessSpec
    (by rw [pow_three, tauWitness, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (hLeMul3 A a).2.2.2, ?_⟩)⟩
  · rw [iSmulAd, ad_complexify]
    refine hMatrixBound (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (hodgeMetric_posDef2 (mem_periods_of_mem_domain hy.1)) (mem_periods_of_mem_domain hy.1).1
      (Submodule.mem_comap (f := adLinear D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (ad_cast2 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, hMatrixCondition⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (projective_chart_result_of_embedding hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (reduction_statement.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (pow_le_pow_of_le6 t (by nlinarith))
      rw [castVec_mulVec2, show (ad D.L ℤ a).map _ = _ from (ad_cast2 a).symm]
      exact (cs _ _).1.trans (mul_le_pow_add8 t a3 ((reduction_statement.hP j).trans_eq (pow_one T).symm) (domainPairMatrix_nonneg2 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact intCast_matrix_injective (by rw [intMatrixToReal_mul3, intMatrixToReal_mul3, ← ad_cast2, ← ad_cast2, ← sub_eq_zero, ← ad_bracket_eq_commutator, hMatrixCondition a' m', ad_zero])
    · have := ad_bracket_eq_commutator (L := D.L) y (frameZeroSet a)
      rw [a2, ad_zero] at this
      rw [← ad_cast2, PureShimura2.L.extendModuli, twistMatrix]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (killingMatrix2 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        ad_transpose_killing (L := D.L) (frameZeroSet a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := reduction_statement.hA _ (hLeMul3 A a).1 i j
    rw [← intMatrixToReal_mul3, ← intMatrixToReal_mul3, trace_form_eq_int_of_commute (signMatrix h hy) (hLeMul3 A a).1 (hLeMul3 A a).2.1] at this
    exact abs_le_pow_of_sq_le t (this.trans ((mul_le_mul_of_nonneg_left (hLeMul3 A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (pow_le_pow_of_le6 t (by omega)))))
  · have : _ = _ := (hLeMul3 A a).1
    rw [Siegel2.extendModuli]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * hcLe2 (τ y) - J (Fin g) ℝ * (hLeMul3 A a).2.1
theorem main_statement_of_component_inputs (exceptionRateNNReal : nearbyBoundedFixedPoint) (hkLe3 : fixedPointRationalApprox) : UniformInLevel fun c _ D _ l _ _ B => ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ∃ x ∈ IsTrivialOn D (realSquareMatrix l), ∃ Z ≤ (B + 2) ^ c, SubFamily D Z x :=
  fun n g q => by
  obtain ⟨c, exceptionRateNNReal⟩ := exceptionRateNNReal n
  obtain ⟨c', hkLe3⟩ := hkLe3 n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 k1_2 h y hy => ?_⟩
  obtain ⟨y, hy, hYCondition, -⟩ := exceptionRateNNReal D B n1 s1 k1_2 B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := hkLe3 D B n1 s1 k1_2 ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨hYCondition.1, fun a n => (hYCondition.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (domainPairMatrix_nonneg2 hYCondition.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]

end PureShimura2.SubdataAndModularForms.R
