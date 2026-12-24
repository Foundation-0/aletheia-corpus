/- Reading edition
Proves trace identities for scaled box matrices, shows integral projectors annihilate
vectors orthogonal to their image, and rewrites sums of quadratic exponents as matrix
traces.
-/

import P.MixedShimura.T.ThetaCoordinateIdentities
import P.Siegel.T.ThetaCoordinateIdentities

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 MixedShimura2.MixedArithmeticBounds MixedShimura2.MixedArithmeticBounds.I
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio GlobalSections2)
open MixedShimura2.PointedDifferentialAlgebra (flattenMatrix)
open ThetaMatrixArithmetic (survives augmentedCoords twistedTranslate queryKey)
variable {g r : ℕ}

lemma block_diagonal_mul_vec_flatten {R : Type} [CommRing R] (A : MatrixFamily g R) (y : MixedShimura2.IsPowerProductForm g r R) : rowSchedule (Fin r) A *ᵥ flattenMatrix y = flattenMatrix (A * y) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, rowSchedule, blockDiagonal_apply, flattenMatrix, mul_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma flatten_dot_product_eq_trace {R : Type} [CommRing R] (u y : MixedShimura2.IsPowerProductForm g r R) : flattenMatrix u ⬝ᵥ flattenMatrix y = (uᵀ * y).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, flattenMatrix, trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_comm
lemma trace_mul_scaledBox_eq {χ : ReducedFourVertexData r ℚ} (hyPolar : χᵀ = χ) (w u : MixedShimura2.IsPowerProductForm g r ℚ) :
    (χ * scaledBoxBudget w u).trace = 2 * (uᵀ * (J (Fin g) ℚ * (w * χ))).trace := by
  rw [scaledBoxBudget, mul_sub, trace_sub, trace_mul_comm, ← trace_transpose (χ * (wᵀ * _ * _)), transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, hyPolar, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, trace_neg,
    Matrix.mul_assoc uᵀ _ w, Matrix.mul_assoc uᵀ _ χ, Matrix.mul_assoc _ w χ]
  ring
lemma projector_kills_orthogonal {τ : CoordinateFamily g} {D : ℕ} {P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ} (h : PointedDifferentialAlgebra.IsCompatibleScaledProjector τ D P)
    {U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} (hU : ∀ w, w ∈ U ↔ PointedDifferentialAlgebra.IsTrivialOn D P w) {χ : ReducedFourVertexData r ℤ} (hχ : IsSymmetricTraceAnnihilator χ U) {w : MixedShimura2.IsPowerProductForm g r ℚ}
    (hw : w ∈ U) : queryKey P *ᵥ flattenMatrix (w * χ.map (Int.cast : ℤ → ℚ)) = 0 := by
  have hCastEq : ∀ X : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ, queryKey X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have hJCast : queryKey (rowSchedule (Fin r) (J (Fin g) ℤ)) = rowSchedule (Fin r) (J (Fin g) ℚ) := by
    rw [← cast_J2]; exact blockDiagonal_map _ _ Int.cast_zero
  have p1 : queryKey P * queryKey P = (D : ℚ) • queryKey P := by
    rw [hCastEq, ← map_mul, h.2.1, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  have p2 : (queryKey P)ᵀ * rowSchedule (Fin r) (J (Fin g) ℚ) = rowSchedule (Fin r) (J (Fin g) ℚ) * queryKey P := by
    have := congrArg queryKey h.2.2.1
    rwa [hCastEq, hCastEq, map_mul, map_mul, ← hCastEq (rowSchedule _ _), hJCast] at this
  have hyPolar : (χ.map (Int.cast : ℤ → ℚ))ᵀ = χ.map Int.cast := hχ.1.map _
  have z : rowSchedule (Fin r) (J (Fin g) ℚ) *ᵥ (queryKey P *ᵥ flattenMatrix (w * χ.map (Int.cast : ℤ → ℚ))) = 0 := dotProduct_eq_zero _ fun x => by
    have m := (hU (of fun i j => (queryKey P *ᵥ x) (i, j))).2 (by
      change queryKey P *ᵥ (queryKey P *ᵥ x) = (D : ℚ) • queryKey P *ᵥ x
      rw [mulVec_mulVec, p1, smul_mulVec])
    have t := hχ.2 w hw _ m
    rw [dotProduct_comm, mulVec_mulVec, ← p2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, block_diagonal_mul_vec_flatten]
    refine (flatten_dot_product_eq_trace (of fun i j => (queryKey P *ᵥ x) (i, j)) _).trans ?_
    exact (mul_eq_zero.1 ((trace_mul_scaledBox_eq hyPolar _ _).symm.trans t)).resolve_left two_ne_zero
  have := congrArg (rowSchedule (Fin r) (J (Fin g) ℚ) *ᵥ ·) z
  simp only [mulVec_zero] at this
  rw [mulVec_mulVec, rowSchedule, ← blockDiagonal_mul] at this
  simp only [J_squared] at this
  rwa [show (blockDiagonal fun _ : Fin r => (-1 : MatrixFamily g ℚ)) = -1 from
    (blockDiagonal_neg (1 : Fin r → MatrixFamily g ℚ)).trans (by rw [blockDiagonal_one]), neg_mulVec, one_mulVec,
    neg_eq_zero] at this
lemma real_projector_eigen_and_kills {τ : CoordinateFamily g} {D : ℕ} {P : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ} (h : PointedDifferentialAlgebra.IsCompatibleScaledProjector τ D P)
    {U : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)} (hU : ∀ w, w ∈ U ↔ PointedDifferentialAlgebra.IsTrivialOn D P w) {χ : ReducedFourVertexData r ℤ} (hχ : IsSymmetricTraceAnnihilator χ U) {w : MixedShimura2.IsPowerProductForm g r ℝ}
    (hw : w ∈ baseChangeSubmodule ℝ U) : ThetaMatrixArithmetic.realMatrix (queryKey P) *ᵥ flattenMatrix w = (D : ℝ) • flattenMatrix w ∧
      ThetaMatrixArithmetic.realMatrix (queryKey P) *ᵥ flattenMatrix (w * χ.map (Int.cast : ℤ → ℝ)) = 0 := by
  have va : ∀ a b : MixedShimura2.IsPowerProductForm g r ℝ, flattenMatrix (a + b) = flattenMatrix a + flattenMatrix b := fun _ _ => rfl
  have hFlattenSmul : ∀ (t : ℝ) (a : MixedShimura2.IsPowerProductForm g r ℝ), flattenMatrix (t • a) = t • flattenMatrix a := fun _ _ => rfl
  have v0 : flattenMatrix (0 : MixedShimura2.IsPowerProductForm g r ℝ) = 0 := rfl
  induction hw using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨w, hw, rfl⟩ := m
    constructor <;> ext p
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun ((hU w).1 hw) p)
      simpa only [mulVec, dotProduct, flattenMatrix, ThetaMatrixArithmetic.realMatrix, map_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_natCast] using this
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (projector_kills_orthogonal h hU hχ hw) p)
      have e : w.map (Rat.cast : ℚ → ℝ) * χ.map (Int.cast : ℤ → ℝ) = (w * χ.map (Int.cast : ℤ → ℚ)).map Rat.cast := by
        rw [show χ.map (Int.cast : ℤ → ℝ) = (χ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) by ext; simp]
        exact (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      simpa only [e, mulVec, dotProduct, flattenMatrix, ThetaMatrixArithmetic.realMatrix, map_apply, Rat.cast_sum, Rat.cast_mul,
        Pi.zero_apply, Rat.cast_zero] using this
  | zero => simp only [Matrix.zero_mul, v0, mulVec_zero, smul_zero, and_self]
  | add a b _ _ h1 h2 => simp only [Matrix.add_mul, va, mulVec_add, h1.1, h1.2, h2.1, h2.2, smul_add, add_zero, and_self]
  | smul t a _ h1 =>
    simp only [Matrix.smul_mul, hFlattenSmul, mulVec_smul, h1.1, h1.2, smul_zero, and_true]; exact smul_comm _ _ _
lemma ex_ne_zero4 (a : ℂ) : ex a ≠ 0 := Complex.exp_ne_zero _
lemma ex_sum3 {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl
lemma sum_quadExp_eq_trace (s : CoordinateFamily r) (A : ReducedFourVertexData r ℤ) : ∑ j, intQuadraticForm s (fun i => A i j) =
    ((A.map (Int.cast : ℤ → ℂ))ᵀ * (s * A.map (Int.cast : ℤ → ℂ))).trace := rfl

theorem beta (nz : ThetaNonvanishing4) : PointedDifferentialAlgebra.TraceBoundsFromEvaluationData := by
  intro E h0 h1 hEquivC consequence_of_common_and_shared hPeriod hScaleChain dg g
  refine PointedDifferentialAlgebra.frobenius_data_mono (extensionCandidates E h0 h1 hPeriod hScaleChain dg g) fun M M0 V' r => ?_
  obtain ⟨ne, c, C, V⟩ := V'.2 r
  obtain ⟨e, consequence_of_common_and_shared⟩ := consequence_of_common_and_shared g r
  obtain ⟨c₁, b₁⟩ := (PointedDifferentialAlgebra.pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero.add (((((PointedDifferentialAlgebra.pairConsistencyIndicator.const 4).mul ((PointedDifferentialAlgebra.pairConsistencyIndicator.id2.pow e).pow 2)).mul PointedDifferentialAlgebra.pairConsistencyIndicator.id2).add PointedDifferentialAlgebra.pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero).pow c)).add
    ((((PointedDifferentialAlgebra.pairConsistencyIndicator.const (2 * r * c)).mul ((((PointedDifferentialAlgebra.pairConsistencyIndicator.const r).mul PointedDifferentialAlgebra.pairConsistencyIndicator.id2).pow 2).add PointedDifferentialAlgebra.pairConsistencyIndicator.one2)).mul (PointedDifferentialAlgebra.pairConsistencyIndicator.const (C + 2))).add
      ((PointedDifferentialAlgebra.pairConsistencyIndicator.eq_zero_of_zsmul_eq_zero.mul (PointedDifferentialAlgebra.pairConsistencyIndicator.id2.pow e)).pow (Fintype.card (SymplecticIndex g × Fin r))))
  refine ⟨c₁, fun T k X Y q v₀ U pt q0 hQBound sp st mem => ?_⟩
  have hT := pt.1
  have hτ : tau2 T ∈ siegelProof g := hT.2
  have hYNonneg : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have hBeta := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at hBeta
  obtain ⟨D, P, hD, pj, hU⟩ := consequence_of_common_and_shared _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have hDPos := pj.1
  have hDRealNeZero : (D : ℝ) ≠ 0 := by exact_mod_cast hDPos.ne'
  have hPowNonneg : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (SymplecticIndex g × Fin r) := by positivity
  have hBoundNonneg : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have hNonneg : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ hChiBound => ?_⟩
  have a1 : ThetaMatrixArithmetic.realMatrix (queryKey ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • ThetaMatrixArithmetic.realMatrix (queryKey P) - (D : ℝ) • 1 := by
    ext i j
    simp only [ThetaMatrixArithmetic.realMatrix, queryKey, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have hScheduleNeg : ∀ {R : Type} [CommRing R] (A : MatrixFamily g R), rowSchedule (Fin r) (-A) = -rowSchedule (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, hSigmaSpec, key⟩ := hEquivC.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨hDPos, by
    have hTransposeEq : Pᵀ * rowSchedule (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (rowSchedule (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [hScheduleNeg, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, hTransposeEq]
    rw [pj.2.2.1]; module, by
    have : rowSchedule (Fin r) (hcLe2 (tau2 T)) * ThetaMatrixArithmetic.realMatrix (queryKey P) = ThetaMatrixArithmetic.realMatrix (queryKey P) * rowSchedule (Fin r) (hcLe2 (tau2 T)) := pj.2.2.2
    change _ * ThetaMatrixArithmetic.realMatrix _ = ThetaMatrixArithmetic.realMatrix _ * _
    rw [a1, hScheduleNeg]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show MixedShimura2.realMatrix (queryKey ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have hProdNe : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, hThetaSpec, fd, le, hChainDim, hFibre, hIndep, hFibreInterp, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero hProdNe)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have hRealMatrixEq : ∀ i j, realMatrix (hqFixed q v₀) i j = v₀ i j / q := fun i j => by simp [realMatrix, hqFixed, div_eq_inv_mul]
  have hKey : ∀ (A : ReducedFourVertexData r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : SymplecticIndex g × Fin r → ℤ,
      withinBounds k' Z (r * a) (r * a) ((∏ j, twistedTranslate (-J (Fin g) ℤ) (survives N' fun i => x (i, j)) (ThetaAndLieBounds.realOrder (tau2 T))
        fun i => flattenMatrix ((lowerUnit T + realMatrix (hqFixed q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := withinBounds.abelianProd (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => lowerTail (tau2 T) (survives N' fun i => x (i, j)) ((lowerUnit T + realMatrix (hqFixed q v₀)) *ᵥ augmentedCoords fun i => A i j) *
        ex (intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := exists_rescale_of_dvd d hProdNe fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := exists_rescale_of_dvd (N := q * 1) ⟨4 * D ^ 2, by ring⟩ hProdNe (v₀ *ᵥ fun i => A i j)
      rw [← mulVec_rescale_eq v₀ hRealMatrixEq, survives_one2] at e2
      rw [shiftedCentralBlock, lowerTail_shift_factor, e1, e2, ← scaledChar_add, mul_div_assoc]
      exact withinBounds.exists_root_of_pow_eq N2 hFibre (exp_halfForm_pow_eq_one hProdNe _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ex_sum3, ← Finset.sum_div] at this
    simp only [thetaTranslate_eq_lowerTail]
    exact this
  have hTheta := ((ThetaAndLieBounds.theta_standard_rational E.fr.hOneLeL4 E.fr.hSetup (ThetaAndLieBounds.dist2 E.fr.hOneLeL4) g).2 _ hτ).1
  have hNz := nz _ _ _ _ g hTheta (ThetaAndLieBounds.two_pow_d_le_D g _ hτ)
  have two : ∀ A B : ReducedFourVertexData r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • ThetaMatrixArithmetic.realMatrix (queryKey P) - (D : ℝ) • 1) *ᵥ flattenMatrix ((lowerUnit T + realMatrix (hqFixed q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        flattenMatrix ((lowerUnit T + realMatrix (hqFixed q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ withinBounds k' Z (r * a) (r * a) F ∧
      withinBounds k' Z (r * a + (Finset.univ : Finset (SymplecticIndex g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => hNz fun i => flattenMatrix ((lowerUnit T + realMatrix (hqFixed q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, hZetaSpec⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have hAdjointPair := hZetaSpec (flattenMatrix ((lowerUnit T + realMatrix (hqFixed q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at hAdjointPair
    refine ⟨_, _, ?_, hKey B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      withinBounds.sum2 _ fun m => withinBounds.exists_root_of_pow_eq N2 hFibre (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (hKey A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (ex_ne_zero4 _)) (pow_ne_zero _ hThetaSpec)
      have : survives 2 (fun i => ((η j i : ℕ) : ℤ)) = ThetaMatrixArithmetic.cellsFromWires (η j) := by ext i; simp [survives, ThetaMatrixArithmetic.cellsFromWires]
      rw [this]; exact mul_ne_zero (expTwoPiI_ne_zero _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← hAdjointPair]
      ring
  obtain ⟨r1, r2⟩ := real_projector_eigen_and_kills pj hU hχ mem
  have va : ∀ a b : MixedShimura2.IsPowerProductForm g r ℝ, flattenMatrix (a + b) = flattenMatrix a + flattenMatrix b := fun _ _ => rfl
  have hFlattenSmul : ∀ a b : MixedShimura2.IsPowerProductForm g r ℝ, flattenMatrix (a - b) = flattenMatrix a - flattenMatrix b := fun _ _ => rfl
  have hMapCast : ∀ (R : Type) [CommRing R] (A : ReducedFourVertexData r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have hOneBound : ∀ i j, |(1 : ReducedFourVertexData r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, hFBound, hGBound, hFG, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [hOneBound i j, hChiBound i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [hOneBound i j, hChiBound i j])) (by
      rw [hMapCast, hMapCast, map_add, map_sub, map_one, ← hMapCast, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), hFlattenSmul,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ hDRealNeZero]
      module)
  obtain ⟨F', G', hFZeroBound, hGZeroBound, hFGZero, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [hMapCast, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (ex_ne_zero4 _)] at e2
  have hyPolar : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) fun i => (1 + χ) i j) / 2 =
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * shiftedCentralBlock T (hqFixed q v₀)).trace +
      (∑ j, intQuadraticForm (shiftedCentralBlock T (hqFixed q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [sum_quadExp_eq_trace, sum_quadExp_eq_trace, hMapCast, hMapCast ℂ (1 - χ), map_add, map_sub, map_one, ← hMapCast]
    simp only [transpose_add, transpose_sub, transpose_one, hyPolar, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (shiftedCentralBlock T (hqFixed q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, Siegel2.ValuationGaloisDescent.ex_add, ← mul_assoc, mul_left_inj' (ex_ne_zero4 _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨approxVec, ht⟩ := isAlgebraic_height_le_of_bounded (k := k') (x := ![1, β]) h1 hIndep (mul_ne_zero (mul_ne_zero hSigmaSpec hFZeroBound) hFBound)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact hFGZero.mul hGBound, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact hFG.mul hGZeroBound⟩)
  have := pt.2.1
  have p0 := height_nonneg_of_annihilated h0 (bounded_annihilators_of_field_coordinates h0 (ne T hT) pt.2.2.2.1).2
  have hqLe : (q : ℝ) ≤ Y + 2 := by exact_mod_cast hQBound.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, hChainDim.trans (Nat.mul_le_mul_left _ ?_), by simpa using approxVec 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have hCardLe : ((Finset.univ : Finset (SymplecticIndex g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (SymplecticIndex g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have hCastEq2 : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [hCastEq2, Nat.cast_add C] at hBeta
    generalize r * a = b at ht hBeta
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hBeta (by linarith))
    have := mul_le_mul_of_nonneg_left hFibreInterp e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg hPowNonneg p0, mul_nonneg hBoundNonneg p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]

end MixedShimura2.ValuationGaloisDescent
