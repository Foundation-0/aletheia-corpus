/- Reading edition
Introduces paired row products and binary field expressions cutting out admissible loci,
proves vanishing for commuting matrices, polynomial height bounds, and holomorphic
extension, then assembles the admissibility characterization.
-/

import P.MixedShimura.R.RationalSpansAndIntegerPairings
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open Siegel2.uniformHeightOrSubspace.G

def upperRightBlockLift (T : CoordinateFamily (g + r)) : MixedShimura2.IsPowerProductForm g r ℂ := fromRows (traceOrthogonalCenter T) 0
def pairedRowProduct (P : Fin r → Fin r → MatrixFamily g ℂ) (b : MixedShimura2.IsPowerProductForm g r ℂ) (T : CoordinateFamily (g + r)) : Matrix (Fin g) (Fin r) ℂ :=
  periodGraphQuotient (tau2 T) * (upperRightBlockLift T - b - blockMatrixAction P (upperRightBlockLift T - b))
def BinaryField (P : Fin r → Fin r → MatrixFamily g ℂ) (b : MixedShimura2.IsPowerProductForm g r ℂ) (c : ReducedFourVertexData r ℂ) (T : CoordinateFamily (g + r)) : ReducedFourVertexData r ℂ :=
  T.submatrix (Fin.natAdd g) (Fin.natAdd g) - c + (2 : ℂ)⁻¹ • scaledBoxBudget (upperRightBlockLift T - b) (blockMatrixAction P (upperRightBlockLift T - b) + b)

theorem upper_right_block_of_point (τ : CoordinateFamily g) (v : MixedShimura2.IsPowerProductForm g r ℝ) (s : CoordinateFamily r) : traceOrthogonalCenter (point2 τ v s) = periodGraphQuotient τ * local_rules v := by
  ext i j
  simp [traceOrthogonalCenter, point2]
theorem of_real_matrix_eq_from_rows (v : MixedShimura2.IsPowerProductForm g r ℝ) : local_rules v = fromRows (local_rules v.toRows₁) (local_rules v.toRows₂) := by ext (i | i) j <;> rfl
theorem period_row_eq_transpose_mul_J {τ : CoordinateFamily g} (h : τ.IsSymm) : periodGraphQuotient τ = (periodGraphInclusion τ)ᵀ * J (Fin g) ℂ := by
  rw [periodGraphInclusion, transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, h.eq, periodGraphQuotient]
  simp
theorem period_mul_commuting_mul_inclusion_eq_zero (l1 : coefficientNorm2) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {x : MatrixFamily g ℝ} (hx : hcLe2 τ * x = x * hcLe2 τ) :
    periodGraphQuotient τ * local_rules x * periodGraphInclusion τ = 0 := by
  obtain ⟨-, h2, -, -, h5⟩ := (l1 g).1 τ h
  have e1 : local_rules (hcLe2 τ) * periodGraphInclusion τ = I • periodGraphInclusion τ := (h5 _).2 rfl
  have e2 : (local_rules (hcLe2 τ))ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * local_rules (hcLe2 τ)) := by
    have := congrArg local_rules h2
    rw [of_real_matrix_add, of_real_matrix_mul4, of_real_matrix_mul4, show local_rules (J (Fin g) ℝ) = J (Fin g) ℂ from map_J2 ofRealHom,
      show local_rules (0 : MatrixFamily g ℝ) = 0 by ext; simp [local_rules]] at this
    exact eq_neg_of_add_eq_zero_left this
  have hMulLocal : periodGraphQuotient τ * local_rules (hcLe2 τ) = -(I • periodGraphQuotient τ) := by
    rw [period_row_eq_transpose_mul_J h.1, ← Matrix.smul_mul, ← transpose_smul, ← e1, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, e2,
      Matrix.mul_neg, neg_neg]
  have hCongr := congrArg (fun y => periodGraphQuotient τ * local_rules y * periodGraphInclusion τ) hx
  simp only [of_real_matrix_mul4] at hCongr
  rw [← Matrix.mul_assoc, hMulLocal, ← Matrix.mul_assoc, Matrix.mul_assoc _ (local_rules (hcLe2 τ)), e1, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, neg_eq_iff_add_eq_zero, ← add_smul] at hCongr
  exact (smul_eq_zero.1 hCongr).resolve_left (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem interp (l1 : coefficientNorm2) (base_ad_cube_mul_vec : MixedCoordinateStatement) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (P : Fin r → Fin r → MatrixFamily g ℚ)
    (hP : ∀ j k, hcLe2 (tau2 T) * realMatrix (P j k) = realMatrix (P j k) * hcLe2 (tau2 T)) (b : MixedShimura2.IsPowerProductForm g r ℂ) (c : ReducedFourVertexData r ℂ) :
    pairedRowProduct (fun j k => ratMatrixToComplex3 (P j k)) b T = periodGraphQuotient (tau2 T) * (local_rules (lowerUnit T) - b - weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) (local_rules (lowerUnit T) - b)) ∧
    (weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) (local_rules (lowerUnit T) - b) = local_rules (lowerUnit T) - b → ∃ f, BinaryField (fun j k => ratMatrixToComplex3 (P j k)) b c T =
      hSignSq T - (c + (2 : ℂ)⁻¹ • symplecticBracket ℂ b (local_rules (lowerUnit T))) -
        (2 : ℂ)⁻¹ • symplecticBracket ℂ (local_rules (lowerUnit T) - b) (weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) f)) := by
  have hτ : tau2 T ∈ siegelProof g := hT.2
  have hz : traceOrthogonalCenter T = periodGraphQuotient (tau2 T) * local_rules (lowerUnit T) := by
    conv_lhs => rw [← ((base_ad_cube_mul_vec g r).1 T hT).1]
    exact upper_right_block_of_point _ _ _
  have h1 : upperRightBlockLift T = local_rules (lowerUnit T) - periodGraphInclusion (tau2 T) * local_rules (lowerUnit T).toRows₂ := by
    rw [upperRightBlockLift, hz, periodGraphQuotient, periodGraphInclusion, fromRows_mul]
    conv_lhs => rw [of_real_matrix_eq_from_rows, fromCols_mul_fromRows]
    ext (i | i) j
    · simp only [fromRows_apply_inl, Matrix.one_mul, Matrix.neg_mul, Matrix.sub_apply, ← sub_eq_add_neg]; rfl
    · simp only [fromRows_apply_inr, Matrix.one_mul, Matrix.sub_apply, Matrix.zero_apply]; exact (sub_self _).symm
  have h2 : periodGraphQuotient (tau2 T) * (periodGraphInclusion (tau2 T) * local_rules (lowerUnit T).toRows₂) = 0 := by
    rw [← Matrix.mul_assoc, periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows]
    simp
  have h3 : periodGraphQuotient (tau2 T) * weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) (periodGraphInclusion (tau2 T) * local_rules (lowerUnit T).toRows₂) = 0 := by
    change periodGraphQuotient (tau2 T) * blockMatrixAction _ _ = 0
    simp only [blockMatrixAction, Matrix.mul_sum, ← Matrix.mul_assoc, ← of_real_matrix_real_matrix, period_mul_commuting_mul_inclusion_eq_zero l1 hτ (hP _ _), Matrix.zero_mul,
      Finset.sum_const_zero]
  have h4 : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = hSignSq T - (2 : ℂ)⁻¹ • symplecticBracket ℂ (upperRightBlockLift T) (local_rules (lowerUnit T)) := by
    rw [← bracket_eq_bilinear_apply, scaledBoxBudget, upperRightBlockLift, of_real_matrix_eq_from_rows, fromRows_symplectic_pairing, fromRows_symplectic_pairing, hSignSq]
    simp
  have h5 : symplecticBracket ℂ (periodGraphInclusion (tau2 T) * local_rules (lowerUnit T).toRows₂)
      (weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) (periodGraphInclusion (tau2 T) * local_rules (lowerUnit T).toRows₂)) = 0 :=
    bracket_eq_zero_of_pairing_eq_zero (by rw [transpose_mul, Matrix.mul_assoc _ (periodGraphInclusion _)ᵀ, ← period_row_eq_transpose_mul_J hτ.1, Matrix.mul_assoc, h3, Matrix.mul_zero])
  have hDecomp : upperRightBlockLift T - b = local_rules (lowerUnit T) - b - periodGraphInclusion (tau2 T) * local_rules (lowerUnit T).toRows₂ := by rw [h1]; abel
  refine ⟨?_, fun h => ⟨periodGraphInclusion (tau2 T) * local_rules (lowerUnit T).toRows₂, ?_⟩⟩
  · change periodGraphQuotient _ * (_ - weightedCopiesLinear _ _) = _
    rw [hDecomp, map_sub _ (local_rules (lowerUnit T) - b)]
    simp only [Matrix.mul_sub, h2, h3, sub_zero]
  · change _ - c + _ • symplecticBracket ℂ _ (weightedCopiesLinear _ _ + b) = _
    rw [h4, hDecomp, map_sub (weightedCopiesLinear _) (local_rules (lowerUnit T) - b), h, h1]
    simp only [map_sub, map_add, LinearMap.sub_apply, bracket_self3, h5]
    module

theorem bound_of_period_mul_bound (base_ad_cube_mul_vec : MixedCoordinateStatement) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) (x : MixedShimura2.IsPowerProductForm g r ℝ) {X η : ℝ} (hX : 2 ≤ X) (hg : (g : ℝ) ≤ X)
    (hη : 0 ≤ η) (hc : Control X (hcLe2 τ)) (hz : Control η (periodGraphQuotient τ * local_rules x)) : Control (X ^ 3 * η) (local_rules x) := by
  obtain ⟨-, h1, h2, -⟩ := (base_ad_cube_mul_vec g r).2.1 τ h x 0 isSymm_zero
  rw [lowerUnit, h1, upper_right_block_of_point, ← Matrix.mul_assoc] at h2
  have a1 : Control η ((periodGraphQuotient τ * local_rules x).map re) := fun i j => (abs_re_le_norm _).trans (hz i j)
  have a2 : Control η ((periodGraphQuotient τ * local_rules x).map im) := fun i j => (abs_im_le_norm _).trans (hz i j)
  have a3 : Fintype.card (Fin g) * (X * η) ≤ X * (X * η) :=
    mul_le_mul_of_nonneg_right (by simpa using hg) (by positivity)
  have hEqZero3 : η + X * (X * η) ≤ X ^ 3 * η := by
    have : 1 + X * X ≤ X ^ 3 := by nlinarith
    nlinarith
  refine entryBound_ofReal_iff.2 ?_
  rw [← h2]
  rintro (i | i) j
  · exact (isLinearApproach_sub a1 (coeff_degree_bound_mul (x := τ.map re * (τ.map im)⁻¹) (fun a b => hc (.inl a) (.inl b)) a2) i j).trans
      (by linarith)
  · exact (isLinearApproach_neg (coeff_degree_bound_mul (x := (τ.map im)⁻¹) (fun a b => hc (.inr a) (.inl b)) a2) i j).trans (by linarith)

theorem pairedRow_binaryField_height_bounds {X : ℝ} (hX : 2 ≤ X) (hg : (Fintype.card (SymplecticIndex g) : ℝ) ≤ X) (hr : (Fintype.card (Fin r) : ℝ) ≤ X)
    {P : Fin r → Fin r → MatrixFamily g ℂ} {b : MixedShimura2.IsPowerProductForm g r ℂ} {c : ReducedFourVertexData r ℂ} {T : CoordinateFamily (g + r)} (hP : ∀ j k, Control (X ^ 1) (P j k))
    (hb : Control (X ^ 1) b) (hc : Control (X ^ 1) c) (hT : Control (X ^ 1) T) : Control (X ^ 10) (pairedRowProduct P b T) ∧ Control (X ^ 14) (BinaryField P b c T) := by
  have h0 : (1 : ℝ) ≤ X ^ 1 := by linarith [pow_one X]
  have hz : Control (X ^ 1) (upperRightBlockLift T) := by
    rintro (i | i) j
    · exact hT _ _
    · exact norm_zero.le.trans (by linarith)
  have hy : Control (X ^ 2) (upperRightBlockLift T - b) := bound_mono8 (isLinearApproach_sub hz hb) (pow_add_self_le_pow_succ hX 1)
  have hs : ∀ j k : Fin r, Control (X ^ 0) (single k j (1 : ℂ)) := fun j k a b => by
    simp only [single, Matrix.of_apply]
    split_ifs <;> simp
  have ha : Control (X ^ 7) (blockMatrixAction P (upperRightBlockLift T - b)) :=
    linearApproach_sum hX hr fun j => linearApproach_sum hX hr fun k => matrix_mul_pow_bound hX hr (matrix_mul_pow_bound hX hg (hP j k) hy) (hs j k)
  have ho : Control (X ^ 1) (periodGraphQuotient (tau2 T)) := by
    rintro i (j | j)
    · exact (isLinearApproach_one i j).trans h0
    · exact (norm_neg _).le.trans (hT _ _)
  have hPowZero : Control (X ^ 0) (J (Fin g) ℂ) := by
    rw [pow_zero]
    rintro (i | i) (j | j)
    · exact norm_zero.le.trans zero_le_one
    · exact isLinearApproach_neg isLinearApproach_one i j
    · exact isLinearApproach_one i j
    · exact norm_zero.le.trans zero_le_one
  have hq : Control (X ^ 8) (blockMatrixAction P (upperRightBlockLift T - b) + b) := bound_mono8 (isLinearApproach_add ha (linearApproach_mono_pow hX hb (by norm_num))) (pow_add_self_le_pow_succ hX 7)
  have hk : Control (X ^ 13) (scaledBoxBudget (upperRightBlockLift T - b) (blockMatrixAction P (upperRightBlockLift T - b) + b)) :=
    bound_mono8 (isLinearApproach_sub (matrix_mul_pow_bound hX hg (matrix_mul_pow_bound hX hg (entryBound_transpose hq) hPowZero) hy) (matrix_mul_pow_bound hX hg (matrix_mul_pow_bound hX hg (entryBound_transpose hy) hPowZero) hq))
      (pow_add_self_le_pow_succ hX 12)
  refine ⟨matrix_mul_pow_bound hX hg ho (bound_mono8 (isLinearApproach_sub (linearApproach_mono_pow hX hy (by norm_num)) ha) (pow_add_self_le_pow_succ hX 7)),
    bound_mono8 (isLinearApproach_add (linearApproach_mono_pow hX (bound_mono8 (isLinearApproach_sub (fun i j => hT _ _) hc) (pow_add_self_le_pow_succ hX 1)) (by norm_num))
      fun i j => le_trans ?_ (hk i j)) (pow_add_self_le_pow_succ hX 13)⟩
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem pairedRow_binaryField_extend (P : Fin r → Fin r → MatrixFamily g ℂ) (b : MixedShimura2.IsPowerProductForm g r ℂ) (c : ReducedFourVertexData r ℂ) : EntrywiseHolomorphicAlongFamilies (pairedRowProduct P b) ∧ EntrywiseHolomorphicAlongFamilies (BinaryField P b c) := by
  have hz : EntrywiseHolomorphicAlongFamilies (upperRightBlockLift : CoordinateFamily (g + r) → _) := by
    rintro (i | i) j
    · exact fun _ h => h _ _
    · exact fun _ _ => differentiable_const _
  have hy := hz.sub2 (EntrywiseHolomorphicAlongFamilies.const b)
  have ha : EntrywiseHolomorphicAlongFamilies fun T : CoordinateFamily (g + r) => blockMatrixAction P (upperRightBlockLift T - b) :=
    EntrywiseHolomorphicAlongFamilies.sum2 fun j => EntrywiseHolomorphicAlongFamilies.sum2 fun k => ((EntrywiseHolomorphicAlongFamilies.const (P j k)).mul hy).mul (EntrywiseHolomorphicAlongFamilies.const _)
  have ho : EntrywiseHolomorphicAlongFamilies fun T : CoordinateFamily (g + r) => periodGraphQuotient (tau2 T) := by
    rintro i (j | j)
    · exact fun _ _ => differentiable_const _
    · exact fun _ h => (h _ _).neg
  have hq := ha.add (EntrywiseHolomorphicAlongFamilies.const b)
  exact ⟨ho.mul (hy.sub2 ha), ((EntrywiseHolomorphicAlongFamilies.sub' _ _).sub2 (EntrywiseHolomorphicAlongFamilies.const c)).add
    ((((hq.translateWitt.mul (EntrywiseHolomorphicAlongFamilies.const _)).mul hy).sub2 ((hy.translateWitt.mul (EntrywiseHolomorphicAlongFamilies.const _)).mul hq)).smul _)⟩

theorem scaleFilter (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (auxInput6 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) : AdmissibleLocusCharacterization := by
  intro g r b c 𝔥 B L 𝔮 hc ht hj T hT
  obtain ⟨e0, hs, -⟩ := (base_ad_cube_mul_vec g r).1 T hT
  have hα : IsLowFixingSymplectic (jacobiBlockMatrix 1 b c) := (((rho_inv_mul_rho g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have hs' : (hSignSq T - local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (lowerUnit T))).IsSymm := by
    refine hs.sub (IsSymm.map ((hc.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, scaledBoxBudget, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨a1, a2, a3, hEqZero3, hAckBound⟩ := (base_ad_cube_mul_vec g r).2.1 (tau2 T) hT.2 (lowerUnit T - realMatrix b) _ hs'
  have e1 := hAckBound 1 (one_mem _) b c hc
  have t1 : toR (1 : MatrixFamily g ℚ) = 1 := Matrix.map_one _ (by simp) (by simp)
  rw [((routing_lower_bound g).2.2.1 _).1, t1, Matrix.one_mul, sub_add_cancel, bracket_eq_bilinear_apply _ (lowerUnit T - realMatrix b), map_sub, bracket_self3, sub_zero, ← bracket_eq_bilinear_apply,
    sub_add_cancel, e0] at e1
  have e2 := (((hAdmissible42 g r _ a1).2.1 𝔥 B L ht).1)
  rw [a2, a3, hEqZero3] at e2
  rw [← e2]
  have hu : IsUnit (jacobiBlockMatrix 1 b c).det := SymplecticGroup.symplectic_det hα.1
  constructor
  · intro h
    have hi := (auxInput6 g r _ hα).1
    have := (((auxInput6 g r _ hi).2.2.2 𝔮 (mk true 𝔥 B L) fun A => by
      rw [hj, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
        Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T hT).2.1 h
    rw [← congrArg (rationalSymplecticAction (jacobiBlockMatrix 1 b c)⁻¹) e1, ← ((hPullData g r _ a1).2.2.2 _ hα).2.2 _ hi, nonsing_inv_mul _ hu,
      ((routing_lower_bound (g + r)).2.2.1 _).1] at this
    exact this
  · intro h
    have := (((auxInput6 g r _ hα).2.2.2 _ _ hj).2.2 _ a1).2.1 h
    rwa [e1] at this

end MixedShimura2.Special2.MainReduction3
