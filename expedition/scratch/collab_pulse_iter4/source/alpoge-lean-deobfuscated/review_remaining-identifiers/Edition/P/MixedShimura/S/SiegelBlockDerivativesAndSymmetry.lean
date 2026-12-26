/- Reading edition
Introduces matrix derivative bookkeeping with sum, product and inverse rules, computes
real and imaginary parts of the lower Schur-complement block, and bounds a pairing by a
negative trace.
-/

import Mathlib
import P.MixedShimura.M.MinimalLieDataForMixedFamilies
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization.SymplecticGrowth
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
variable {G g r : ℕ}

def finiteIndex (i j : Fin G) : archimedeanSum G := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem sym_apply_index2 (v : Point3 G) (i j : Fin G) : sym v i j = v (finiteIndex i j) := by
  unfold sym finiteIndex; rw [of_apply]; split_ifs <;> rfl
theorem sym_isSymm (v : Point3 G) : (sym v).IsSymm := by
  ext i j
  rw [transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.2 h]
  · rfl
  · simp [sym, h.le, not_le.2 h]
theorem sym_unsym_of_transpose_eq {τ : CoordinateFamily G} (h : τ.IsSymm) : sym (upperTriangularCoords τ) = τ := by
  ext i j
  unfold sym; rw [of_apply]; split_ifs
  · rfl
  · exact h.apply i j
theorem sym_add_smul (v w : Point3 G) (c : ℂ) : sym (v + c • w) = sym v + c • sym w := by
  ext i j; simp [sym_apply_index2]

section MatrixNorms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def hasMatrixDerivAt (f : E → Matrix m n ℝ) (x : E) (f' : E → Matrix m n ℝ) : Prop := matrixAnalyticOn ℝ f {x} ∧ ∀ z, hNoPrimeFactor ℝ f x z = f' z
theorem hasMatrixDerivAt.mk' {f f' : E → Matrix m n ℝ} (h : ∀ i j, AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j) : hasMatrixDerivAt f x f' :=
  ⟨fun i j _ hy => hy ▸ (h i j).1, fun z => by ext i j; exact (h i j).2 z⟩
theorem hasMatrixDerivAt.toSubmodule2 {f f' : E → Matrix m n ℝ} (h : hasMatrixDerivAt f x f') (i j) : AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j := ⟨h.1 i j x rfl, fun z => congrFun₂ (h.2 z) i j⟩
theorem hasMatrixDerivAt.add {f f' k k' : E → Matrix m n ℝ} (h : hasMatrixDerivAt f x f') (h' : hasMatrixDerivAt k x k') :
    hasMatrixDerivAt (fun y => f y + k y) x fun z => f' z + k' z := hasMatrixDerivAt.mk' fun i j =>
  ⟨(h.toSubmodule2 i j).1.add (h'.toSubmodule2 i j).1, fun z => by
    rw [Matrix.add_apply, ← (h.toSubmodule2 i j).2, ← (h'.toSubmodule2 i j).2]
    exact congrArg (· z) (fderiv_fun_add (h.toSubmodule2 i j).1.differentiableAt (h'.toSubmodule2 i j).1.differentiableAt)⟩
theorem hasMatrixDerivAt.smul {f f' : E → Matrix m n ℝ} (h : hasMatrixDerivAt f x f') (c : ℝ) : hasMatrixDerivAt (fun y => c • f y) x fun z => c • f' z :=
  hasMatrixDerivAt.mk' fun i j => ⟨(analyticAt_const (v := c)).mul (h.toSubmodule2 i j).1, fun z => by
    rw [Matrix.smul_apply, ← (h.toSubmodule2 i j).2]
    exact congrArg (· z) (fderiv_fun_const_smul (h.toSubmodule2 i j).1.differentiableAt c)⟩
theorem hasMatrixDerivAt.neg2 {f f' : E → Matrix m n ℝ} (h : hasMatrixDerivAt f x f') : hasMatrixDerivAt (fun y => -f y) x fun z => -f' z := by
  simpa using h.smul (-1)
theorem hasMatrixDerivAt.sub2 {f f' k k' : E → Matrix m n ℝ} (h : hasMatrixDerivAt f x f') (h' : hasMatrixDerivAt k x k') :
    hasMatrixDerivAt (fun y => f y - k y) x fun z => f' z - k' z := by simpa only [sub_eq_add_neg] using h.add h'.neg2
theorem hasMatrixDerivAt.translateWitt {f f' : E → Matrix m n ℝ} (h : hasMatrixDerivAt f x f') : hasMatrixDerivAt (fun y => (f y)ᵀ) x fun z => (f' z)ᵀ :=
  hasMatrixDerivAt.mk' fun i j => h.toSubmodule2 j i
theorem hasMatrixDerivAt.stackRows {f f' : E → Matrix l n ℝ} {k k' : E → Matrix m n ℝ} (h : hasMatrixDerivAt f x f') (h' : hasMatrixDerivAt k x k') :
    hasMatrixDerivAt (fun y => fromRows (f y) (k y)) x fun z => fromRows (f' z) (k' z) := hasMatrixDerivAt.mk' fun i j => by
  rcases i with i | i
  exacts [h.toSubmodule2 i j, h'.toSubmodule2 i j]
theorem hasMatrixDerivAt.mul (u1 : hNeg) [Fintype m] {f f' : E → Matrix l m ℝ} {k k' : E → Matrix m n ℝ} (h : hasMatrixDerivAt f x f') (h' : hasMatrixDerivAt k x k') :
    hasMatrixDerivAt (fun y => f y * k y) x fun z => f' z * k x + f x * k' z :=
  have a := (u1 ℝ E {x}).1 l m n f k h.1 h'.1
  ⟨a.1, fun z => by rw [a.2 x rfl, h.2, h'.2]⟩
theorem hasMatrixDerivAt.inv2 (u1 : hNeg) (hLeMul3 : MatrixInvDetDerivative) [Fintype n] [DecidableEq n] {f f' : E → Matrix n n ℝ} (h : hasMatrixDerivAt f x f')
    (h0 : (f x).det ≠ 0) : hasMatrixDerivAt (fun y => (f y)⁻¹) x fun z => -((f x)⁻¹ * f' z * (f x)⁻¹) :=
  ⟨((u1 ℝ E {x}).2.2 n f h.1).2.2 fun _ hy => hy ▸ h0, fun z => by rw [(hLeMul3 ℝ E n f x z h.1 h0).1, h.2]⟩
end MatrixNorms

theorem sym_submatrix_map_deriv {m n : Type} (a : m → Fin G) (b : n → Fin G) (φ : ℂ →L[ℝ] ℝ) (x : Point3 G) :
    hasMatrixDerivAt (fun y : Point3 G => ((sym y).submatrix a b).map φ) x fun y => ((sym y).submatrix a b).map φ := hasMatrixDerivAt.mk' fun i j => by
  have e : (fun y : Point3 G => ((sym y).submatrix a b).map φ i j) =
      φ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : archimedeanSum G => ℂ) (finiteIndex (a i) (b j))) :=
    funext fun y => congrArg φ (sym_apply_index2 y _ _)
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ x, fun z => ?_⟩
  rw [e, ContinuousLinearMap.fderiv]; exact (congrFun e z).symm
theorem sym_I_smul_re_im {m n : Type} (a : m → Fin G) (b : n → Fin G) (z : Point3 G) :
    ((sym (I • z)).submatrix a b).map re = -((sym z).submatrix a b).map im ∧
      ((sym (I • z)).submatrix a b).map im = ((sym z).submatrix a b).map re := by
  constructor <;> ext i j <;> simp [sym_apply_index2]
theorem lower_block_re_im_formula (T : CoordinateFamily (g + r)) :
    (hSignSq T).map re = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map re + (2 : ℝ)⁻¹ •
      ((-(((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im))ᵀ * (traceOrthogonalCenter T).map re +
        ((traceOrthogonalCenter T).map re)ᵀ * (-(((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im))) ∧
    (hSignSq T).map im = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map im + (2 : ℝ)⁻¹ •
      ((-(((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im))ᵀ * (traceOrthogonalCenter T).map im +
        ((traceOrthogonalCenter T).map im)ᵀ * (-(((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im))) := by
  unfold hSignSq lowerUnit
  rw [toRows₂_fromRows, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp]
  generalize -(((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im) = u
  constructor <;> ext i j <;>
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, local_rules, smul_eq_mul, add_re, add_im, re_ofReal_mul,
      im_ofReal_mul, re_sum, im_sum, re_mul_ofReal, im_mul_ofReal]

theorem fromRows_symplectic_identity {X Y invY X' Y' : Matrix (Fin g) (Fin g) ℝ} {A B A' B' : Matrix (Fin g) (Fin r) ℝ} (P' : ReducedFourVertexData r ℝ)
    (h : ∀ M : Matrix (Fin g) (Fin r) ℝ, Y * (invY * M) = M) (hX : Xᵀ = X) (hX' : X'ᵀ = X') (hY : invYᵀ = invY) :
    fromRows (-B' - (-Y' * (invY * B) + X * (-(invY * X' * invY) * B + invY * A'))) (-(-(invY * X' * invY) * B + invY * A')) =
      -(fromBlocks (X * invY) (-(Y + X * invY * X)) invY (-(invY * X)) *
        fromRows (A' - (X' * (invY * B) + X * (-(invY * Y' * invY) * B + invY * B'))) (-(-(invY * Y' * invY) * B + invY * B'))) ∧
    P' + (2 : ℝ)⁻¹ • ((-(-(invY * X' * invY) * B + invY * A'))ᵀ * B + (-(invY * B))ᵀ * A' +
        (A'ᵀ * -(invY * B) + Bᵀ * -(-(invY * X' * invY) * B + invY * A'))) =
      P' + (2 : ℝ)⁻¹ • ((-(-(invY * Y' * invY) * B + invY * B'))ᵀ * A + (-(invY * B))ᵀ * A' +
        (A'ᵀ * -(invY * B) + Aᵀ * -(-(invY * Y' * invY) * B + invY * B'))) - (2 : ℝ)⁻¹ • scaledBoxBudget (fromRows (A - X * (invY * B)) (-(invY * B)))
        (fromRows (A' - (X' * (invY * B) + X * (-(invY * Y' * invY) * B + invY * B'))) (-(-(invY * Y' * invY) * B + invY * B'))) := by
  constructor
  · rw [fromBlocks_mul_fromRows, fromRows_neg, fromRows_ext_iff]
    constructor <;>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h] <;> abel
  · generalize -(invY * Y' * invY) * B + invY * B' = d
    rw [add_sub_assoc, ← smul_sub]
    refine congrArg (fun M => P' + (2 : ℝ)⁻¹ • M) ?_
    simp only [scaledBoxBudget, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
      Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_add, transpose_sub, transpose_mul, hX, hX', hY, neg_neg,
      neg_zero, Matrix.mul_zero]
    abel

theorem upper_block_isSymm (y : Point3 (g + r)) : (tau2 (sym y)).IsSymm := (sym_isSymm y).submatrix _
theorem upper_block_coords_analytic (x : Point3 (g + r)) : AnalyticAt ℂ (fun y => upperTriangularCoords (tau2 (sym y))) x := AnalyticAt.pi fun p => by
  simp only [upperTriangularCoords, tau2, submatrix_apply, sym_apply_index2]
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : archimedeanSum (g + r) => ℂ) _).analyticAt x

theorem derivative_formula_from_inputs : CoordinateAnalyticityFromInputs := by
  intro u1 hLeMul3 g r x hx
  have hd : ((tau2 (sym x)).map im).det ≠ 0 := hx.2.2.det_pos.ne'
  have hX := sym_submatrix_map_deriv (Fin.castAdd r) (Fin.castAdd r) reCLM x
  have hY := sym_submatrix_map_deriv (Fin.castAdd r) (Fin.castAdd r) imCLM x
  have hA := sym_submatrix_map_deriv (Fin.castAdd r) (Fin.natAdd g) reCLM x
  have hB := sym_submatrix_map_deriv (Fin.castAdd r) (Fin.natAdd g) imCLM x
  have hP := sym_submatrix_map_deriv (Fin.natAdd g) (Fin.natAdd g) reCLM x
  have hQ := sym_submatrix_map_deriv (Fin.natAdd g) (Fin.natAdd g) imCLM x
  rw [show (⇑reCLM : ℂ → ℝ) = re from rfl] at hX hA hP
  rw [show (⇑imCLM : ℂ → ℝ) = im from rfl] at hY hB hQ
  have hu := (hY.inv2 u1 hLeMul3 hd).mul u1 hB
  have hDiff : hasMatrixDerivAt (fun y => lowerUnit (sym y)) x _ := (hA.sub2 (hX.mul u1 hu)).stackRows hu.neg2
  have h1 := hP.add (((hu.neg2.translateWitt.mul u1 hA).add (hA.translateWitt.mul u1 hu.neg2)).smul 2⁻¹)
  have h2 := hQ.add (((hu.neg2.translateWitt.mul u1 hB).add (hB.translateWitt.mul u1 hu.neg2)).smul 2⁻¹)
  rw [funext fun y => (lower_block_re_im_formula (sym y)).1, funext fun y => (lower_block_re_im_formula (sym y)).2]
  refine ⟨upper_block_coords_analytic x, hDiff.1, h1.1, h2.1, fun z => ?_⟩
  rw [hDiff.2, hDiff.2]
  erw [h1.2, h2.2]
  simp only [(sym_I_smul_re_im _ _ z).1, (sym_I_smul_re_im _ _ z).2]
  refine fromRows_symplectic_identity _ (fun M => mul_nonsing_inv_cancel_left _ _ hd.isUnit) ((upper_block_isSymm x).map re) ((upper_block_isSymm z).map re) ?_
  rw [transpose_nonsing_inv]
  exact congrArg _ ((upper_block_isSymm x).map im)

theorem trace_submatrix_le {Y : Matrix (Fin (g + r)) (Fin (g + r)) ℝ} (hY : Y.PosDef) (N : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) :
    ((N.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ * (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ *
      N.submatrix (Fin.castAdd r) (Fin.natAdd g)).trace ≤ (Nᵀ * Y⁻¹ * N).trace := by
  have h0 : (Y.submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef := hY.submatrix (Fin.castAdd_injective g r)
  obtain ⟨E, e1⟩ : ∃ E : Matrix (Fin g) (Fin (g + r)) ℝ, ∀ {n : Type} (M : Matrix (Fin (g + r)) n ℝ),
      E * M = M.submatrix (Fin.castAdd r) id :=
    ⟨(1 : Matrix _ _ ℝ).submatrix (Fin.castAdd r) id, fun M => by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]⟩
  have hs : Yᵀ = Y := hY.1
  have e2 : E * (Y * Eᵀ) = Y.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
    conv_lhs => rw [← hs, ← transpose_mul, e1, e1]
    ext i j; exact congrFun₂ hs _ _
  have h1 := h0.inv
  have h2 : ∀ M : Matrix (Fin g) (Fin (g + r)) ℝ, E * (Y * (Eᵀ * ((Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ * M))) = M :=
    fun M => by rw [← Matrix.mul_assoc Y, ← Matrix.mul_assoc E, e2, mul_nonsing_inv_cancel_left _ _ h0.det_pos.ne'.isUnit]
  generalize (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ = K at h1 h2
  have hK : Kᵀ = K := h1.1
  have hi : Y⁻¹ᵀ = Y⁻¹ := hY.inv.1
  have a1 := (hY.posSemidef.conjTranspose_mul_mul_same ((Y⁻¹ - Eᵀ * K * E) * N)).trace_nonneg
  have a2 := h1.posSemidef.conjTranspose_mul_mul_same (E * N)
  rw [conjTranspose_eq_transpose_of_trivial] at a1 a2
  rw [show ((Y⁻¹ - Eᵀ * K * E) * N)ᵀ * Y * ((Y⁻¹ - Eᵀ * K * E) * N) = Nᵀ * Y⁻¹ * N - (E * N)ᵀ * K * (E * N) by
    simp only [transpose_mul, transpose_sub, transpose_transpose, hK, hi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2,
      mul_nonsing_inv_cancel_left _ _ hY.det_pos.ne'.isUnit, nonsing_inv_mul_cancel_left _ _ hY.det_pos.ne'.isUnit]
    abel, trace_sub, sub_nonneg] at a1
  refine le_trans ?_ a1
  rw [trace, trace, Fin.sum_univ_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => a2.diag_nonneg) (le_of_eq ?_)
  rw [e1]; rfl

theorem pairing_le_neg_trace : ThetaSubgroupExists := by
  intro g r T hT
  have h0 : ((tau2 T).map im).PosDef := hT.2.submatrix (Fin.castAdd_injective g r)
  have a1 := trace_submatrix_le hT.2 (T.map re)
  have a2 := trace_submatrix_le hT.2 (T.map im)
  rw [show (T.map re)ᵀ = T.map re from hT.1.map re] at a1
  rw [show (T.map im)ᵀ = T.map im from hT.1.map im, mul_nonsing_inv _ hT.2.det_pos.ne'.isUnit, Matrix.one_mul] at a2
  rw [hcLe2, toBlocks_fromBlocks₁₂, trace_neg, neg_neg, trace_add]
  refine le_trans (le_of_eq ?_) (add_le_add a2 a1)
  rw [← trace_add]
  have hX : ((tau2 T).map re)ᵀ = (tau2 T).map re := (hT.1.submatrix _).map re
  have hK : ((tau2 T).map im)⁻¹ᵀ = ((tau2 T).map im)⁻¹ := h0.inv.1
  have h := fun M : Matrix (Fin g) (Fin r) ℝ => mul_nonsing_inv_cancel_left _ M h0.det_pos.ne'.isUnit
  refine congrArg trace (show _ = ((traceOrthogonalCenter T).map im)ᵀ * ((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im +
    ((traceOrthogonalCenter T).map re)ᵀ * ((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map re from ?_)
  simp only [extendModuli, hcLe2, lowerUnit, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_sub, transpose_mul, hX, hK, h, neg_neg]
  abel

end MixedShimura2.AnalyticUniformization.SymplecticGrowth
