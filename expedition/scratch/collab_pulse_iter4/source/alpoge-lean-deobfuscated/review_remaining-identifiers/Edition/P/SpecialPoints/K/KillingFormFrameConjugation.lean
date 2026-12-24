/- Reading edition
Builds column frames from bracket vectors ad(τᵢ)sⱼ and dual frames weighted by the Killing
matrix, and shows they transform equivariantly under Lie automorphisms and interact
correctly with chart projections and complex structure.
-/

import P.PureShimura.C.ChartVectorFieldCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
open PureShimura2 PureShimura2.L Matrix Complex
open PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (holoProj_mulVec_eq antiholoProj_mulVec_eq adjoint_holoProj_eigen adjoint_antiholoProj_eigen holoProj_eq_self_of_eigen positive_proj_eq_self_of_eigen_I)
variable {D : Datum2} {N : ℕ}

abbrev ComplexColumnMatrix (D : Datum2) (ι : Type) := Matrix (Fin D.n) ι ℂ
abbrev smallCols (N : ℕ) := (Fin N ⊕ Fin N) ⊕ Fin N × Fin N
theorem k1_2 : killingMatrix2 D.L ℂ * (killingMatrix2 D.L ℂ)⁻¹ = 1 := mul_nonsing_inv _ (killing_det_ne_zero D.mem).isUnit
theorem k2 : (killingMatrix2 D.L ℂ)⁻¹ * killingMatrix2 D.L ℂ = 1 := nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit
theorem mul_mul_of_mul_eq {a b c d : Type} [Fintype b] [Fintype c] {X : Matrix a b ℂ} {Y : Matrix b c ℂ} {Z : Matrix a c ℂ} (h : X * Y = Z)
    (W : Matrix c d ℂ) : X * (Y * W) = Z * W := by rw [← Matrix.mul_assoc, h]
theorem transpose_mul_apply_eq_mul_vec {a b c : Type} [Fintype b] (X : Matrix a b ℂ) (Y : Matrix b c ℂ) (j : c) : (X * Y)ᵀ j = X *ᵥ Yᵀ j := rfl
theorem eq_zero_of_pos_def_complex_form_eq_zero {M : SquareMatrix N ℝ} (h : M.PosDef) {x : Vec2 N ℂ} (e : star x ⬝ᵥ M.map ofReal *ᵥ x = 0) : x = 0 := by
  have r : (star x ⬝ᵥ M.map ofReal *ᵥ x).re = star (fun i => (x i).re) ⬝ᵥ M *ᵥ (fun i => (x i).re) +
      star (fun i => (x i).im) ⬝ᵥ M *ᵥ fun i => (x i).im := by
    simp [dotProduct, mulVec, Finset.sum_add_distrib]
  rw [e, zero_re] at r
  have a := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).re
  have b := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).im
  have a' : (fun i => (x i).re) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  have b' : (fun i => (x i).im) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  exact funext fun i => Complex.ext (congrFun a' i) (congrFun b' i)
section
variable (s τ : ComplexColumnMatrix D (Fin N))
def segmentProfile : ComplexColumnMatrix D (Fin N × Fin N) := (of fun p => ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2)ᵀ
def R : ComplexColumnMatrix D (smallCols N) := fromCols (fromCols s τ) (segmentProfile s τ)
def R' : ComplexColumnMatrix D (smallCols N) := fromCols (fromCols ((-2⁻¹ : ℂ) • τ) ((-2⁻¹ : ℂ) • s)) ((segmentProfile s τ).submatrix id Prod.swap)
def S' : SquareMatrix D.n ℂ := R s τ * ((R' s τ)ᵀ * killingMatrix2 D.L ℂ)
variable {s τ} {z z' e : SquareMatrix D.n ℂ}
theorem mul_submatrix_prod_swap (M : ComplexColumnMatrix D (Fin N × Fin N)) : z * M.submatrix id Prod.swap = (z * M).submatrix id Prod.swap := rfl
theorem bracket_cols_mul_of_isAut (h : harm D.L z) : segmentProfile (z * s) (z * τ) = z * segmentProfile s τ :=
  Matrix.ext fun i p => (congrFun (h.monoElt (τᵀ p.1) (sᵀ p.2)) i).symm
theorem frames_mul_of_isAut (h : harm D.L z) : R (z * s) (z * τ) = z * R s τ ∧ R' (z * s) (z * τ) = z * R' s τ := by
  simp only [R, R', mul_fromCols, bracket_cols_mul_of_isAut h, mul_submatrix_prod_swap, Matrix.mul_smul, and_self]
theorem frame_product_conj_of_isAut (h : harm D.L z) (u : z * z' = 1) : S' (z * s) (z * τ) * z = z * S' s τ := by
  have := h.killingMatrix2 u
  simp only [S', frames_mul_of_isAut h, transpose_mul, Matrix.mul_assoc] at this ⊢
  rw [this]
variable (c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e)
include c
theorem transpose_mul_killing_eq_killing_mul : eᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * e := matrix_ext_of_dot_mul_vec fun u v => by
  have a : ∀ x, ad D.L ℂ (e *ᵥ x) = e * ad D.L ℂ x := fun x => matrix_ext_of_dot_mul_vec fun p q => by
    rw [ad_mul_vec_antisymm, mulVec_mulVec, ← c, ← mulVec_mulVec, ad_mul_vec_antisymm, mulVec_neg, neg_neg, mulVec_mulVec]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, a, a, c, mul_assoc]
theorem frames_annihilated_of_mul_zero (h1 : e * s = 0) (h2 : e * τ = 0) : e * R s τ = 0 ∧ (R' s τ)ᵀ * killingMatrix2 D.L ℂ * e = 0 := by
  have m : e * segmentProfile s τ = 0 := Matrix.ext fun i p => congrFun (show e *ᵥ ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2 = 0 by
    rw [mulVec_mulVec, c, ← mulVec_mulVec, ← transpose_mul_apply_eq_mul_vec, h1]; exact mulVec_zero _) i
  refine ⟨by simp only [R, mul_fromCols, h1, h2, m, fromCols_zero], ?_⟩
  rw [Matrix.mul_assoc, ← transpose_mul_killing_eq_killing_mul c, ← Matrix.mul_assoc, ← transpose_mul]
  simp only [R', mul_fromCols, Matrix.mul_smul, mul_submatrix_prod_swap, h1, h2, m, smul_zero, submatrix_zero, Pi.zero_apply, fromCols_zero,
    transpose_zero, Matrix.zero_mul]
theorem unipotent_isometry_fixes_projector (hyPos : e * D.complexAdjoint D.y₀ = 0) {r : SquareMatrix D.n ℝ} (hz : z = r.map ofReal) (k : zᵀ * killingMatrix2 D.L ℂ * z = killingMatrix2 D.L ℂ)
    (hComm11 : e * z = z * e) (u : (z - 1) ^ 3 = 0) : z * e = e := by
  have st : ∀ M : SquareMatrix D.n ℂ, D.complexAdjoint D.y₀ * ((z - 1) * M) = 0 → (z - 1) * ((z - 1) * M) = 0 → (z - 1) * M = 0 := fun M h1 h2 => by
    obtain ⟨P, hP⟩ : ∃ P, P = (z - 1) * M := ⟨_, rfl⟩
    rw [← hP] at h1 h2 ⊢
    have hZFixesP : z * P = P := by rwa [sub_mul, one_mul, sub_eq_zero] at h2
    have hZConjTransposeEqTranspose : zᴴ = zᵀ := by rw [hz]; ext i j; simp
    have q : Pᴴ * killingMatrix2 D.L ℂ * P = 0 := by
      have : Pᴴ * killingMatrix2 D.L ℂ * z = Pᴴ * killingMatrix2 D.L ℂ := by
        conv_lhs => rw [← hZFixesP, conjTranspose_mul, hZConjTransposeEqTranspose, mul_assoc Pᴴ, mul_assoc Pᴴ, k]
      conv_lhs => rw [hP, ← mul_assoc, ← hP, mul_sub, this, mul_one, sub_self, zero_mul]
    have m : (D.twistedKillingForm D.y₀).map ofReal = -(killingMatrix2 D.L ℂ * (1 + (2 : ℂ) • D.complexAdjoint D.y₀ ^ 2)) := by
      rw [Datum2.complexAdjoint, ad_complexify, killing_complexify, two_smul, Datum2.twistedKillingForm, two_smul]
      show ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
      simp only [map_neg, map_mul, map_add, map_one, map_pow]
    have hTwistedProductZero : Pᴴ * ((D.twistedKillingForm D.y₀).map ofReal * P) = 0 := by
      rw [m, neg_mul, mul_assoc, add_mul, one_mul, smul_mul_assoc, sq, mul_assoc, h1, mul_zero, smul_zero, add_zero, mul_neg,
        ← mul_assoc, q, neg_zero]
    ext i j
    exact congrFun (eq_zero_of_pos_def_complex_form_eq_zero (x := Pᵀ j) D.mem.2 (congrFun (congrFun hTwistedProductZero j) j)) i
  have cm : (z - 1) * e = e * (z - 1) := by rw [sub_mul, mul_sub, hComm11, one_mul, mul_one]
  have a0 : D.complexAdjoint D.y₀ * e = 0 := (c _).symm.trans hyPos
  have := st e (by rw [cm, mul_mul_of_mul_eq a0, zero_mul]) (st _ (by rw [cm, mul_mul_of_mul_eq cm, mul_assoc, mul_mul_of_mul_eq a0, zero_mul])
    (by rw [← mul_assoc, ← mul_assoc, ← pow_three', u, zero_mul]))
  rwa [sub_mul, one_mul, sub_eq_zero] at this
end

variable (K : scaleFactor5.LocalAlgebraicChart D) {J J' : SquareMatrix K.N ℂ}
def killingLift : ComplexColumnMatrix D (Fin K.N) := (killingMatrix2 D.L ℂ)⁻¹ * K.Aᵀ
theorem lift_transpose_mul_killing : (killingLift K)ᵀ * killingMatrix2 D.L ℂ = K.A := by
  rw [killingLift, transpose_mul, transpose_nonsing_inv, killing_matrix_transpose, Matrix.mul_assoc, k2, Matrix.mul_one, transpose_transpose]
theorem A_mul_proj_eq_self : K.A * D.pm D.y₀ = K.A := by rw [← K.exists_fourth_roots.2, mul_mul_of_mul_eq K.exists_fourth_roots.1, Matrix.one_mul]
theorem transpose_pm_mul_killing : (D.pm D.y₀)ᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * D.bracket2 D.y₀ := by
  have := congrArg transpose (scaleFactor5.ChartVectorFieldCalculus.transpose_proj_killing (D := D) D.y₀)
  rw [transpose_mul, transpose_mul, killing_matrix_transpose, transpose_transpose] at this; exact this.symm
theorem lift_mul_killing_eq_conj_proj : killingLift K * (K.Bᵀ * killingMatrix2 D.L ℂ) = D.bracket2 D.y₀ := by
  rw [killingLift, Matrix.mul_assoc, ← Matrix.mul_assoc K.Aᵀ, ← transpose_mul, K.exists_fourth_roots.2, transpose_pm_mul_killing, mul_mul_of_mul_eq k2, Matrix.one_mul]
theorem killing_mul_lift_eq_one : K.Bᵀ * killingMatrix2 D.L ℂ * killingLift K = 1 := by
  rw [killingLift, Matrix.mul_assoc, mul_mul_of_mul_eq k1_2, Matrix.one_mul, ← transpose_mul, K.exists_fourth_roots.1, transpose_one]
theorem conj_proj_mul_lift : D.bracket2 D.y₀ * killingLift K = killingLift K := by rw [← lift_mul_killing_eq_conj_proj K, Matrix.mul_assoc, killing_mul_lift_eq_one, Matrix.mul_one]
theorem complex_structure_lift_eigen_I (u : Fin K.N → ℂ) : D.complexAdjoint D.y₀ *ᵥ killingLift K *ᵥ u = I • killingLift K *ᵥ u := by
  rw [← conj_proj_mul_lift, ← mulVec_mulVec]; exact adjoint_antiholoProj_eigen D.mem _
theorem complex_adjoint_mul_vec_eq_neg_I_smul (u : Fin K.N → ℂ) : D.complexAdjoint D.y₀ *ᵥ K.B *ᵥ u = -I • K.B *ᵥ u := by
  rw [← K.op.2.2.2.2, ← mulVec_mulVec]; exact adjoint_holoProj_eigen D.mem _
theorem A_mulVec_eq_zero_of_eigen_I {x : Vec2 D.n ℂ} (h : D.complexAdjoint D.y₀ *ᵥ D.complexAdjoint D.y₀ *ᵥ x = I • D.complexAdjoint D.y₀ *ᵥ x) : K.A *ᵥ x = 0 := by
  rw [← A_mul_proj_eq_self, ← mulVec_mulVec, holoProj_mulVec_eq, h, sub_self, smul_zero, mulVec_zero]
theorem A_mul_frame_eq_block : K.A * R (killingLift K * Jᵀ) (K.B * J') = fromCols (fromCols 0 J') 0 := by
  have a : K.A * (killingLift K * Jᵀ) = 0 := Matrix.ext fun i j => congrFun (A_mulVec_eq_zero_of_eigen_I K (x := killingLift K *ᵥ J j) (by
    rw [complex_structure_lift_eigen_I, mulVec_smul, complex_structure_lift_eigen_I])) i
  have m : K.A * segmentProfile (killingLift K * Jᵀ) (K.B * J') = 0 := Matrix.ext fun i p => congrFun (A_mulVec_eq_zero_of_eigen_I K
    (x := ad D.L ℂ (K.B *ᵥ J'ᵀ p.1) *ᵥ killingLift K *ᵥ J p.2) (by
      have := congrArg (· *ᵥ killingLift K *ᵥ J p.2) (ad_bracket_eq_commutator (L := D.L) (permutationTags D.y₀) (K.B *ᵥ J'ᵀ p.1))
      simp only [← Datum2.complexAdjoint.eq_1, complex_adjoint_mul_vec_eq_neg_I_smul, ad_smul, sub_mulVec, ← mulVec_mulVec, complex_structure_lift_eigen_I, mulVec_smul, smul_mulVec, neg_smul, ad_neg,
        neg_mulVec, eq_sub_iff_add_eq, neg_add_cancel] at this
      rw [← this, mulVec_zero, smul_zero])) i
  rw [R, mul_fromCols, mul_fromCols, a, m, mul_mul_of_mul_eq K.exists_fourth_roots.1, Matrix.one_mul]
theorem killing_pair_bracket_entry (x : Vec2 D.n ℂ) (i b : Fin K.N) : x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ (segmentProfile (killingLift K * Jᵀ) (K.B * J'))ᵀ (i, b) =
    (J * (K.A * ad D.L ℂ x * K.B) * J') b i := by
  show x ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ad D.L ℂ (K.B *ᵥ J'ᵀ i) *ᵥ killingLift K *ᵥ J b = (J b ᵥ* (K.A * ad D.L ℂ x * K.B)) ⬝ᵥ J'ᵀ i
  rw [← neg_neg (x ⬝ᵥ _), ← killing_ad_mulVec_left, ad_mul_vec_antisymm, neg_dotProduct, neg_neg, killing_symm, ← dotProduct_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← lift_transpose_mul_killing, ← mulVec_mulVec, dotProduct_mulVec (J b), vecMul_transpose]
variable (j : J' * J = 1)
include j
theorem diag_bracket_sum_eq_half_I : ∑ i, (segmentProfile (killingLift K * Jᵀ) (K.B * J'))ᵀ (i, i) = (I / 2) • permutationTags D.y₀ := by
  rw [← one_mulVec (∑ _, _), ← one_mulVec (_ • _), ← k2, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ (dotProduct_eq _ _ fun x => ?_)
  have t : (D.complexAdjoint D.y₀ * D.complexAdjoint D.y₀ * ad D.L ℂ x).trace = 0 := by
    have a : ∀ u, (ad D.L ℂ u)ᵀ = -(killingMatrix2 D.L ℂ * (ad D.L ℂ u * (killingMatrix2 D.L ℂ)⁻¹)) := fun u => by
      rw [← mul_assoc, ← neg_mul, ← ad_transpose_killing, mul_assoc, k1_2, mul_one]
    have := trace_transpose (D.complexAdjoint D.y₀ * D.complexAdjoint D.y₀ * ad D.L ℂ x)
    simp only [transpose_mul, Datum2.complexAdjoint, a, neg_mul, mul_neg, neg_neg, mul_assoc, mul_mul_of_mul_eq k2, one_mul, trace_neg] at this
    rw [trace_mul_comm] at this
    simp only [mul_assoc, k2, mul_one] at this
    rw [trace_mul_comm, mul_assoc] at this
    rw [mul_assoc]; exact self_eq_neg.1 this.symm
  rw [dotProduct_comm, dotProduct_comm _ x, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, killing_symm, killing_eq_trace_ad_mul]
  simp only [killing_pair_bracket_entry]
  show (J * (K.A * ad D.L ℂ x * K.B) * J').trace = _
  rw [trace_mul_comm, mul_mul_of_mul_eq j, one_mul, trace_mul_comm, ← Matrix.mul_assoc, K.exists_fourth_roots.2, Datum2.pm, smul_mul_assoc, sub_mul, sq, trace_smul,
    trace_sub, t, smul_mul_assoc, trace_smul, Datum2.complexAdjoint]
  simp only [smul_eq_mul]; ring
theorem frame_product_lift_formula : S' (killingLift K * Jᵀ) (K.B * J') = (killingMatrix2 D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ *
    ad D.L ℂ (Pi.single j 1)).trace) - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.bracket2 D.y₀) := by
  have m : killingMatrix2 D.L ℂ * (segmentProfile (killingLift K * Jᵀ) (K.B * J') * (((segmentProfile (killingLift K * Jᵀ) (K.B * J')).submatrix id Prod.swap)ᵀ * killingMatrix2 D.L ℂ)) =
      of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace := by
    have c : ∀ a p, (killingMatrix2 D.L ℂ * segmentProfile (killingLift K * Jᵀ) (K.B * J') : ComplexColumnMatrix D _) a p =
        (J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') p.2 p.1 := fun a p => by
      rw [← killing_pair_bracket_entry, single_one_dotProduct]; rfl
    conv_lhs => rw [← Matrix.mul_assoc]; rhs; rw [← killing_matrix_transpose, ← transpose_mul, mul_submatrix_prod_swap]
    ext a a'
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [transpose_apply, submatrix_apply, id, c, Prod.swap]
    show ((J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') * (J * (K.A * ad D.L ℂ (Pi.single a' 1) * K.B) * J')).trace = _
    rw [← mul_assoc, trace_mul_comm, of_apply, ← K.exists_fourth_roots.2]
    simp only [Matrix.mul_assoc, mul_mul_of_mul_eq j, Matrix.one_mul]
    rw [trace_mul_comm K.B]
    simp only [Matrix.mul_assoc]
  have t : Jᵀ * J'ᵀ = 1 := by rw [← transpose_mul, j, transpose_one]
  rw [← m, mul_mul_of_mul_eq k2, one_mul, S', R, R', transpose_fromCols, transpose_fromCols, fromRows_mul, fromRows_mul, fromCols_mul_fromRows,
    fromCols_mul_fromRows]
  simp only [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, mul_mul_of_mul_eq t, mul_mul_of_mul_eq j,
    Matrix.one_mul, lift_mul_killing_eq_conj_proj, lift_transpose_mul_killing, K.exists_fourth_roots.2]
  module
omit j

structure CentralProjectionAndInverse (e Ψ : SquareMatrix D.n ℂ) : Prop where
  hIdem4 : e * e = e
  c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e
  hyPos : e * D.complexAdjoint D.y₀ = 0
  hOrderAux : Ψ * ((killingMatrix2 D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.bracket2 D.y₀)) = 1
structure CoordinateFamily (e g g' : SquareMatrix D.n ℂ) (J J' : SquareMatrix N ℂ) : Prop where
  hm : harm D.L g
  gg : g * g' = 1
  inv_mul5 : J' * J = 1
  eg : e * g = e ∧ g * e = e
def augmentedFrameMatrix (e g : SquareMatrix D.n ℂ) (J J' : SquareMatrix K.N ℂ) : ComplexColumnMatrix D (smallCols K.N ⊕ Fin D.n) := fromCols (R (g * (killingLift K * Jᵀ)) (g * (K.B * J'))) e
def dualFrameMatrix (e Ψ g g' : SquareMatrix D.n ℂ) (J J' : SquareMatrix K.N ℂ) : Matrix (smallCols K.N ⊕ Fin D.n) (Fin D.n) ℂ :=
  fromRows ((R' (g * (killingLift K * Jᵀ)) (g * (K.B * J')))ᵀ * killingMatrix2 D.L ℂ * (g * Ψ * g')) e
def LogarithmicSupports : Matrix (smallCols K.N ⊕ Fin D.n) (smallCols K.N ⊕ Fin D.n) ℂ := diagonal (Sum.elim (Sum.elim (Sum.elim 1 0) 1) 1)
def WeightedSlTwoNormEstimate : Matrix (smallCols K.N ⊕ Fin D.n) (Fin D.n) ℂ := fromRows (fromRows (fromRows (K.Bᵀ * killingMatrix2 D.L ℂ) 0) 0) 0
theorem weighted_rows_mul_conj_proj : WeightedSlTwoNormEstimate K * D.bracket2 D.y₀ = WeightedSlTwoNormEstimate K := by
  simp only [WeightedSlTwoNormEstimate, fromRows_mul, Matrix.zero_mul, ← lift_mul_killing_eq_conj_proj K, mul_mul_of_mul_eq (killing_mul_lift_eq_one K), Matrix.one_mul]

end PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
