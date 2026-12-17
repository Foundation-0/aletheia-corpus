/- Reading edition
Analyzes block matrices built from a complex structure squaring to minus one, computing
entries, determinants, real and imaginary parts, invertibility of sums and how commutator
shifts change the components.

The key cancellation follows from H² = −1. Set P = H − i·1 and Q = H + i·1.
Then PH = −iP and HQ = iQ, so P(HZ − ZH)Q = −2iPZQ. Adding 2iZ to the
commutator therefore gives P(HZ − ZH + 2iZ)Q = 0.

If HX − XH = −2iX, multiply this equation on the left and on the right by H.
Adding the two resulting equations gives H²X − XH² = −2i(HX + XH).
Since H² = −1, we get HX + XH = 0. Combining this sum with the original
difference gives HX = −iX and XH = iX.
-/

import P.MixedShimura.A.AnalyticUniformizationFramework
import P.PureShimura.A.ArithmeticPeriodDomainDatum

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura3.EmbeddingCompatibility
open Matrix Complex PureShimura2
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic siegelProof hcLe2 coefficientNorm2 periodGraphQuotient periodGraphInclusion)
open Siegel2.AnalyticUniformization (upperTriangularCoords sym)
open MixedShimura2 (toSubmodule2 scaledBoxBudget LieBlockAlgebraStatement MixedCoordinateStatement ComplexStructureEquivariance local_rules tau2 lowerUnit hSignSq siegelBlockMatrices IsPowerProductForm ReducedFourVertexData e3)
section
variable {g r : ℕ} {R R' : Type} [Field R] [Field R'] (f : R →+* R')
theorem map_symplectic_matrix : (J (Fin g) R).map f = J (Fin g) R' := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
theorem toSubmodule2_map (c : R) (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (S : ReducedFourVertexData r R) : (toSubmodule2 c a v S).map f = toSubmodule2 (f c) (a.map f) (v.map f) (S.map f) := by
  have := fun i j => show f (J (Fin g) R i j) = _ from congrFun (congrFun (map_symplectic_matrix f) i) j
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3 g r).surjective j <;>
    simp [toSubmodule2, MixedShimura2.matrixBlock, this, mul_apply, one_apply, apply_ite f]
theorem of_real_matrix_mul2 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : local_rules (A * B) = local_rules A * local_rules B := Matrix.map_mul (f := ofRealHom)
end
section
variable {𝒜 : Type} [Ring 𝒜] [Algebra ℂ 𝒜] {H H₀ X : 𝒜}
theorem complex_structure_factor_identities (h : H * H = -1) : (H - I • 1) * H = -I • (H - I • 1) ∧ H * (H + I • 1) = I • (H + I • 1) ∧
    (H - I • 1) * (H + I • 1) = 0 ∧ (H + I • 1) * (H - I • 1) = 0 := by
  simp only [sub_mul, mul_add, add_mul, mul_sub, h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> match_scalars <;> simp
theorem shifted_commutator_vanishes_between_factors (h : H * H = -1) (Z : 𝒜) : (H - I • 1) * (H * Z - Z * H + (2 * I) • Z) * (H + I • 1) = 0 := by
  obtain ⟨a, b, -⟩ := complex_structure_factor_identities h
  generalize H - I • 1 = P at *
  generalize H + I • 1 = Q at *
  rw [mul_add, mul_sub, ← mul_assoc, a, add_mul, sub_mul, mul_assoc P (Z * H), mul_assoc Z, b]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  module
theorem left_right_eigenvalues_of_commutator (h : H * H = -1) (e : H * X - X * H = -(2 * I) • X) : H * X = -I • X ∧ X * H = I • X := by
  have a : H * _ = H * _ := congrArg (H * ·) e
  have b : _ * H = _ * H := congrArg (· * H) e
  rw [mul_sub, ← mul_assoc, h, mul_smul_comm, neg_one_mul] at a
  rw [sub_mul, mul_assoc X, h, smul_mul_assoc, mul_neg_one, mul_assoc] at b
  have s : H * X + X * H = 0 := (smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1
    (by linear_combination (norm := module) a + b)
  exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • e + (2 : ℂ)⁻¹ • s,
    by linear_combination (norm := module) (2 : ℂ)⁻¹ • s - (2 : ℂ)⁻¹ • e⟩
theorem hLower8 (h : H * H = -1) (h₀ : H₀ * H₀ = -1) (u : IsUnit (H + H₀)) (x : X * H₀ = I • X) {c : ℂ}
    (e : (H - I • 1) * (c • H₀ + X) * (H + I • 1) = 0) : (H - I • 1) * (c • (H₀ + I • 1) + X) = 0 := u.mul_left_eq_zero.1 (by
  rw [show H + H₀ = (H + I • 1) + (H₀ - I • 1) by abel, mul_add _ (H + I • 1), mul_assoc _ _ (H₀ - I • 1), add_mul _ X, smul_mul_assoc,
    (complex_structure_factor_identities h₀).2.2.2, mul_sub X, x, mul_smul_comm, mul_one, sub_self, smul_zero, add_zero, mul_zero, add_zero, smul_add, add_right_comm,
    mul_add _ _ (c • I • 1), add_mul _ _ (H + I • 1), e, mul_smul_comm, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc,
    (complex_structure_factor_identities h).2.2.1, smul_zero, smul_zero, add_zero])
end
variable {g r : ℕ} {T T' : CoordinateFamily (g + r)}
section
variable {R : Type} [Field R] {c : R} {a : MatrixFamily g R} {v : IsPowerProductForm g r R} {S : ReducedFourVertexData r R} {X : MatrixFamily (g + r) R}
def centralBlock2 {R : Type} (X : MatrixFamily (g + r) R) : ReducedFourVertexData r R := X.submatrix (fun i => e3 g r (.inr (.inl i))) fun j => e3 g r (.inr (.inr j))
theorem central_block_of_block_matrix : centralBlock2 (toSubmodule2 c a v S) = S := by ext; simp [centralBlock2, toSubmodule2, MixedShimura2.matrixBlock]
theorem block_apply_inl_inl (i j) : toSubmodule2 c a v S (e3 g r (.inl i)) (e3 g r (.inl j)) = a i j := by simp [toSubmodule2, MixedShimura2.matrixBlock]
theorem block_apply_inl_inr_inr (i j) : toSubmodule2 c a v S (e3 g r (.inl i)) (e3 g r (.inr (.inr j))) = v i j := by simp [toSubmodule2, MixedShimura2.matrixBlock]
theorem block_det_ne_zero (hc : c ≠ 0) (ha : a.det ≠ 0) : (toSubmodule2 c a v S).det ≠ 0 := by
  rw [toSubmodule2, MixedShimura2.matrixBlock, det_reindex_self]
  intro e
  obtain ⟨u, ne, h⟩ := exists_mulVec_eq_zero_iff.2 e
  obtain ⟨p, l, t, rfl⟩ : ∃ p l t, u = Sum.elim p (Sum.elim l t) :=
    ⟨u ∘ .inl, u ∘ .inr ∘ .inl, u ∘ .inr ∘ .inr, by ext (i | i | i) <;> rfl⟩
  simp only [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, fromCols_mulVec_sumElim, fromRows_mulVec, zero_mulVec, zero_add,
    smul_mulVec, one_mulVec] at h
  obtain rfl : t = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inr j))
  obtain rfl : p = 0 := eq_zero_of_mulVec_eq_zero ha (funext fun i => by simpa using congrFun h (.inl i))
  obtain rfl : l = 0 := funext fun j => by simpa [hc] using congrFun h (.inr (.inl j))
  exact ne (by simp)
theorem degree4 [CharZero R] : X * toSubmodule2 1 0 0 0 - toSubmodule2 1 0 0 0 * X = (2 : R) • X ↔ X = toSubmodule2 0 0 0 (centralBlock2 X) := by
  rw [show (toSubmodule2 1 0 0 0 : MatrixFamily (g + r) R) = diagonal (Sum.elim 0 (Sum.elim (-1) 1) ∘ (e3 g r).symm) by
    ext i j
    obtain ⟨i | i | i, rfl⟩ := (e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3 g r).surjective j <;>
      simp [toSubmodule2, MixedShimura2.matrixBlock, diagonal_apply, one_apply, apply_ite (Neg.neg : R → R)], ← Matrix.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm (X i j), ← sub_mul, mul_eq_mul_right_iff]
  obtain ⟨i | i | i, rfl⟩ := (e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3 g r).surjective j <;>
    simp [toSubmodule2, MixedShimura2.matrixBlock, centralBlock2] <;> norm_num
end
section
variable (l : coefficientNorm2) (M : LieBlockAlgebraStatement) (hwLe : ComplexStructureEquivariance) (h : T ∈ siegelBlockMatrices g r)
include hwLe h
theorem complex_structure_eigenvalue_identities : MixedShimura2.inducedMap T * MixedShimura2.inducedMap T = -1 ∧ MixedShimura2.inducedMap T * periodGraphInclusion T = I • periodGraphInclusion T ∧ periodGraphQuotient T * MixedShimura2.inducedMap T = -I • periodGraphQuotient T := by
  have u := (hwLe g r T h).1.isUnit
  refine ⟨?_, (((hwLe g r T h).2.1 _).2 rfl).1, ?_⟩
  · rw [MixedShimura2.inducedMap, mul_assoc, mul_assoc (MixedShimura2.periodBasisMatrix T), mul_assoc (MixedShimura2.periodBasisMatrix T), nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc _ _ (MixedShimura2.periodBasisMatrix T)⁻¹,
      show fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) = (-1 : MatrixFamily (g + r) ℂ) by
        simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg], neg_one_mul, mul_neg, mul_nonsing_inv _ u]
  · rw [MixedShimura2.inducedMap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show periodGraphQuotient T * MixedShimura2.periodBasisMatrix T * (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) =
      -I • (periodGraphQuotient T * MixedShimura2.periodBasisMatrix T) by
      rw [MixedShimura2.periodBasisMatrix, mul_fromCols, show periodGraphQuotient T * periodGraphInclusion T = 0 by simp [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows], fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp, Matrix.smul_mul, Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.mul_one]
include M
theorem graph_re_im_decomposition : (MixedShimura2.inducedMap T).map re = toSubmodule2 0 (hcLe2 (tau2 T)) (-(hcLe2 (tau2 T) * lowerUnit T))
    (-((2 : ℝ) • (hSignSq T).map im) - (2 : ℝ)⁻¹ • scaledBoxBudget (lowerUnit T) (hcLe2 (tau2 T) * lowerUnit T)) ∧ (MixedShimura2.inducedMap T).map im = toSubmodule2 1 0 (lowerUnit T) ((2 : ℝ) • (hSignSq T).map re) := by
  suffices e : MixedShimura2.inducedMap T = local_rules _ + I • local_rules _ by rw [e]; constructor <;> ext <;> simp [local_rules] <;> rfl
  rw [(hwLe g r T h).2.2.1, show ∀ c a v S, local_rules (toSubmodule2 c a v S : MatrixFamily (g + r) ℝ) = _ from toSubmodule2_map ofRealHom,
    show ∀ c a v S, local_rules (toSubmodule2 c a v S : MatrixFamily (g + r) ℝ) = _ from toSubmodule2_map ofRealHom, ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1]
  generalize hcLe2 (tau2 T) * lowerUnit T = w
  generalize scaledBoxBudget (lowerUnit T) w = b
  congr 1
  · simp
  all_goals ext; apply Complex.ext <;> simp [local_rules]
include l
theorem im_re_commutator_eq_central_block : (MixedShimura2.inducedMap T).map im * (MixedShimura2.inducedMap T).map re - (MixedShimura2.inducedMap T).map re * (MixedShimura2.inducedMap T).map im = toSubmodule2 0 0 0 ((4 : ℝ) • (hSignSq T).map im) := by
  rw [(graph_re_im_decomposition M hwLe h).1, (graph_re_im_decomposition M hwLe h).2, ((M g r).1 ℝ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [IsInfinitesimallySymplectic]) ((l g).1 (tau2 T) h.2).2.1,
    show ∀ w, scaledBoxBudget (lowerUnit T) (-w) = -scaledBoxBudget (lowerUnit T) w from fun w => by simp [scaledBoxBudget, sub_eq_add_neg, add_comm]]
  congr 1
  · simp
  · simp
  · module
variable (h' : T' ∈ siegelBlockMatrices g r)
include h'
theorem isUnit_graph_sum : IsUnit (MixedShimura2.inducedMap T + MixedShimura2.inducedMap T') := by
  rw [(hwLe g r T h).2.2.1, (hwLe g r T' h').2.2.1, ← one_smul ℂ (toSubmodule2 I (local_rules (hcLe2 (tau2 T'))) _ _), ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1,
    isUnit_iff_isUnit_det]
  refine (block_det_ne_zero (by simp [← two_mul]) ?_).isUnit
  have p := (((l g).1 (tau2 T) h.2).2.2.1.add ((l g).1 (tau2 T') h'.2).2.2.1).det_pos.ne'
  rw [Siegel2.extendModuli, Siegel2.extendModuli, ← neg_add, ← mul_add, ← neg_mul, det_mul] at p
  rw [one_smul, show local_rules (hcLe2 (tau2 T)) + local_rules (hcLe2 (tau2 T')) = ofRealHom.mapMatrix (hcLe2 (tau2 T) + hcLe2 (tau2 T')) from
    (map_add ofRealHom.mapMatrix _ _).symm,
    ← RingHom.map_det]
  exact ofReal_ne_zero.2 (right_ne_zero_of_mul p)
theorem graph_shift_components {S : ReducedFourVertexData r ℂ} (e : MixedShimura2.inducedMap T' = MixedShimura2.inducedMap T + (toSubmodule2 0 0 0 S * MixedShimura2.inducedMap T - MixedShimura2.inducedMap T * toSubmodule2 0 0 0 S)) :
    tau2 T' = tau2 T ∧ lowerUnit T' = lowerUnit T ∧ hSignSq T' = hSignSq T + S := by
  have p : IsInfinitesimallySymplectic (local_rules (hcLe2 (tau2 T))) := by
    have := congrArg ofRealHom.mapMatrix ((l g).1 _ h.2).2.1
    rwa [map_add, map_mul, map_mul, map_zero, RingHom.mapMatrix_apply _ (J _ _), map_symplectic_matrix] at this
  rw [(hwLe g r T h).2.2.1, (hwLe g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [IsInfinitesimallySymplectic]) p, ← one_smul ℂ (toSubmodule2 0 _ _ _),
    ((M g r).1 ℂ _ _ _ _ _ _ _ _ _).1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : tau2 T' = tau2 T := (l g).2.1 h'.2 h.2 (Matrix.map_injective ofReal_injective
    (show local_rules (hcLe2 (tau2 T')) = local_rules (hcLe2 (tau2 T)) by simpa using e.2.1))
  have b : lowerUnit T' = lowerUnit T := Matrix.ext fun i j => by simpa [local_rules] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, show ∀ w : IsPowerProductForm g r ℂ, scaledBoxBudget 0 w = 0 from fun w => by simp [scaledBoxBudget]] at c
  exact ⟨a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) (by linear_combination (norm := module) c)⟩
end
theorem row (hwLe : ComplexStructureEquivariance) (h : T ∈ siegelBlockMatrices g r) (h' : T' ∈ siegelBlockMatrices g r) {X : MatrixFamily (g + r) ℂ} (p1 : (MixedShimura2.inducedMap T' + I • 1) * X = 0)
    (p2 : (MixedShimura2.inducedMap T - I • 1) * (MixedShimura2.inducedMap T' + I • 1 + X) = 0) (i) : let V := (MixedShimura2.inducedMap T' + I • 1 + X) * periodGraphInclusion T'
    V.toRows₂ᵀ.det ≠ 0 ∧ V.toRows₂ᵀ *ᵥ T i = V.toRows₁ i := by
  have hConjEq := congrArg (fun P : MatrixFamily (g + r) ℂ => periodGraphQuotient T * P * periodGraphInclusion T') p2
  beta_reduce at hConjEq
  have hMulIncl : (MixedShimura2.inducedMap T' + I • 1) * periodGraphInclusion T' = (I + I) • periodGraphInclusion T' := by
    rw [Matrix.add_mul, (complex_structure_eigenvalue_identities hwLe h').2.1, Matrix.smul_mul, Matrix.one_mul, add_smul]
  have hMulInclSq : (MixedShimura2.inducedMap T' + I • 1) * ((MixedShimura2.inducedMap T' + I • 1 + X) * periodGraphInclusion T') = ((I + I) * (I + I)) • periodGraphInclusion T' := by
    rw [← Matrix.mul_assoc, mul_add _ _ X, p1, add_zero, Matrix.mul_assoc, hMulIncl, Matrix.mul_smul, hMulIncl, smul_smul]
  rw [← Matrix.mul_assoc, Matrix.mul_sub, (complex_structure_eigenvalue_identities hwLe h).2.2, Matrix.mul_smul, Matrix.mul_one, ← sub_smul, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.mul_zero, Matrix.zero_mul, smul_eq_zero_iff_right (by simp [Complex.ext_iff]; norm_num)] at hConjEq
  generalize (MixedShimura2.inducedMap T' + I • 1 + X) * periodGraphInclusion T' = V at *
  rw [← fromRows_toRows V, periodGraphQuotient, fromCols_mul_fromRows, one_mul, neg_mul, add_neg_eq_zero] at hConjEq
  refine ⟨fun d => ?_, by rw [hConjEq, mulVec_transpose]; rfl⟩
  obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 ((det_transpose _).symm.trans d)
  have := congrArg (· *ᵥ c) hMulInclSq
  beta_reduce at this
  rw [← mulVec_mulVec, ← fromRows_toRows V, fromRows_mulVec, hConjEq, ← mulVec_mulVec, q, mulVec_zero, Sum.elim_zero_zero, mulVec_zero] at this
  exact ne (funext fun j => by simpa [periodGraphInclusion, smul_mulVec, fromRows_mulVec, ← two_mul] using congrFun this (.inr j))
end MixedShimura3.EmbeddingCompatibility
