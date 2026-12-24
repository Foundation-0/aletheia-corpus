/- Reading edition
Develops block coordinates for symmetric period matrices of size g+r, with real and
imaginary parts of products, Siegel membership via positive definiteness, continuity of
the coordinate model and stabilizer finiteness.
-/

import P.MixedShimura.M.MixedSiegelJacobiWeaklySpecialFramework

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.SiegelCoordinateChart
open Matrix Complex Siegel2

variable {g r : ℕ}

def reindexSumFin {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) : Matrix (Fin (g + r)) (Fin (g + r)) R :=
  reindex finSumFinEquiv finSumFinEquiv A
def lowerRightBlock2 (T : CoordinateFamily (g + r)) : CoordinateFamily r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)

theorem ext_finSumFinEquiv {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h : ∀ x y, A (finSumFinEquiv x) (finSumFinEquiv y) = B (finSumFinEquiv x) (finSumFinEquiv y)) : A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  exact h x y

theorem blockReindex_apply {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) (x y : Fin g ⊕ Fin r) :
    reindexSumFin A (finSumFinEquiv x) (finSumFinEquiv y) = A x y := by simp [reindexSumFin]

theorem blocks_of_blockReindex (a : CoordinateFamily g) (b : Matrix (Fin g) (Fin r) ℂ) (c : Matrix (Fin r) (Fin g) ℂ) (d : CoordinateFamily r) :
    tau2 (reindexSumFin (fromBlocks a b c d)) = a ∧ traceOrthogonalCenter (reindexSumFin (fromBlocks a b c d)) = b ∧ lowerRightBlock2 (reindexSumFin (fromBlocks a b c d)) = d :=
  ⟨Matrix.ext fun i j => blockReindex_apply _ (.inl i) (.inl j), Matrix.ext fun i j => blockReindex_apply _ (.inl i) (.inr j),
    Matrix.ext fun i j => blockReindex_apply _ (.inr i) (.inr j)⟩

theorem symm_eq_blockReindex_blocks {T : CoordinateFamily (g + r)} (hT : T.IsSymm) : T = reindexSumFin (fromBlocks (tau2 T) (traceOrthogonalCenter T) (traceOrthogonalCenter T)ᵀ (lowerRightBlock2 T)) :=
  ext_finSumFinEquiv fun x y => by
    rw [blockReindex_apply]
    rcases x with i | i <;> rcases y with j | j
    exacts [rfl, rfl, hT.apply _ _, rfl]

section
variable {l m n : Type} [Fintype m]
theorem cast_mul2 (A : Matrix l m ℝ) (B : Matrix m n ℝ) : local_rules (A * B) = local_rules A * local_rules B := Matrix.map_mul (f := ofRealHom)
theorem mul_complexify_re (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * local_rules B).map re = A.map re * B := by
  ext i j; simp [local_rules, Matrix.mul_apply, re_sum]
theorem mul_complexify_im (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * local_rules B).map im = A.map im * B := by
  ext i j; simp [local_rules, Matrix.mul_apply, im_sum]
theorem transpose_complexify_mul_im (A : Matrix m l ℝ) (B : Matrix m n ℂ) : ((local_rules A)ᵀ * B).map im = Aᵀ * B.map im := by
  ext i j; simp [local_rules, Matrix.mul_apply, im_sum]
end

theorem periodQuotient_mul_eq (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℂ) : periodGraphQuotient τ * v = v.toRows₁ - τ * v.toRows₂ := by
  conv_lhs => rw [← fromRows_toRows v]
  rw [periodGraphQuotient, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, sub_eq_add_neg]

theorem periodQuotient_mul_re (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) : (periodGraphQuotient τ * local_rules v).map re = v.toRows₁ - τ.map re * v.toRows₂ := by
  rw [periodQuotient_mul_eq, ← mul_complexify_re]; ext i j; rfl

theorem periodQuotient_mul_im (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) : (periodGraphQuotient τ * local_rules v).map im = -(τ.map im * v.toRows₂) := by
  rw [periodQuotient_mul_eq, ← mul_complexify_im]; ext i j; exact zero_sub _

theorem periodQuotient_mul_lowerUnit {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : periodGraphQuotient (tau2 T) * local_rules (lowerUnit T) = traceOrthogonalCenter T := by
  have hu : IsUnit ((tau2 T).map im).det := hT.2.2.det_pos.ne'.isUnit
  have h1 := periodQuotient_mul_re (tau2 T) (lowerUnit T)
  have h2 := periodQuotient_mul_im (tau2 T) (lowerUnit T)
  conv_rhs at h1 => rw [lowerUnit, toRows₁_fromRows, toRows₂_fromRows, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
  conv_rhs at h2 => rw [lowerUnit, toRows₂_fromRows, Matrix.mul_neg, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
  exact Matrix.ext fun i j => Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem add_corner_eq_pointToModel {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) (S : CoordinateFamily r) : T + idempotent_combination_mul g S = point2 (tau2 T) (lowerUnit T) (hSignSq T + S) := by
  rw [point2, periodQuotient_mul_lowerUnit hT, hSignSq, add_right_comm, add_sub_cancel_right]
  refine ext_finSumFinEquiv fun x y => ?_
  rw [Matrix.add_apply, show idempotent_combination_mul g S = reindexSumFin _ from rfl, blockReindex_apply, ← reindexSumFin, blockReindex_apply]
  rcases x with i | i <;> rcases y with j | j
  exacts [add_zero _, add_zero _, (add_zero _).trans (hT.1.apply _ _), rfl]

theorem symmetrized_product_isSymm (V Z : Matrix (Fin g) (Fin r) ℂ) : ((2 : ℂ)⁻¹ • (Vᵀ * Z + Zᵀ * V)).IsSymm :=
  IsSymm.smul (by rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    add_comm]) _

theorem pointToModel_mem_and_coords {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : IsPowerProductForm g r ℝ) {s : CoordinateFamily r} (hs : s.IsSymm) :
    point2 τ v s ∈ siegelBlockMatrices g r ∧ tau2 (point2 τ v s) = τ ∧ lowerUnit (point2 τ v s) = v ∧ hSignSq (point2 τ v s) = s := by
  have h1 : tau2 (point2 τ v s) = τ := (blocks_of_blockReindex _ _ _ _).1
  have h2 : traceOrthogonalCenter (point2 τ v s) = periodGraphQuotient τ * local_rules v := (blocks_of_blockReindex _ _ _ _).2.1
  have h3 : lowerUnit (point2 τ v s) = v := by
    rw [lowerUnit, h1, h2, periodQuotient_mul_re, periodQuotient_mul_im, Matrix.mul_neg, nonsing_inv_mul_cancel_left _ _ hτ.2.det_pos.ne'.isUnit,
      Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel, neg_neg, fromRows_toRows]
  refine ⟨⟨(hτ.1.fromBlocks rfl (hs.sub (symmetrized_product_isSymm _ _))).submatrix _, (congrArg (· ∈ siegelProof g) h1).mpr hτ⟩, h1, h3, ?_⟩
  rw [hSignSq, h2, h3, ← lowerRightBlock2, show lowerRightBlock2 (point2 τ v s) = _ from (blocks_of_blockReindex _ _ _ _).2.2, sub_add_cancel]

theorem mem_siegel_iff_posDef_im {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) : T ∈ siegelProof (g + r) ↔ ((hSignSq T).map im).PosDef := by
  have hY : ((tau2 T).map im).PosDef := hT.2.2
  have e1 : T.map im = (fromBlocks ((tau2 T).map im) ((traceOrthogonalCenter T).map im) ((traceOrthogonalCenter T).map im)ᴴ ((lowerRightBlock2 T).map im)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    conv_lhs => rw [symm_eq_blockReindex_blocks hT.1, reindexSumFin, reindex_apply, ← submatrix_map, fromBlocks_map]
    rfl
  have e2 : (hSignSq T).map im = (lowerRightBlock2 T).map im - ((traceOrthogonalCenter T).map im)ᴴ * ((tau2 T).map im)⁻¹ * (traceOrthogonalCenter T).map im := by
    have h1 := transpose_complexify_mul_im (lowerUnit T).toRows₂ (traceOrthogonalCenter T)
    have h2 := mul_complexify_im (traceOrthogonalCenter T)ᵀ (lowerUnit T).toRows₂
    have h3 : (((tau2 T).map im)⁻¹)ᵀ = ((tau2 T).map im)⁻¹ := hY.inv.isHermitian
    conv_rhs at h1 => rw [lowerUnit, toRows₂_fromRows, transpose_neg, transpose_mul, h3, Matrix.neg_mul]
    conv_rhs at h2 => rw [lowerUnit, toRows₂_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, transpose_map]
    ext i j
    have h4 := congrFun (congrFun h1 i) j
    have h5 := congrFun (congrFun h2 i) j
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.map_apply, Matrix.neg_apply] at h4 h5
    simp only [hSignSq, lowerRightBlock2, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_im,
      inv_mul_eq_div, div_ofNat_im, h4, h5]
    ring
  haveI := hY.isUnit.invertible
  have k : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.PosDef ↔ A.PosSemidef ∧ A.det ≠ 0 :=
    fun A => ⟨fun h => ⟨h.posSemidef, h.det_pos.ne'⟩, fun h => h.1.posDef_iff_det_ne_zero.2 h.2⟩
  rw [show T ∈ siegelProof (g + r) ↔ (T.map im).PosDef from and_iff_right hT.1, k, k, e1, e2, posSemidef_submatrix_equiv,
    det_submatrix_equiv_self, hY.fromBlocks₁₁, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    mul_ne_zero_iff_left hY.det_pos.ne']

theorem periodInclusion_blockReindex (τ : CoordinateFamily g) (Z : Matrix (Fin g) (Fin r) ℂ) (Z' : Matrix (Fin r) (Fin g) ℂ) (W : CoordinateFamily r) :
    periodGraphInclusion (reindexSumFin (fromBlocks τ Z Z' W)) = (fromBlocks (periodGraphInclusion τ) (fromRows Z 0) (fromRows Z' 0) (fromRows W 1)).submatrix
      (e3 g r).symm finSumFinEquiv.symm := by
  have e : (1 : CoordinateFamily (g + r)) = reindexSumFin (fromBlocks 1 0 0 1) := by rw [fromBlocks_one, reindexSumFin, reindex_apply, submatrix_one_equiv]
  ext i j
  obtain ⟨x, rfl⟩ := (e3 g r).surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, periodGraphInclusion, e]
  rcases x with (i | i) | i | i
  · exact (blockReindex_apply _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (blockReindex_apply _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (blockReindex_apply _ (.inr i) y).trans (by cases y <;> rfl)
  · exact (blockReindex_apply _ (.inr i) y).trans (by cases y <;> rfl)

theorem action_mul_reindex_compat {γ : MatrixFamily g ℂ} {τ τ' d : CoordinateFamily g} (hτ : τ'.IsSymm) (h : γ * periodGraphInclusion τ = periodGraphInclusion τ' * d) (v : IsPowerProductForm g r ℝ) (s : CoordinateFamily r) :
    jacobiBlockMatrix γ (local_rules v) s * periodGraphInclusion (reindexSumFin (r := r) (fromBlocks τ 0 0 0)) =
      periodGraphInclusion (point2 τ' v s) * reindexSumFin (fromBlocks d (local_rules v.toRows₂) 0 1) := by
  rw [point2, ← reindexSumFin, periodInclusion_blockReindex, periodInclusion_blockReindex, jacobiBlockMatrix, matrixBlock, reindexSumFin, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv,
    fromBlocks_multiply, fromBlocks_multiply, show local_rules v.toRows₂ = (local_rules v).toRows₂ from rfl]
  generalize local_rules v = V
  have e1 : (periodGraphQuotient τ' * V)ᵀ = -(Vᵀ * J (Fin g) ℂ * periodGraphInclusion τ') := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_neg, periodGraphQuotient, periodGraphInclusion, J, transpose_fromCols, fromBlocks_mul_fromRows,
      transpose_neg, hτ.eq, fromRows_neg]
    simp
  have e2 : periodGraphInclusion τ' * V.toRows₂ + fromRows (periodGraphQuotient τ' * V) 0 = V := by
    rw [periodQuotient_mul_eq, periodGraphInclusion, fromRows_mul, Matrix.one_mul]
    ext (i | i) j <;> simp
  have e3 : Vᵀ * J (Fin g) ℂ * V = V.toRows₂ᵀ * (periodGraphQuotient τ' * V) - (periodGraphQuotient τ' * V)ᵀ * V.toRows₂ := by
    have hMatEq : Vᵀ * J (Fin g) ℂ * (fromRows (periodGraphQuotient τ' * V) 0 : IsPowerProductForm g r ℂ) = V.toRows₂ᵀ * (periodGraphQuotient τ' * V) := by
      generalize periodGraphQuotient τ' * V = Z
      conv_lhs => rw [← fromRows_toRows V]
      rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
      simp
    rw [← hMatEq, e1, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc _ (periodGraphInclusion τ'), ← Matrix.mul_add, add_comm, e2]
  congr 2
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, h]
  · rw [fromRows_zero, Matrix.mul_zero, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_one, e2, Matrix.mul_zero,
      zero_add, zero_add]
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, fromRows_mul, fromRows_mul, Matrix.zero_mul, Matrix.zero_mul,
      e1, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc _ γ, h, Matrix.mul_assoc _ (periodGraphInclusion τ')]
  · rw [fromRows_zero, Matrix.mul_zero, zero_add, fromBlocks_mul_fromRows, fromRows_mul, e3]
    ext (i | i) j
    · simp; ring
    · simp

theorem mul_periodInclusion_eq_fromRows {G : ℕ} (A : MatrixFamily G ℂ) (T : CoordinateFamily G) :
    A * periodGraphInclusion T = fromRows (A.toBlocks₁₁ * T + A.toBlocks₁₂) (A.toBlocks₂₁ * T + A.toBlocks₂₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [periodGraphInclusion, fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one]

theorem action_eq_of_mul_eq {G : ℕ} {α : MatrixFamily G ℚ} {T T' k k' : CoordinateFamily G} (hk : IsUnit k.det) (hk' : IsUnit k'.det)
    (h : α.map (Rat.cast : ℚ → ℂ) * periodGraphInclusion T * k = periodGraphInclusion T' * k') : rationalSymplecticAction α T = T' := by
  rw [mul_periodInclusion_eq_fromRows, periodGraphInclusion, fromRows_mul, fromRows_mul, Matrix.one_mul] at h
  obtain ⟨h1, h2⟩ := fromRows_inj h
  rw [← h2, det_mul] at hk'
  rw [← h2, ← Matrix.mul_assoc] at h1
  rw [rationalSymplecticAction, ((isUnit_iff_isUnit_det k).2 hk).mul_right_cancel h1,
    mul_nonsing_inv_cancel_right _ _ (isUnit_of_mul_isUnit_left hk')]

theorem map_symplecticForm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem map_action_comm (γ : MatrixFamily g ℚ) (b : IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ) (f : ℚ →+* ℂ) :
    (jacobiBlockMatrix γ b c).map f = jacobiBlockMatrix (γ.map f) (b.map f) (c.map f) := by
  rw [jacobiBlockMatrix, jacobiBlockMatrix, ← map_symplecticForm f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) ℚ * γ = A
  generalize bᵀ * J (Fin g) ℚ * b = B
  ext i j
  obtain ⟨x, rfl⟩ := (e3 g r).surjective i
  obtain ⟨y, rfl⟩ := (e3 g r).surjective j
  rcases x with i | i | i <;> rcases y with j | j | j <;> simp [matrixBlock, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]

theorem action_pointToModel (gramBounds2 : GramDeterminantBounds) (auxInput8 : JacobiGroupLiftStatement) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (v : IsPowerProductForm g r ℝ) (s : CoordinateFamily r) {γ : MatrixFamily g ℚ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : IsPowerProductForm g r ℚ) (c : ReducedFourVertexData r ℚ) : rationalSymplecticAction (jacobiBlockMatrix γ b c) (point2 τ v s) =
      point2 (rationalSymplecticAction γ τ) (toR γ * v + realMatrix b) (s + local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) (toR γ * v))) := by
  have hs := (((gramBounds2 g).2.2.2 γ hγ).2 τ hτ).1
  have hd : IsUnit ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂).det := by
    by_contra hc
    have h := hs.2.det_pos
    rw [rationalSymplecticAction, nonsing_inv_apply_not_isUnit _ hc, Matrix.mul_zero, Matrix.map_zero _ zero_im] at h
    rcases isEmpty_or_nonempty (Fin g) with h0 | h0
    · exact hc (by rw [det_isEmpty]; exact isUnit_one)
    · exact h.ne' det_zero
  have h1 : γ.map (Rat.castHom ℂ) * periodGraphInclusion τ = periodGraphInclusion (rationalSymplecticAction γ τ) *
      ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂) := by
    rw [mul_periodInclusion_eq_fromRows, periodGraphInclusion, fromRows_mul, Matrix.one_mul, rationalSymplecticAction, nonsing_inv_mul_cancel_right _ _ hd]; rfl
  have h2 : γ.map (Rat.castHom ℂ) ∈ symplecticGroup (Fin g) ℂ := by
    rw [SymplecticGroup.mem_iff, ← map_symplecticForm (Rat.castHom ℂ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      SymplecticGroup.mem_iff.1 hγ]
  have hk : ∀ (d : CoordinateFamily g) (u : Matrix (Fin g) (Fin r) ℂ), IsUnit d.det → IsUnit (reindexSumFin (fromBlocks d u 0 1)).det :=
    fun d u h => by rwa [reindexSumFin, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
  have q : ∀ {m n : Type} (A : Matrix m n ℚ), local_rules (realMatrix A) = A.map (Rat.castHom ℂ) := fun A => by
    ext i j; simp [local_rules, realMatrix]
  have hLocalMul : local_rules (toR γ * v) = γ.map (Rat.castHom ℂ) * local_rules v := by rw [cast_mul2, ← q]; rfl
  have hLocalAct : local_rules (scaledBoxBudget (realMatrix b) (toR γ * v)) = scaledBoxBudget (b.map (Rat.castHom ℂ)) (γ.map (Rat.castHom ℂ) * local_rules v) := by
    rw [← hLocalMul, ← q, scaledBoxBudget, scaledBoxBudget, ← map_symplecticForm ofRealHom]
    generalize toR γ * v = w
    refine (Matrix.map_sub _ ofReal_sub _ _).trans ?_
    rw [← local_rules, ← local_rules, cast_mul2, cast_mul2, cast_mul2, cast_mul2]
    rfl
  refine action_eq_of_mul_eq (hk 1 (local_rules v.toRows₂) (by simp)) (hk _ (local_rules (toR γ * v + realMatrix b).toRows₂) hd) ?_
  rw [Matrix.mul_assoc, ← action_mul_reindex_compat hτ.1 ((Matrix.one_mul _).trans (Matrix.mul_one _).symm), ← action_mul_reindex_compat hs.1 h1,
    ← Matrix.mul_assoc, show (jacobiBlockMatrix γ b c).map (Rat.cast : ℚ → ℂ) = _ from map_action_comm γ b c (Rat.castHom ℂ),
    (((auxInput8 g r).1 ℂ).2.2 _ h2 _ _).2.1, Matrix.mul_one, ← hLocalAct, ← hLocalMul, ← q b, ← q c]
  congr 2 <;> ext i j <;> simp [local_rules] <;> ring

theorem det_den_eq_restricted (auxInput8 : JacobiGroupLiftStatement) (γ : SubFamily (g + r)) (h : FixesLowVectors γ) (T : CoordinateFamily (g + r)) :
    (den γ.1 T).det = (den (castBlock γ.1) (tau2 T)).det := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (auxInput8 g r).2.2.1 γ h
  have k : ∀ x y, ((γ.1 (e3 g r x) (e3 g r y) : ℤ) : ℚ) = _ := fun x y => congrFun (congrFun e (e3 g r x)) (e3 g r y)
  have h1 : ∀ i j, γ.1 (.inr (Fin.castAdd r i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inl (.inr i)) (.inr (.inl j))).trans (by simp [jacobiBlockMatrix, matrixBlock]))
  have h2 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inl j))).trans (by simp [jacobiBlockMatrix, matrixBlock]))
  have h3 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inl j))).trans (by simp [jacobiBlockMatrix, matrixBlock]))
  have h4 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inr j))).trans (by simp [jacobiBlockMatrix, matrixBlock]))
  have h5 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.natAdd g j)) = if i = j then 1 else 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inr j))).trans (by simp [jacobiBlockMatrix, matrixBlock, one_apply]))
  have e1 : den γ.1 T = reindexSumFin (fromBlocks (den (castBlock γ.1) (tau2 T)) (traceOrthogonalCenter (den γ.1 T)) 0 1) := ext_finSumFinEquiv fun x y => by
    rw [blockReindex_apply]
    rcases x with i | i <;> rcases y with j | j
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h1, castBlock, tau2]
    · rfl
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h4]
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h5, one_apply]
  rw [e1, reindexSumFin, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem continuousOn_blocks : ContinuousOn lowerUnit (siegelBlockMatrices g r) ∧ ContinuousOn hSignSq (siegelBlockMatrices g r) := by
  have t : Continuous fun T : siegelBlockMatrices g r => tau2 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have z : Continuous fun T : siegelBlockMatrices g r => traceOrthogonalCenter T.1 := continuous_subtype_val.matrix_submatrix _ _
  have w : Continuous fun T : siegelBlockMatrices g r => lowerRightBlock2 T.1 := continuous_subtype_val.matrix_submatrix _ _
  have y := t.matrix_map continuous_im
  have y' : Continuous fun T : siegelBlockMatrices g r => ((tau2 T.1).map im)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (y.matrix_det.inv₀ fun T => T.2.2.2.det_pos.ne').smul y.matrix_adjugate
  have u := y'.matrix_mul (z.matrix_map continuous_im)
  have v : Continuous fun T : siegelBlockMatrices g r => lowerUnit T.1 := continuous_matrix fun i j => by
    rcases i with i | i
    · exact ((z.matrix_map continuous_re).matrix_elem i j).sub
        (((t.matrix_map continuous_re).matrix_mul u).matrix_elem i j)
    · exact (u.matrix_elem i j).neg
  have v2 : Continuous fun T : siegelBlockMatrices g r => local_rules (lowerUnit T.1).toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v.matrix_elem (.inr i) j)
  have s1 : Continuous fun T : siegelBlockMatrices g r => (local_rules (lowerUnit T.1).toRows₂)ᵀ * traceOrthogonalCenter T.1 + (traceOrthogonalCenter T.1)ᵀ * local_rules (lowerUnit T.1).toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  exact ⟨continuousOn_iff_continuous_restrict.2 v,
    continuousOn_iff_continuous_restrict.2 (w.add (s1.const_smul (2 : ℂ)⁻¹))⟩

theorem continuous_pointToModel2 : Continuous fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r => point2 p.1 p.2.1 p.2.2 := by
  have v0 : Continuous fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r => p.2.1 := continuous_snd.fst
  have v1 : Continuous fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r => (local_rules p.2.1).toRows₁ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inl i) j)
  have v2 : Continuous fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r => local_rules p.2.1.toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inr i) j)
  have z : Continuous fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r => periodGraphQuotient p.1 * local_rules p.2.1 := by
    simp only [periodQuotient_mul_eq]
    exact v1.sub (continuous_fst.matrix_mul v2)
  have s1 : Continuous fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r =>
      (local_rules p.2.1.toRows₂)ᵀ * (periodGraphQuotient p.1 * local_rules p.2.1) + (periodGraphQuotient p.1 * local_rules p.2.1)ᵀ * local_rules p.2.1.toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  have s2 : Continuous fun p : CoordinateFamily g × IsPowerProductForm g r ℝ × CoordinateFamily r => p.2.2 - (2 : ℂ)⁻¹ •
      ((local_rules p.2.1.toRows₂)ᵀ * (periodGraphQuotient p.1 * local_rules p.2.1) + (periodGraphQuotient p.1 * local_rules p.2.1)ᵀ * local_rules p.2.1.toRows₂) :=
    continuous_snd.snd.sub (s1.const_smul (2 : ℂ)⁻¹)
  exact (continuous_fst.matrix_fromBlocks z z.matrix_transpose s2).matrix_reindex _ _

theorem stabilizer_finiteness_of_inputs (gramBounds2 : GramDeterminantBounds) (m1 : LieBlockAlgebraStatement) (auxInput8 : JacobiGroupLiftStatement) : MixedCoordinateStatement := by
  intro g r
  have h0 : ∀ T ∈ siegelBlockMatrices g r, point2 (tau2 T) (lowerUnit T) (hSignSq T) = T := fun T hT => by
    have := add_corner_eq_pointToModel hT 0
    rw [add_zero, idempotent_combination_mul, fromBlocks_zero, reindex_apply, submatrix_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at this
    exact this.symm
  have h1 : ∀ T ∈ siegelBlockMatrices g r, (hSignSq T).IsSymm := fun T hT => (hT.1.submatrix _).add (symmetrized_product_isSymm _ _)
  refine ⟨fun T hT => ⟨h0 T hT, h1 T hT, mem_siegel_iff_posDef_im hT, add_corner_eq_pointToModel hT⟩, fun τ hτ v s hs => ?_, det_den_eq_restricted auxInput8, continuousOn_blocks.1, continuousOn_blocks.2,
    continuous_pointToModel2, fun c hc T hT => ?_⟩
  · obtain ⟨a1, a2, a3, hSpec60⟩ := pointToModel_mem_and_coords hτ v hs
    exact ⟨a1, a2, a3, hSpec60, fun γ hγ b c _ => action_pointToModel gramBounds2 auxInput8 hτ v s hγ b c⟩
  obtain ⟨γ₀, hr⟩ := hc (tau2 T) hT.2
  obtain ⟨b, hb⟩ : ∃ b : IsPowerProductForm g r ℤ, ∀ i j, |(toR (intToRat γ₀.1) * lowerUnit T + realMatrix (b.map Int.cast)) i j| ≤ 1 :=
    ⟨Matrix.of fun i j => -round ((toR (intToRat γ₀.1) * lowerUnit T) i j), fun i j => by
      simp only [realMatrix, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast, Int.cast_neg, Rat.cast_neg,
        ← sub_eq_add_neg]
      exact (abs_sub_round _).trans (by norm_num)⟩
  have hk : ((2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (b.map Int.cast)) (toR (intToRat γ₀.1) * lowerUnit T)).IsSymm :=
    ((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _
  obtain ⟨γ, h, s, e, hx⟩ := (auxInput8 g r).2.2.2 γ₀ b _ (((h1 T hT).map re).add hk)
  have hs : s.IsSymm := by
    obtain ⟨γ', -, b', s', hs', e'⟩ := (((auxInput8 g r).1 ℚ).1 _).1 ((auxInput8 g r).2.2.1 γ h).1
    have k := fun x y => congrFun (congrFun (e.symm.trans e') (e3 g r x)) (e3 g r y)
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => by
      simpa [jacobiBlockMatrix, matrixBlock] using k (.inl i) (.inr (.inr j))
    rwa [show s = s' from Matrix.ext fun i j => by simpa [jacobiBlockMatrix, matrixBlock] using k (.inr (.inl i)) (.inr (.inr j))]
  have hMain := action_pointToModel gramBounds2 auxInput8 (τ := tau2 T) hT.2 (lowerUnit T) (hSignSq T) ((gramBounds2 g).2.1 γ₀).1 (b.map Int.cast) s
  rw [h0 T hT, ← e, ← (gramBounds2 _).1, ← (gramBounds2 _).1] at hMain
  obtain ⟨a1, a2, a3, hSpec60⟩ := pointToModel_mem_and_coords hr.1 (toR (intToRat γ₀.1) * lowerUnit T + realMatrix (b.map Int.cast))
    (s := hSignSq T + local_rules (realMatrix s + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (b.map Int.cast)) (toR (intToRat γ₀.1) * lowerUnit T)))
    ((h1 T hT).add (IsSymm.map ((hs.map _).add hk) ofReal))
  refine ⟨γ, h, ?_⟩
  rw [hMain]
  refine ⟨a1, by rwa [a2], by rwa [a3], fun i j => ?_⟩
  rw [hSpec60]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((hx i j).trans (by norm_num))
  generalize (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix (b.map Int.cast)) (toR (intToRat γ₀.1) * lowerUnit T) = B
  simp only [local_rules, realMatrix, Matrix.add_apply, Matrix.map_apply, add_re, ofReal_re]
  ring

end MixedShimura2.SiegelCoordinateChart
