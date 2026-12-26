/- Reading edition
Develops block diagonal matrices indexed by concatenated finite types, proving
compatibility with sums, products, transposes, inverses and maps, and relating them to
embedded symplectic forms, period matrices and bounded denominators.
-/

import P.MixedShimura.I.IndexInclusionMatricesAndEmbeddings
import P.MixedShimura.B.BlockParabolicLieAlgebra
import P.MixedShimura.S.ShiftedThetaSeriesAndStripParameter
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2
open MixedShimura2.MixedArithmeticBounds (rowSchedule Ext)
open MixedShimura2.ParabolicLieAlgebraBounds (HasBoundedIntEntries intMatrixCast2 matrixFlatten quadratic_schedule_bound intVecToComplex DefiningMatrices HasBoundedIntegerCoefficients)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem block_diagonal_factorization_proof : BlockDiagonalFactorization := fun g₀ g₁ τ₀ h₀ τ₁ h₁ y => by
  rw [B.theta_eq_classicalTheta, B.theta_eq_classicalTheta, B.theta_eq_classicalTheta, GaloisActionOnDomainPoints.complexEquality, GaloisActionOnDomainPoints.complexEquality, GaloisActionOnDomainPoints.complexEquality,
    tsum_mul_tsum_of_summable_norm (GaloisActionOnDomainPoints.summable_norm_term2 h₀ _) (GaloisActionOnDomainPoints.summable_norm_term2 h₁ _), ← (Fin.appendEquiv g₀ g₁).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [GaloisActionOnDomainPoints.term, GaloisActionOnDomainPoints.term, GaloisActionOnDomainPoints.term, ← B.ex_add]
  congr 1
  simp [dotProduct, mulVec, Fin.sum_univ_add, GaloisActionOnDomainPoints.intVecToComplex_apply]
  ring

section blockDiagonal2
variable {R : Type} [CommRing R] {a b c d e f : ℕ}
def blockDiagonal2 (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) : Matrix (Fin (a + b)) (Fin (c + d)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
variable (A A' : Matrix (Fin a) (Fin c) R) (B B' : Matrix (Fin b) (Fin d) R)
theorem ext_finSum {X Y : Matrix (Fin (a + b)) (Fin (c + d)) R}
    (h : ∀ x y, X (finSumFinEquiv x) (finSumFinEquiv y) = Y (finSumFinEquiv x) (finSumFinEquiv y)) : X = Y :=
  Matrix.ext (finSumFinEquiv.surjective.forall.2 fun x => finSumFinEquiv.surjective.forall.2 (h x))
theorem blockDiag_mul3 (C : Matrix (Fin c) (Fin e) R) (D : Matrix (Fin d) (Fin f) R) : blockDiagonal2 A B * blockDiagonal2 C D = blockDiagonal2 (A * C) (B * D) := by
  simp [blockDiagonal2, fromBlocks_multiply]
theorem blockDiag_add2 : blockDiagonal2 A B + blockDiagonal2 A' B' = blockDiagonal2 (A + A') (B + B') := ext_finSum (by rintro (x | x) (y | y) <;> simp [blockDiagonal2])
theorem blockDiag_sub : blockDiagonal2 A B - blockDiagonal2 A' B' = blockDiagonal2 (A - A') (B - B') := ext_finSum (by rintro (x | x) (y | y) <;> simp [blockDiagonal2])
theorem blockDiag_neg : -blockDiagonal2 A B = blockDiagonal2 (-A) (-B) := ext_finSum (by rintro (x | x) (y | y) <;> simp [blockDiagonal2])
theorem blockDiag_smul2 (t : R) : t • blockDiagonal2 A B = blockDiagonal2 (t • A) (t • B) := ext_finSum (by rintro (x | x) (y | y) <;> simp [blockDiagonal2])
theorem blockDiag_transpose4 : (blockDiagonal2 A B)ᵀ = blockDiagonal2 Aᵀ Bᵀ := ext_finSum (by rintro (x | x) (y | y) <;> simp [blockDiagonal2])
theorem blockDiag_map3 {S : Type} [CommRing S] {φ : R → S} (h : φ 0 = 0) : (blockDiagonal2 A B).map φ = blockDiagonal2 (A.map φ) (B.map φ) :=
  ext_finSum (by rintro (x | x) (y | y) <;> simp [blockDiagonal2, h])
theorem blockDiag_inv {A : Matrix (Fin a) (Fin a) R} {B : Matrix (Fin b) (Fin b) R} (h : IsUnit A.det) (h' : IsUnit B.det) :
    (blockDiagonal2 A B)⁻¹ = blockDiagonal2 A⁻¹ B⁻¹ := inv_eq_right_inv (by rw [blockDiag_mul3, mul_nonsing_inv _ h, mul_nonsing_inv _ h']; simp [blockDiagonal2])
theorem fromBlocks_blockDiag_eq_up_add (A₁ A₂ A₃ A₄ : Matrix (Fin a) (Fin a) R) (B₁ B₂ B₃ B₄ : Matrix (Fin b) (Fin b) R) :
    fromBlocks (blockDiagonal2 A₁ B₁) (blockDiagonal2 A₂ B₂) (blockDiagonal2 A₃ B₃) (blockDiagonal2 A₄ B₄) =
      up (Fin.castAdd b) (fromBlocks A₁ A₂ A₃ A₄) + up (Fin.natAdd a) (fromBlocks B₁ B₂ B₃ B₄) := by
  refine Eq.trans ?_ (reindex_fromBlocks_eq_up_add finSumFinEquiv _ _)
  ext (i | i) (j | j) <;> induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [blockDiagonal2]
theorem split {n : Type} (X : Matrix (SymplecticIndex (a + b)) n R) : X = coordinateInclusionMatrix R (Fin.castAdd b : Fin a → _) * ((coordinateInclusionMatrix R (Fin.castAdd b : Fin a → _))ᵀ * X) +
    coordinateInclusionMatrix R (Fin.natAdd a : Fin b → _) * ((coordinateInclusionMatrix R (Fin.natAdd a : Fin b → _))ᵀ * X) := by
  conv_lhs => rw [← Matrix.one_mul X, ← up_castAdd_add_up_natAdd a b]
  simp only [up, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
theorem mul_fold_apply {m : Type} (X : Matrix m (Fin (r + r)) R) (x j) :
    (X * (degree4 r).map (Int.cast : ℤ → R) : Matrix m (Fin r) R) x j = X x (Fin.castAdd r j) + X x (Fin.natAdd r j) := by
  simp [degree4, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, -Fin.natAdd_eq_addNat]
theorem cast_add_ne_nat_add2 (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := fun e => by
  have := congrArg Fin.val e; have := x.2; simp at *; omega
theorem inclT_mul_embed_sum {n : Type} (X : Matrix (SymplecticIndex a) n R) (Y : Matrix (SymplecticIndex b) n R) :
    (coordinateInclusionMatrix R (Fin.castAdd b : Fin a → _))ᵀ * (coordinateInclusionMatrix R (Fin.castAdd b : Fin a → _) * X + coordinateInclusionMatrix R (Fin.natAdd a : Fin b → _) * Y) = X ∧
      (coordinateInclusionMatrix R (Fin.natAdd a : Fin b → _))ᵀ * (coordinateInclusionMatrix R (Fin.castAdd b : Fin a → _) * X + coordinateInclusionMatrix R (Fin.natAdd a : Fin b → _) * Y) = Y := by
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, inclT_mul_incl (Fin.castAdd_injective a b), inclT_mul_incl (Fin.natAdd_injective b a),
    inclT_mul_incl_disjoint cast_add_ne_nat_add2, inclT_mul_incl_disjoint fun x y => (cast_add_ne_nat_add2 y x).symm]
  simp
theorem up_add_mul_embed_sum {n : Type} (C : MatrixFamily a R) (D : MatrixFamily b R) (X : Matrix (SymplecticIndex a) n R) (Y : Matrix (SymplecticIndex b) n R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (coordinateInclusionMatrix R (Fin.castAdd b : Fin a → _) * X + coordinateInclusionMatrix R (Fin.natAdd a : Fin b → _) * Y) =
      coordinateInclusionMatrix R (Fin.castAdd b : Fin a → _) * (C * X) + coordinateInclusionMatrix R (Fin.natAdd a : Fin b → _) * (D * Y) := by
  rw [Matrix.add_mul, up, up, Matrix.mul_assoc, Matrix.mul_assoc _ _ (_ + _), (inclT_mul_embed_sum X Y).1, (inclT_mul_embed_sum X Y).2, Matrix.mul_assoc,
    Matrix.mul_assoc]
theorem symplectic_form_embed_sum {m n : Type} (X' : Matrix (SymplecticIndex a) m R) (Y' : Matrix (SymplecticIndex b) m R) (X : Matrix (SymplecticIndex a) n R) (Y : Matrix (SymplecticIndex b) n R) :
    (coordinateInclusionMatrix R (Fin.castAdd b : Fin a → _) * X' + coordinateInclusionMatrix R (Fin.natAdd a : Fin b → _) * Y')ᵀ * J (Fin (a + b)) R *
      (coordinateInclusionMatrix R (Fin.castAdd b : Fin a → _) * X + coordinateInclusionMatrix R (Fin.natAdd a : Fin b → _) * Y) =
      X'ᵀ * J (Fin a) R * X + Y'ᵀ * J (Fin b) R * Y := by
  rw [transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc, inclT_mul_J, Matrix.mul_assoc, inclT_mul_J,
    Matrix.add_mul]
  simp only [Matrix.mul_assoc, (inclT_mul_embed_sum X Y).1, (inclT_mul_embed_sum X Y).2]
def extendByIdentity2 (a : ℕ) (C : MatrixFamily b R) : MatrixFamily (a + b) R := up (Fin.castAdd b) 1 + up (Fin.natAdd a) C
theorem up_add_mul_up_add (C C' : MatrixFamily a R) (D D' : MatrixFamily b R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (up (Fin.castAdd b) C' + up (Fin.natAdd a) D') =
      up (Fin.castAdd b) (C * C') + up (Fin.natAdd a) (D * D') := by
  simp only [mul_add, add_mul, up_mul_up2 (Fin.castAdd_injective a b), up_mul_up2 (Fin.natAdd_injective b a), up_mul_up_disjoint cast_add_ne_nat_add2,
    up_mul_up_disjoint fun x y => (cast_add_ne_nat_add2 y x).symm, add_zero, zero_add]
theorem padIdentity_mem_symplectic {C : MatrixFamily b R} (h : C ∈ symplecticGroup (Fin b) R) : extendByIdentity2 a C ∈ symplecticGroup (Fin (a + b)) R := by
  have hJSplit : J (Fin (a + b)) R = up (Fin.castAdd b) (J _ R) + up (Fin.natAdd a) (J _ R) := by
    rw [← mul_one (J (Fin (a + b)) R), ← up_castAdd_add_up_natAdd a b, mul_add, mul_up_of_intertwines (J_mul_incl _), mul_up_of_intertwines (J_mul_incl _), mul_one, mul_one]
  rw [SymplecticGroup.mem_iff, hJSplit, extendByIdentity2, transpose_add, transpose_up, transpose_up, up_add_mul_up_add, up_add_mul_up_add, SymplecticGroup.mem_iff.1 h]
  simp
end blockDiagonal2

theorem pairing_direct_sum {R : Type} [Field R] (p q : MixedShimura2.IsPowerProductForm g₀ r R) (p' q' : MixedShimura2.IsPowerProductForm g₁ r R) :
    scaledBoxBudget (coordinateInclusionMatrix R (Fin.castAdd g₁ : Fin g₀ → _) * p + coordinateInclusionMatrix R (Fin.natAdd g₀ : Fin g₁ → _) * p') (coordinateInclusionMatrix R (Fin.castAdd g₁ : Fin g₀ → _) * q + coordinateInclusionMatrix R (Fin.natAdd g₀ : Fin g₁ → _) * q') =
      scaledBoxBudget p q + scaledBoxBudget p' q' := by unfold scaledBoxBudget; rw [symplectic_form_embed_sum, symplectic_form_embed_sum]; abel
theorem periodMap_blockDiag {τ₀ : CoordinateFamily g₀} {τ₁ : CoordinateFamily g₁} (h₀ : τ₀ ∈ siegelProof g₀) (h₁ : τ₁ ∈ siegelProof g₁) :
    hcLe2 (blockDiagonal2 τ₀ τ₁) = up (Fin.castAdd g₁) (hcLe2 τ₀) + up (Fin.natAdd g₀) (hcLe2 τ₁) := by
  simp only [hcLe2, blockDiag_map3 _ _ zero_re, blockDiag_map3 _ _ zero_im, blockDiag_inv h₀.2.det_pos.ne'.isUnit h₁.2.det_pos.ne'.isUnit, blockDiag_mul3,
    blockDiag_add2, blockDiag_neg, fromBlocks_blockDiag_eq_up_add]
theorem tau_product (T₀ : CoordinateFamily (g₀ + r)) (T₁ : CoordinateFamily (g₁ + r)) : tau2 (reindexedBlockDiagonal T₀ T₁) = blockDiagonal2 (tau2 T₀) (tau2 T₁) :=
  ext_finSum (by rintro (x | x) (y | y) <;> simp [blockDiagonal2, tau2, reindexedBlockDiagonal, blockIndexEquiv])
theorem combined_eq_pointToModel_blockDiag {T₀ : CoordinateFamily (g₀ + r)} {T₁ : CoordinateFamily (g₁ + r)} (h₀ : T₀ ∈ siegelBlockMatrices g₀ r) (h₁ : T₁ ∈ siegelBlockMatrices g₁ r) : diagonalPullProduct T₀ T₁ =
    point2 (blockDiagonal2 (tau2 T₀) (tau2 T₁)) (coordinateInclusionMatrix ℝ (Fin.castAdd g₁ : Fin g₀ → _) * lowerUnit T₀ + coordinateInclusionMatrix ℝ (Fin.natAdd g₀ : Fin g₁ → _) * lowerUnit T₁) (hSignSq T₀ + hSignSq T₁) := by
  have e2 : traceOrthogonalCenter (reindexedBlockDiagonal T₀ T₁) = blockDiagonal2 (traceOrthogonalCenter T₀) (traceOrthogonalCenter T₁) := ext_finSum (by rintro (x | x) (y | y) <;> simp [blockDiagonal2, traceOrthogonalCenter, reindexedBlockDiagonal, blockIndexEquiv, -Fin.natAdd_eq_addNat])
  have e3 : (reindexedBlockDiagonal T₀ T₁).submatrix (Fin.natAdd _) (Fin.natAdd _) = blockDiagonal2 (T₀.submatrix (Fin.natAdd _) (Fin.natAdd _))
      (T₁.submatrix (Fin.natAdd _) (Fin.natAdd _)) := ext_finSum (by rintro (x | x) (y | y) <;> simp [blockDiagonal2, reindexedBlockDiagonal, blockIndexEquiv, -Fin.natAdd_eq_addNat])
  have u₀ : IsUnit ((tau2 T₀).map im).det := h₀.2.2.det_pos.ne'.isUnit
  have u₁ : IsUnit ((tau2 T₁).map im).det := h₁.2.2.det_pos.ne'.isUnit
  have hLowerUnitConcat : lowerUnit (reindexedBlockDiagonal T₀ T₁) = fromRows (blockDiagonal2 (lowerUnit T₀).toRows₁ (lowerUnit T₁).toRows₁) (blockDiagonal2 (lowerUnit T₀).toRows₂ (lowerUnit T₁).toRows₂) := by
    simp only [lowerUnit, tau_product, e2, blockDiag_map3 _ _ zero_re, blockDiag_map3 _ _ zero_im, blockDiag_inv u₀ u₁, blockDiag_mul3, blockDiag_sub, blockDiag_neg,
      toRows₁_fromRows, toRows₂_fromRows]
  have hSubspaceConcat : hSignSq (reindexedBlockDiagonal T₀ T₁) = blockDiagonal2 (hSignSq T₀) (hSignSq T₁) := by
    simp only [hSignSq, e2, e3, hLowerUnitConcat, toRows₂_fromRows, local_rules, blockDiag_map3 _ _ ofReal_zero, blockDiag_transpose4, blockDiag_mul3, blockDiag_add2, blockDiag_smul2]
  rw [diagonalPullProduct, pull, tau_product, hLowerUnitConcat, hSubspaceConcat, show local_rules (realMatrix ((degree4 r).map Int.cast)) = (degree4 r).map Int.cast by ext; simp [local_rules, realMatrix],
    show realMatrix ((degree4 r).map Int.cast) = (degree4 r).map Int.cast by ext; simp [realMatrix]]
  congr 1
  · refine (split _).trans ?_
    rw [inclT_mul_eq_submatrix, inclT_mul_eq_submatrix]
    congr 2 <;> ext (x | x) j <;> simp [mul_fold_apply, blockDiagonal2, -Fin.natAdd_eq_addNat]
  · ext i j
    rw [← transpose_transpose (blockDiagonal2 _ _), ← transpose_mul, mul_fold_apply, transpose_apply, transpose_apply, mul_fold_apply, mul_fold_apply]
    simp [blockDiagonal2, -Fin.natAdd_eq_addNat]

theorem denominator_iff_bounded_entries {m n : Type} [Fintype m] [Fintype n] {D : ℕ} {α : Matrix m n ℚ} :
    Lower2 D α ↔ 0 < D ∧ ∃ X, D ≤ X ∧ HasBoundedIntEntries X ((D : ℚ) • α) :=
  and_congr_right fun _ => ⟨fun ⟨A, h⟩ => ⟨D + Finset.univ.sup fun p : m × n => (A p.1 p.2).natAbs, Nat.le_add_right _ _, A,
    fun i j => by
      have : (A i j).natAbs ≤ _ := Finset.le_sup (f := fun p : m × n => (A p.1 p.2).natAbs) (Finset.mem_univ (i, j))
      rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans (Nat.le_add_left _ _), h⟩, fun ⟨_, _, A, _, h⟩ => ⟨A, h⟩⟩
theorem boundedEntries_matrixBlock_iff {D X : ℕ} (h : D ≤ X) {a : MatrixFamily g ℚ} {v : MixedShimura2.IsPowerProductForm g r ℚ} {v' : Matrix (Fin r) (SymplecticIndex g) ℚ} {S : ReducedFourVertexData r ℚ} :
    HasBoundedIntEntries X ((D : ℚ) • matrixBlock a v v' S 1 1) ↔
      HasBoundedIntEntries X ((D : ℚ) • a) ∧ HasBoundedIntEntries X ((D : ℚ) • v) ∧ HasBoundedIntEntries X ((D : ℚ) • v') ∧ HasBoundedIntEntries X ((D : ℚ) • S) := by
  have h1 := ParabolicLieAlgebraBounds.boundedInt_iff_entries.1 (((ParabolicLieAlgebraBounds.boundedInt_one (n := Fin r)).smul D).mono ((mul_one D).trans_le h))
  simp only [ParabolicLieAlgebraBounds.boundedInt_iff_entries, (e3 g r).surjective.forall, Matrix.smul_apply, ParabolicLieAlgebraBounds.blocks_reindex_apply] at h1 ⊢
  refine ⟨fun H => ⟨fun i j => H (.inl i) (.inl j), fun i j => H (.inl i) (.inr (.inr j)),
    fun i j => H (.inr (.inl i)) (.inl j), fun i j => H (.inr (.inl i)) (.inr (.inr j))⟩, fun ⟨a1, a2, a3, hBlockLast⟩ => ?_⟩
  have z : ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = (D : ℚ) • (0 : ℚ) := ⟨0, by simp, by simp⟩
  rintro (i | i | i) (j | j | j)
  exacts [a1 i j, z, a2 i j, a3 i j, h1 i j, hBlockLast i j, z, z, h1 i j]

end MixedShimura2.PointedDifferentialAlgebra
