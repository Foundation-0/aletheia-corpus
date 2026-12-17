/- Reading edition
Studies rational matrices of bounded height, proves closure under sums and products with
polynomial growth, computes 2×2 block identities, and normalizes symplectic idempotents by
bounded conjugation.
-/

import P.MixedShimura.I.IndexInclusionMatricesAndEmbeddings
import P.MixedShimura.B.BoundedIntegralBasesAndEquations
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2
open MixedShimura2.MixedArithmeticBounds (rowSchedule Ext)
open MixedShimura2.ParabolicLieAlgebraBounds (HasBoundedIntEntries intMatrixCast2 matrixFlatten quadratic_schedule_bound intVecToComplex DefiningMatrices HasBoundedIntegerCoefficients)
variable {g r : ℕ}

section scaleChain
variable {k m n : Type} {X Y : ℕ} {α β : Matrix m n ℚ}
theorem bounded_matrix_iff_exists_denominator : Condition X α ↔ ∃ D : ℕ, 0 < D ∧ D ≤ X ∧ HasBoundedIntEntries X ((D : ℚ) • α) :=
  ⟨fun ⟨D, A, a, b, c, d⟩ => ⟨D, a, b, A, c, d⟩, fun ⟨D, a, b, A, c, d⟩ => ⟨D, A, a, b, c, d⟩⟩
theorem Condition.mono (h : Condition X α) (hX : X ≤ Y) : Condition Y α :=
  let ⟨D, a, b, c⟩ := bounded_matrix_iff_exists_denominator.1 h; bounded_matrix_iff_exists_denominator.2 ⟨D, a, b.trans hX, c.mono hX⟩
theorem Condition.scaled_adjoint_product_nonneg (h : Condition X α) : 0 < X := let ⟨_, a, b, _⟩ := bounded_matrix_iff_exists_denominator.1 h; a.trans_le b
theorem height_of_entry_bound (h : HasBoundedIntEntries X α) (hX : 0 < X) : Condition X α := bounded_matrix_iff_exists_denominator.2 ⟨1, one_pos, hX, by simpa using h⟩
def F (c X : ℕ) : ℕ := (c + 2) * (X * X)
theorem poly_growth_comp (c : ℕ) {f : ℕ → ℕ} (h : ParabolicLieAlgebraBounds.Poly f) : ParabolicLieAlgebraBounds.Poly fun N => F c (f N) := (ParabolicLieAlgebraBounds.Poly.const _).mul (h.mul h)
theorem le_bound_function (c X : ℕ) : X ≤ F c X := (Nat.le_mul_self X).trans (Nat.le_mul_of_pos_left _ (by omega))
theorem Condition.up (c : ℕ) (h : Condition X α) : Condition (F c X) α := h.mono (le_bound_function c X)
theorem Condition.mul [Fintype m] {c : ℕ} (hc : Fintype.card m ≤ c + 2) {α : Matrix k m ℚ} (h : Condition X α) (h' : Condition X β) :
    Condition (F c X) (α * β) := by
  obtain ⟨D, a, b, e⟩ := bounded_matrix_iff_exists_denominator.1 h
  obtain ⟨D', a', b', e'⟩ := bounded_matrix_iff_exists_denominator.1 h'
  refine bounded_matrix_iff_exists_denominator.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := (e.mul e').mono (Nat.mul_le_mul_right _ hc)
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul] at this
theorem Condition.neg2 (h : Condition X α) : Condition X (-α) := let ⟨D, a, b, c⟩ := bounded_matrix_iff_exists_denominator.1 h; bounded_matrix_iff_exists_denominator.2 ⟨D, a, b, smul_neg (D : ℚ) α ▸ c.neg2⟩
theorem Condition.translateWitt (h : Condition X α) : Condition X αᵀ := let ⟨D, a, b, c⟩ := bounded_matrix_iff_exists_denominator.1 h; bounded_matrix_iff_exists_denominator.2 ⟨D, a, b, c.translateWitt⟩
theorem Condition.add (c : ℕ) (h : Condition X α) (h' : Condition X β) : Condition (F c X) (α + β) := by
  obtain ⟨D, a, b, e⟩ := bounded_matrix_iff_exists_denominator.1 h
  obtain ⟨D', a', b', e'⟩ := bounded_matrix_iff_exists_denominator.1 h'
  refine bounded_matrix_iff_exists_denominator.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := ((e.smul D').add (e'.smul D)).mono (Y := F c X) ((Nat.add_le_add (Nat.mul_le_mul_right _ b')
    (Nat.mul_le_mul_right _ b)).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)))
  rwa [smul_smul, smul_smul, mul_comm (D' : ℚ), ← smul_add, ← Nat.cast_mul] at this
theorem Condition.sub2 (c : ℕ) (h : Condition X α) (h' : Condition X β) : Condition (F c X) (α - β) := sub_eq_add_neg α β ▸ h.add c h'.neg2
end scaleChain

theorem inclusionMatrix_entry_bound {g₀ : ℕ} (f : Fin g₀ → Fin g) : HasBoundedIntEntries 1 (coordinateInclusionMatrix ℚ f) := ParabolicLieAlgebraBounds.boundedInt_one.sub' _ _
def twoByTwoBlockMatrix (a b c d : ℚ) : MatrixFamily 1 ℚ := fromBlocks (of fun _ _ => a) (of fun _ _ => b) (of fun _ _ => c) (of fun _ _ => d)
theorem J_one_eq_block2 : J (Fin 1) ℚ = twoByTwoBlockMatrix 0 (-1) 1 0 := by ext (x | x) (y | y) <;> simp [twoByTwoBlockMatrix, J, Subsingleton.elim x y]
theorem one_eq_block2 : (1 : MatrixFamily 1 ℚ) = twoByTwoBlockMatrix 1 0 0 1 := by
  ext (x | x) (y | y) <;> obtain rfl := Subsingleton.elim x y <;> simp [twoByTwoBlockMatrix]
theorem block2_mul (a b c d a' b' c' d' : ℚ) : twoByTwoBlockMatrix a b c d * twoByTwoBlockMatrix a' b' c' d' =
    twoByTwoBlockMatrix (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext (x | x) (y | y) <;> simp [twoByTwoBlockMatrix, Matrix.mul_apply]
theorem block2_transpose (a b c d : ℚ) : (twoByTwoBlockMatrix a b c d)ᵀ = twoByTwoBlockMatrix a c b d := by ext (x | x) (y | y) <;> rfl
theorem block2_smul (t a b c d : ℚ) : t • twoByTwoBlockMatrix a b c d = twoByTwoBlockMatrix (t * a) (t * b) (t * c) (t * d) := by ext (x | x) (y | y) <;> rfl
theorem block2_sub (a b c d a' b' c' d' : ℚ) : twoByTwoBlockMatrix a b c d - twoByTwoBlockMatrix a' b' c' d' = twoByTwoBlockMatrix (a - a') (b - b') (c - c') (d - d') := by
  ext (x | x) (y | y) <;> rfl
theorem height_block2 {X D : ℕ} (h : 0 < D) (h' : D ≤ X) {a b c d : ℚ}
    (H : ∀ x ∈ [a, b, c, d], ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = D * x) : Condition X (twoByTwoBlockMatrix a b c d) :=
  bounded_matrix_iff_exists_denominator.2 ⟨D, h, h', ParabolicLieAlgebraBounds.boundedInt_iff_entries.2 (by rintro (i | i) (j | j) <;> exact H _ (by simp [twoByTwoBlockMatrix]))⟩

theorem exists_normalizing_symplectic_conj {η : MatrixFamily g ℚ} (h1 : η * η = η) (h2 : ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η) (i : Fin g)
    (ha : η (.inl i) (.inl i) ≠ 0) {X : ℕ} (hX : Condition X η) : ∃ β β' : MatrixFamily g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
      β' * β = 1 ∧ Condition ((F (g + g))^[6] X) β ∧ Condition ((F (g + g))^[6] X) β' ∧
      β * η * β' * coordinateInclusionMatrix ℚ (fun _ : Fin 1 => i) = coordinateInclusionMatrix ℚ (fun _ : Fin 1 => i) ∧
      ∀ (j : Fin g) (t : ℚ), j ≠ i → η * coordinateInclusionMatrix ℚ (fun _ : Fin 1 => j) = t • coordinateInclusionMatrix ℚ (fun _ : Fin 1 => j) →
        β' * coordinateInclusionMatrix ℚ (fun _ : Fin 1 => j) = coordinateInclusionMatrix ℚ fun _ : Fin 1 => j := by
  have hInjective := inclT_mul_incl (R := ℚ) (f := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  have hBasisFact := J_mul_incl (R := ℚ) (fun _ : Fin 1 => i)
  have hDiagFact := inclT_mul_J (R := ℚ) (fun _ : Fin 1 => i)
  have hOffDiag := fun (j : Fin g) (h : j ≠ i) => inclT_mul_incl_disjoint (R := ℚ) (f := fun _ : Fin 1 => i) (h := fun _ : Fin 1 => j)
    fun _ _ => h.symm
  have hConjDiag : (coordinateInclusionMatrix ℚ fun _ : Fin 1 => i)ᵀ * (η * coordinateInclusionMatrix ℚ fun _ : Fin 1 => i) = η (.inl i) (.inl i) • 1 := by
    rw [mul_incl_eq_submatrix, inclT_mul_eq_submatrix]
    have a1 := congrFun₂ h2 (.inl i) (.inl i)
    have a2 := congrFun₂ h2 (.inr i) (.inr i)
    have a3 := congrFun₂ h2 (.inl i) (.inr i)
    simp [Matrix.mul_apply, J, Matrix.one_apply] at a1 a2 a3
    ext (x | x) (y | y) <;> simp [Subsingleton.elim x y] <;> linarith
  have s0 := height_of_entry_bound ((inclusionMatrix_entry_bound fun _ : Fin 1 => i).mono hX.scaled_adjoint_product_nonneg) hX.scaled_adjoint_product_nonneg
  have s1 := height_of_entry_bound ((ParabolicLieAlgebraBounds.boundedInt_one (n := SymplecticIndex g)).mono hX.scaled_adjoint_product_nonneg) hX.scaled_adjoint_product_nonneg
  obtain ⟨D, d1, d2, d3⟩ := bounded_matrix_iff_exists_denominator.1 hX
  obtain ⟨z, hzAbsLe, hzEq⟩ := ParabolicLieAlgebraBounds.boundedInt_iff_entries.1 d3 (.inl i) (.inl i)
  rw [Matrix.smul_apply, smul_eq_mul] at hzEq
  generalize η (.inl i) (.inl i) = a at ha hConjDiag hzEq
  generalize (coordinateInclusionMatrix ℚ fun _ : Fin 1 => i) = ι at *
  have z0 : z ≠ 0 := fun e => mul_ne_zero (Nat.cast_ne_zero.2 d1.ne') ha (by rw [← hzEq, e, Int.cast_zero])
  have hCastEq : ((z.sign * D : ℤ) : ℚ) = z.natAbs * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ ha, Int.cast_mul, Int.cast_natCast, mul_assoc, ← hzEq, Nat.cast_natAbs]
    exact_mod_cast Int.sign_mul_self_eq_abs z
  have hAbsLe : |z.sign * D| ≤ X := by rw [abs_mul, Int.abs_sign_of_ne_zero z0]; simpa using d2
  have hm : ∀ x ∈ [0, 1, -1, a⁻¹, -a⁻¹], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = z.natAbs * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨|z|, by simpa using hzAbsLe, by simp⟩, ⟨-|z|, by simpa using hzAbsLe, by simp⟩, ⟨_, hAbsLe, hCastEq⟩,
      ⟨-_, (abs_neg _).trans_le hAbsLe, by rw [Int.cast_neg, hCastEq, mul_neg]⟩, by simp⟩
  have hn : ∀ x ∈ [0, 1, -1, a, -a], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = D * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨D, by simpa using d2, by simp⟩, ⟨-D, by simpa using d2, by simp⟩, ⟨_, hzAbsLe, hzEq⟩,
      ⟨-_, (abs_neg _).trans_le hzAbsLe, by rw [Int.cast_neg, hzEq, mul_neg]⟩, by simp⟩
  have hNatAbsLe : z.natAbs ≤ X := by rw [Int.abs_eq_natAbs] at hzAbsLe; exact_mod_cast hzAbsLe
  obtain ⟨m, m', n, n', scaleChain, hBlockMPrime, hCount, hBlockN, e1, e2, hDualPairing, hAlgProjection, hCentralizer, hSix⟩ : ∃ m m' n n' : MatrixFamily 1 ℚ, Condition X m ∧ Condition X m' ∧ Condition X n ∧ Condition X n' ∧
      mᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m' ∧ m'ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m ∧ a • m = n ∧ a • m' = n' ∧ m' * n = 1 ∧
      (1 - n') * (1 - n) = 1 := by
    refine ⟨twoByTwoBlockMatrix 0 (-a⁻¹) 1 1, twoByTwoBlockMatrix 1 a⁻¹ (-1) 0, twoByTwoBlockMatrix 0 (-1) a a, twoByTwoBlockMatrix a 1 (-a) 0,
      height_block2 (Int.natAbs_pos.2 z0) hNatAbsLe fun x hx => hm x (by grind), height_block2 (Int.natAbs_pos.2 z0) hNatAbsLe fun x hx => hm x (by grind),
      height_block2 d1 d2 fun x hx => hn x (by grind), height_block2 d1 d2 fun x hx => hn x (by grind), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [J_one_eq_block2, one_eq_block2, block2_mul, block2_transpose, block2_smul, block2_sub] <;> congr 1 <;> simp [ha]
  have s2 := height_of_entry_bound ((ParabolicLieAlgebraBounds.boundedInt_one (n := SymplecticIndex 1)).mono hX.scaled_adjoint_product_nonneg) hX.scaled_adjoint_product_nonneg
  have c1 : Fintype.card (SymplecticIndex g) ≤ g + g + 2 := by simp
  have c2 : Fintype.card (SymplecticIndex 1) ≤ g + g + 2 := by simp
  have h3 : ∀ M : Matrix (SymplecticIndex g) (SymplecticIndex 1) ℚ, η * (η * M) = η * M := fun M => by rw [← Matrix.mul_assoc, h1]
  obtain ⟨w, hw⟩ : ∃ w, w = η * ι * m - ι := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = m' * (ιᵀ * η) - ιᵀ := ⟨_, rfl⟩
  have hBlockW : Condition _ w := hw ▸ ((hX.mul c1 s0).mul c2 (scaleChain.up _)).sub2 (g + g) ((s0.up _).up _)
  have hBlockWPrime : Condition _ w' := hw' ▸ ((hBlockMPrime.up _).mul c2 (s0.translateWitt.mul c1 hX)).sub2 (g + g) ((s0.translateWitt.up _).up _)
  have hBlockIter : ∀ n : MatrixFamily 1 ℚ, Condition X n → Condition ((F (g + g))^[6] X) (1 - w * ((1 - n) * w')) := fun n h =>
    (((((s1.up _).up _).up _).up _).up _).sub2 _ ((hBlockW.up _).mul c2 ((((s2.sub2 _ h).up _).up _).mul c2 hBlockWPrime))
  have a1 : wᵀ * J (Fin g) ℚ = J (Fin 1) ℚ * w' := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h2,
      ← Matrix.mul_assoc ιᵀ, hDiagFact, Matrix.mul_assoc, ← Matrix.mul_assoc mᵀ, e1, Matrix.mul_sub, Matrix.mul_assoc]
  have a2 : w'ᵀ * J (Fin 1) ℚ = J (Fin g) ℚ * w := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc, e2,
      Matrix.mul_assoc, ← Matrix.mul_assoc ι, ← hBasisFact, Matrix.mul_assoc, ← Matrix.mul_assoc ηᵀ, h2, Matrix.mul_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have a3 : (1 - n')ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * (1 - n) := by
    rw [← hDualPairing, ← hAlgProjection, transpose_sub, transpose_smul, sub_mul, smul_mul_assoc, e2, mul_sub, mul_smul_comm]; simp
  have hWPrimeMul : w' * (η * ι * m) = 1 - n := by
    rw [hw', ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc m', Matrix.mul_assoc ιᵀ, h3, hConjDiag, sub_mul, mul_assoc,
      smul_one_mul, hDualPairing, hCentralizer]
  have hWPrimeIota : w' * ι = n' - 1 := by
    rw [hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hConjDiag, hInjective, mul_smul_comm, mul_one, hAlgProjection]
  have hWPrimeW : w' * w = (1 - n) + (1 - n') := by rw [hw, Matrix.mul_sub, hWPrimeMul, hWPrimeIota]; abel
  have hMulComm := mul_eq_one_comm.1 hSix
  have hSympN := hBlockIter _ hBlockN
  have hSympCount := hBlockIter _ hCount
  generalize 1 - n = c' at *
  generalize 1 - n' = c at *
  have hInvProd : (1 - w * (c' * w')) * (1 - w * (c * w')) = 1 := by
    have : w * (c' * w') * (w * (c * w')) = w * ((c' * ((w' * w) * c)) * w') := by simp only [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, this, hWPrimeW, add_mul, hMulComm, mul_add, ← mul_assoc, hMulComm, Matrix.add_mul, Matrix.mul_add]
    simp
  have hIotaFix : (1 - w * (c * w')) * (η * ι * m) = ι := by
    rw [Matrix.sub_mul, Matrix.mul_assoc w, Matrix.mul_assoc c, hWPrimeMul, hSix, hw]; simp
  refine ⟨1 - w * (c * w'), 1 - w * (c' * w'), ?_, hInvProd, ?_, ?_, ?_, fun j t hj h => ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, a1, Matrix.mul_assoc, ← Matrix.mul_assoc cᵀ, a3,
      Matrix.mul_assoc, ← Matrix.mul_assoc w'ᵀ, a2, mul_sub, Matrix.mul_assoc]
    simp
  · exact hSympN
  · exact hSympCount
  · have : (1 - w * (c' * w')) * ι = η * ι * m := by
      conv_lhs => rw [← hIotaFix, ← Matrix.mul_assoc, hInvProd, Matrix.one_mul]
    rw [Matrix.mul_assoc, this, Matrix.mul_assoc, Matrix.mul_assoc η ι, h3, ← Matrix.mul_assoc η ι, hIotaFix]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h,
      Matrix.mul_smul, hOffDiag j hj]
    simp

theorem diagonalize_symplectic_idempotent : BoundedSymplecticDiagonalization := fun g => by
  have c1 : Fintype.card (SymplecticIndex g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, ParabolicLieAlgebraBounds.Poly f ∧ ∀ (X : ℕ) (ε : MatrixFamily g ℚ), Condition X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, Condition (f X) α ∧ Condition (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * coordinateInclusionMatrix ℚ (fun _ : Fin 1 => j) = t • coordinateInclusionMatrix ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, ParabolicLieAlgebraBounds.Poly.id2, fun X ε a b c => ⟨1, one_mem _, ε, height_of_entry_bound (ParabolicLieAlgebraBounds.boundedInt_one.mono a.scaled_adjoint_product_nonneg) a.scaled_adjoint_product_nonneg, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by iterate 9 refine poly_growth_comp _ ?_
                                                 exact hf, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, h6, h7⟩ := ih X ε a b c
      obtain ⟨β, β', k1_2, k2, hLower8, hPowEq19, ⟨t, hTSpec, hMulLe18⟩, hFlip⟩ : ∃ β β' : MatrixFamily g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ Condition ((F (g + g))^[7] (f X)) β ∧ Condition ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * coordinateInclusionMatrix ℚ (fun _ : Fin 1 => i) = t • coordinateInclusionMatrix ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * coordinateInclusionMatrix ℚ (fun _ : Fin 1 => j) = coordinateInclusionMatrix ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', k1_2, k2, hLower8, hPowEq19, hMulLe18, hFlip⟩ := exists_normalizing_symplectic_conj (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((height_of_entry_bound (ParabolicLieAlgebraBounds.boundedInt_one.mono h3.scaled_adjoint_product_nonneg) h3.scaled_adjoint_product_nonneg).sub2 (g + g) h3)
          refine ⟨β, β', k1_2, k2, hLower8, hPowEq19, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 k2, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at hMulLe18
            rw [hMulLe18, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact hFlip j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', k1_2, k2, hLower8, hPowEq19, hMulLe18, hFlip⟩ := exists_normalizing_symplectic_conj h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', k1_2, k2, hLower8, hPowEq19, ⟨1, .inr rfl, by rw [hMulLe18, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; hFlip j t (fun e => hi (e ▸ hj)) ht⟩
      have hIterBlock : ∀ A : MatrixFamily g ℚ, Condition (f X) A → Condition ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have hBetaPrimeJ : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose k1_2
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have hBetaInv : ∀ M : MatrixFamily g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, k2, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [k1_2, mul_assoc, k2, mul_one])) h1, β * η * β',
        (hLower8.mul c1 (hIterBlock _ h2)).up _, (hLower8.mul c1 (hIterBlock _ h3)).mul c1 (hPowEq19.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, hBetaInv]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, k1_2, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, hBetaPrimeJ]
        simp only [mul_assoc]
      · simp only [mul_assoc, hBetaInv, h6]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, hTSpec, hMulLe18⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, hFlip j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← hFlip j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 k2, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  obtain ⟨c, hc⟩ := poly_growth_comp (g + g) hf
  refine ⟨c, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, h6, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((mul_incl_eq_submatrix _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [coordinateInclusionMatrix, Matrix.one_apply, h] using this
    · have := congrFun₂ ((mul_incl_eq_submatrix _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [coordinateInclusionMatrix, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (coordinateInclusionMatrix ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((height_of_entry_bound ((inclusionMatrix_entry_bound _).mono h2.scaled_adjoint_product_nonneg) h2.scaled_adjoint_product_nonneg).translateWitt.mul c1 h2).mono (hc X), ?_⟩
  · rw [inclT_mul_J, transpose_transpose, mul_assoc, inclT_mul_incl (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (diagonal_mul_incl (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, h6, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x

end MixedShimura2.PointedDifferentialAlgebra
