/- Reading edition
Relates entry bounds of rational matrices and their scaled integer forms, proves
polynomial reduction bounds for symplectic matrices, and shows block sums of low fixing
matrices remain low fixing.
-/

import P.MixedShimura.B.BlockDiagonalSymplecticEmbeddings
import P.MixedShimura.H.HeightBoundedRationalSymplecticMatrices
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2
open MixedShimura2.MixedArithmeticBounds (rowSchedule Ext)
open MixedShimura2.ParabolicLieAlgebraBounds (HasBoundedIntEntries intMatrixCast2 matrixFlatten quadratic_schedule_bound intVecToComplex DefiningMatrices HasBoundedIntegerCoefficients)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem intToRat_J : intToRat (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [intToRat, J, Matrix.one_apply]
theorem J_has_bounded_int_entries : HasBoundedIntEntries 1 (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp, intToRat_J⟩
theorem rat_matrix_mul (A B : MatrixFamily g ℤ) : intToRat (A * B) = intToRat A * intToRat B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem symplectic_inv_eq_neg_J_mul_transpose_mul_J {A : MatrixFamily g ℚ} (h : A ∈ symplecticGroup (Fin g) ℚ) : A⁻¹ = -(J (Fin g) ℚ * Aᵀ * J (Fin g) ℚ) := by
  rw [SymplecticGroup.inv_eq_symplectic_inv A h, neg_mul, neg_mul]
section
variable {k m n : Type} {X Y D : ℕ} {A B : Matrix m n ℚ}
def Control (X : ℕ) (A : Matrix m n ℚ) : Prop := ∀ i j, |A i j| ≤ X
theorem Control.mul [Fintype m] {A : Matrix k m ℚ} (h : Control X A) (h' : Control Y B) : Control (Fintype.card m * (X * Y)) (A * B) :=
  fun i j => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℚ) * Y) fun l _ => by
    rw [abs_mul]; exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by simp))
theorem entry_bound_of_scaled (h0 : 0 < D) (h : HasBoundedIntEntries X ((D : ℚ) • A)) : Control X A := fun i j => by
  obtain ⟨z, h1, h2⟩ := ParabolicLieAlgebraBounds.boundedInt_iff_entries.1 h i j
  have h3 : |(z : ℚ)| ≤ X := by exact_mod_cast h1
  rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast] at h3
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast h0)).trans h3
theorem scaled_bound_of_entry_bound (h : HasBoundedIntEntries X ((D : ℚ) • A)) (h' : Control Y A) : HasBoundedIntEntries (D * Y) ((D : ℚ) • A) := ParabolicLieAlgebraBounds.boundedInt_iff_entries.2 fun i j => by
  obtain ⟨z, -, h2⟩ := ParabolicLieAlgebraBounds.boundedInt_iff_entries.1 h i j
  refine ⟨z, ?_, h2⟩
  have : |(z : ℚ)| ≤ D * Y := by
    rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h' i j) (Nat.cast_nonneg _)
  exact_mod_cast this
end
theorem denom_int_mul_mul {D : ℕ} {α : MatrixFamily g ℚ} (h : Lower2 D α) (A B : MatrixFamily g ℤ) : Lower2 D (intToRat A * α * intToRat B) :=
  let ⟨h0, Z, hDataZ⟩ := h
  ⟨h0, A * Z * B, (rat_matrix_mul _ _).trans (by rw [rat_matrix_mul, show intToRat Z = _ from hDataZ, mul_smul_comm, smul_mul_assoc])⟩
theorem rat_matrix_one : intToRat (1 : MatrixFamily g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem exists_poly_reduction_bound (fr : ThetaAndLieBounds.Frame) (g : ℕ) : ∃ f, ParabolicLieAlgebraBounds.Poly f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, Lower2 D α →
    ∃ γ : SubFamily g, Control (f D) (intToRat γ.1 * α) := by
  obtain ⟨c₀, c0, red⟩ := fr.reduction_const g
  obtain ⟨c, hc, hCBound⟩ := fr.reduction_exists2 g c₀ c0
  refine ⟨_, (ParabolicLieAlgebraBounds.Poly.const (Fintype.card (SymplecticIndex g))).mul (((ParabolicLieAlgebraBounds.Poly.const (Fintype.card (SymplecticIndex g))).mul ((ParabolicLieAlgebraBounds.Poly.const 1).mul
    (ParabolicLieAlgebraBounds.Poly.id2.mul (ParabolicLieAlgebraBounds.Poly.const ⌈c⁻¹⌉₊)))).mul (.const 1)), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : CoordinateFamily g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : CoordinateFamily g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : CoordinateFamily g) ∈ siegelProof g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := denom_int_mul_mul hD γ.1 1
  rw [rat_matrix_one, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize intToRat γ.1 * α = A at *
  obtain ⟨D_one_pos, W, hW⟩ := denom_int_mul_mul s2 (J _ ℤ) (J _ ℤ)
  rw [intToRat_J] at hW
  have tm : ∀ A B : MatrixFamily g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have e3 : extendModuli (rationalSymplecticAction A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [extendModuli, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show hcLe2 (I • 1 : CoordinateFamily g) = J _ ℝ by simp [hcLe2, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact Special2.G.cast_one6), symplectic_inv_eq_neg_J_mul_transpose_mul_J s1,
      ← show toR (J _ ℚ) = J _ ℝ from Special2.G.cast_J g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, hFrameCondition, hFrameBound, -⟩, -⟩ := hCBound _ hγ
  have hDiagPos := fun x => ((fr.hOneLeL4 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [e3] at hFrameBound hDiagPos
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have indexEmbed := entry_bound_of_scaled (D := 1) one_pos (by simpa using J_has_bounded_int_entries (g := g))
  refine (indexEmbed.mul fun x y => ?_).mul indexEmbed
  have D1 : (0 : ℝ) < D := by exact_mod_cast D_one_pos
  have hMulAssoc : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have b1 : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have hScaledDiagSumSq : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [hMulAssoc, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (hDiagPos x)
    rw [hScaledDiagSumSq] at this ⊢
    exact_mod_cast this
  have b2 := fun x => (le_mul_of_one_le_right hc.le (b1 x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (hFrameBound x x)) (sq_nonneg _)))
  have first_index_card_le_two_pow_T : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (hFrameBound x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (hFrameCondition (.inr i))).2 (b2 (.inr i))
    · exact (le_mul_inv_iff₀ (hFrameCondition (.inr i))).1 (b2 (.inl i))
  have hSingleLe2 := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← hMulAssoc] at hSingleLe2
  have hAbsMulLe2 : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left hSingleLe2 (sq_nonneg c)]) D1.le).2
  have hAbsLe8 : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 hAbsMulLe2).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast hAbsLe8

theorem abs_shift_sub_half_le {x x' y : ℚ} {K : ℕ} (h : |(x : ℝ) + x'| ≤ 1 / 2) (h' : |y| ≤ K) : |x' + x - 2⁻¹ * y| ≤ (1 + K : ℕ) := by
  rw [← Rat.cast_add, ← Rat.cast_abs, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by simp, Rat.cast_le, abs_le] at h
  rw [abs_le] at h' ⊢
  push_cast
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]
theorem reduction_of_ext : RepresentativeFromExt := by
  rintro ⟨fr, -, -, ⟨m1, rho_inv_mul_rho, -⟩, -⟩ g r
  obtain ⟨f, hf, H⟩ := exists_poly_reduction_bound fr g
  obtain ⟨e, he⟩ := ParabolicLieAlgebraBounds.Poly.id2.mul ((hf.add (.const 1)).add (((ParabolicLieAlgebraBounds.Poly.const (Fintype.card (SymplecticIndex g))).mul
    ((ParabolicLieAlgebraBounds.Poly.const (Fintype.card (SymplecticIndex g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * (1 * 1) * 1)))))
  refine ⟨e, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 α).1 hα
  obtain ⟨D_one_pos, X, x1, hXCondition⟩ := denominator_iff_bounded_entries.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (denominator_iff_bounded_entries.2 ⟨D_one_pos, X, x1, ((boundedEntries_matrixBlock_iff x1).1 hXCondition).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : MixedShimura2.IsPowerProductForm g r ℤ, Control 1 (b'.map Int.cast + intToRat γ₀.1 * b) :=
    ⟨of fun i j => -round ((intToRat γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (rho_inv_mul_rho g r).2.2.2 γ₀ b' _ ((hc.add ((ParabolicLieAlgebraBounds.pairing_is_symm2 (m1 := m1) (v := b'.map Int.cast)
    (v' := intToRat γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, hYRepresentation, y⟩ := denominator_iff_bounded_entries.1 (denom_int_mul_mul hD γ.1 1)
  rw [rat_matrix_one, mul_one] at y
  rw [h3, (((rho_inv_mul_rho g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨hYLower, y2, hYCondition, hYBound⟩ := (boundedEntries_matrixBlock_iff hYRepresentation).1 y
  have indexEmbed := Control.mul (A := _ᵀ) (fun i j => h2 j i) (entry_bound_of_scaled (D := 1) one_pos (by simpa using J_has_bounded_int_entries (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine bounded_matrix_iff_exists_denominator.2 ⟨D, D_one_pos, d1, (boundedEntries_matrixBlock_iff d1).2 ⟨(scaled_bound_of_entry_bound hYLower h1).mono (le _ (by omega)), (scaled_bound_of_entry_bound y2 h2).mono (le _ (by omega)),
    (scaled_bound_of_entry_bound hYCondition fun i j => (abs_neg _).trans_le (indexEmbed.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (scaled_bound_of_entry_bound hYBound fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact abs_shift_sub_half_le (h4 i j) (indexEmbed.mul h2 i j)

theorem eq_of_complex_structure_eq (hPullData : ComplexStructureEquivariance) {T T' : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) (h' : T' ∈ siegelBlockMatrices g r) (e : inducedMap T = inducedMap T') : T = T' := by
  have om : ∀ T T' : CoordinateFamily (g + r), periodGraphQuotient T * periodGraphInclusion T' = T' - T := fun T T' => by
    rw [periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
  have e1 : periodGraphQuotient T * periodBasisMatrix T * (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) = -I • (periodGraphQuotient T * periodBasisMatrix T) := by
    rw [periodBasisMatrix, mul_fromCols, om, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  have e2 : periodGraphQuotient T * inducedMap T = -I • periodGraphQuotient T := by
    rw [inducedMap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ (hPullData g r _ h).1.isUnit]
  have e3 : inducedMap T' * periodGraphInclusion T' = I • periodGraphInclusion T' := (((hPullData g r _ h').2.1 _).2 rfl).1
  have hMulAssoc := Matrix.mul_assoc (periodGraphQuotient T) (inducedMap T) (periodGraphInclusion T')
  rw [e2, e, e3, Matrix.smul_mul, Matrix.mul_smul, om, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at hMulAssoc
  exact (sub_eq_zero.1 (hMulAssoc.resolve_left fun k => I_ne_zero (by linear_combination -k / 2))).symm
theorem block_sum_mul_block_sum {R : Type} [CommRing R] (A B C D : MatrixFamily (g + r) R) : left_auxiliary_condition_proof A B * left_auxiliary_condition_proof C D = left_auxiliary_condition_proof (A * C) (B * D) := by
  simp only [left_auxiliary_condition_proof, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem blockSum_one {R : Type} [CommRing R] : left_auxiliary_condition_proof (1 : MatrixFamily (g + r) R) (1 : MatrixFamily (g + r) R) = 1 := by
  simp only [left_auxiliary_condition_proof, reindex_apply, fromBlocks_one, submatrix_one_equiv]
theorem blockSum_map2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : MatrixFamily (g + r) R) :
    (left_auxiliary_condition_proof A B).map φ = left_auxiliary_condition_proof (A.map φ) (B.map φ) := by
  rw [block_sum_eq_up_add_up, block_sum_eq_up_add_up, Matrix.map_add _ (map_add φ), map_up, map_up]
theorem blockSum_lowFixing {α α' : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) (h' : IsLowFixingSymplectic α') : IsLowFixingSymplectic (left_auxiliary_condition_proof α α') := by
  have q : ∀ {g r : ℕ} {A : MatrixFamily (g + r) ℚ}, (∀ j, A *ᵥ low ℚ g j = low ℚ g j) ↔ A * Special2.G.lowProjection g r ℚ = Special2.G.lowProjection g r ℚ := by
    intro g r A; simpa using Special2.G.mul_vec_low_iff_mul_low_projection (A := A) (c := 1)
  have hJBlockEq : J (Fin ((g + g) + (r + r))) ℚ = left_auxiliary_condition_proof (J _ ℚ) (J _ ℚ) := by
    rw [← mul_one (J (Fin ((g + g) + (r + r))) ℚ), ← blockSum_one, block_sum_eq_up_add_up, block_sum_eq_up_add_up, mul_add, mul_up_of_intertwines (J_mul_incl _), mul_up_of_intertwines (J_mul_incl _),
      mul_one]
  refine ⟨SymplecticGroup.mem_iff.2 ?_, q.2 ?_⟩
  · rw [hJBlockEq, show (left_auxiliary_condition_proof α α')ᵀ = left_auxiliary_condition_proof αᵀ α'ᵀ by rw [block_sum_eq_up_add_up, block_sum_eq_up_add_up, transpose_add, transpose_up, transpose_up], block_sum_mul_block_sum, block_sum_mul_block_sum,
      SymplecticGroup.mem_iff.1 h.1, SymplecticGroup.mem_iff.1 h'.1]
  · conv_rhs => rw [← one_mul (Special2.G.lowProjection _ _ ℚ), ← blockSum_one]
    simp only [block_sum_eq_up_add_up, add_mul, up_mul_firstProjector (controlAssignment_tag _), q.1 h.2, q.1 h'.2, one_mul]
theorem lowFixing_mul2 {α β : MatrixFamily (g + r) ℚ} (h : IsLowFixingSymplectic α) (h' : IsLowFixingSymplectic β) : IsLowFixingSymplectic (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩

theorem block_reduction_of_ext : TransformedPairBoundReduction := by
  rintro ⟨fr, -, -, ⟨m1, rho_inv_mul_rho, hFrameEstimate, hPullData, -, hFrameAux, -⟩, -⟩ hCore hConstExists2 g r
  obtain ⟨c, hConstExists2⟩ := hConstExists2 (g + g) (r + r)
  have k := ParabolicLieAlgebraBounds.Poly.const (Fintype.card (SymplecticIndex ((g + g) + (r + r))))
  have p := (ParabolicLieAlgebraBounds.Poly.id2.add (.const 2)).pow c
  obtain ⟨e, he⟩ := k.mul ((k.mul (p.mul .id2)).mul (k.mul ((k.mul ((ParabolicLieAlgebraBounds.Poly.const 1).mul p)).mul (.const 1))))
  refine ⟨e, fun α α' D 𝔲 Y T T' h h' ⟨D_one_pos, Z, hDataZ⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, hNCondition, ⟨δ, hδ, hDeltaRelation⟩, hPairCondition⟩ => ?_⟩
  have hμ := blockSum_lowFixing h h'
  have hMuEstimate := ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing hμ
  have hToCMulInv : ∀ {A : MatrixFamily (g + r) ℚ}, IsLowFixingSymplectic A → MixedShimura2.toC A * (MixedShimura2.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ siegelBlockMatrices g r, ∀ T' ∈ siegelBlockMatrices g r, rationalSymplecticAction (left_auxiliary_condition_proof α α') (reindexedBlockDiagonal T T') = reindexedBlockDiagonal (rationalSymplecticAction α T) (rationalSymplecticAction α' T') :=
    fun T a T' a' => by
      obtain ⟨b1, b2, -⟩ := (hPullData g r T a).2.2.2 α h
      obtain ⟨first_index_card_le_two_pow_T, hSingleLe2, -⟩ := (hPullData g r T' a').2.2.2 α' h'
      have c1 := ((hCore g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((hCore g r g r).1 _ _).1.2 ⟨b1, first_index_card_le_two_pow_T⟩
      obtain ⟨hAbsMulLe2, hAbsLe8, -⟩ := (hPullData _ _ _ c1).2.2.2 _ hμ
      refine eq_of_complex_structure_eq hPullData hAbsMulLe2 c2 ?_
      rw [hAbsLe8, ((hCore g r g r).1 _ _).2.2 c1, ((hCore g r g r).1 _ _).2.2 c2, b2, hSingleLe2,
        show MixedShimura2.toC (left_auxiliary_condition_proof α α') = left_auxiliary_condition_proof (MixedShimura2.toC α) (MixedShimura2.toC α') from blockSum_map2 (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := left_auxiliary_condition_proof (MixedShimura2.toC α)⁻¹ (MixedShimura2.toC α')⁻¹) (by rw [block_sum_mul_block_sum, hToCMulInv h, hToCMulInv h', blockSum_one]), block_sum_mul_block_sum, block_sum_mul_block_sum]
  obtain ⟨hT, hT'⟩ := ((hCore g r g r).1 _ _).1.1 hNCondition.1
  obtain ⟨hQLower, hQUpper⟩ := ParabolicLieAlgebraBounds.exists_conj_image hMuEstimate 𝔮
  have hBlockLower : Lower2 D (left_auxiliary_condition_proof α α') := ⟨D_one_pos, left_auxiliary_condition_proof Z Z', (blockSum_map2 (Int.castRingHom ℚ) _ _).trans (by
    erw [hDataZ, hZ']; rw [block_sum_eq_up_add_up, block_sum_eq_up_add_up, up_smul, up_smul, smul_add])⟩
  have hν := lowFixing_mul2 hμ ((rho_inv_mul_rho _ _).2.2.1 _ (Special2.G.fixes_low_inv hδ)).1
  obtain ⟨γ, hγ, hGammaBound⟩ := hConstExists2 _ D hν (by simpa only [rat_matrix_one, one_mul] using denom_int_mul_mul hBlockLower 1 δ⁻¹.1)
  obtain ⟨E, hEPos, -, ib⟩ := bounded_matrix_iff_exists_denominator.1 (hGammaBound.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨hQLower, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((hFrameAux _ _ _ hμ).2.2.2 _ _ hQUpper).2.2 _ hNCondition.1).2.1 hNCondition,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← ParabolicLieAlgebraBounds.conj_inv_conj3 hMuEstimate A] at hA ⊢
    show ParabolicLieAlgebraBounds.conjLinear (left_auxiliary_condition_proof α α') ((left_auxiliary_condition_proof α α')⁻¹ * A * left_auxiliary_condition_proof α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (hDeltaRelation ((hQUpper _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show left_auxiliary_condition_proof α α' * A * (left_auxiliary_condition_proof α α')⁻¹ ∈ Submodule.span ℚ _
    have hECastNonzero : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hEPos.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero hECastNonzero hECastNonzero)).1 (Submodule.subset_span ⟨hQLower.smul_mem _ ((hQUpper A).1 a1), ?_⟩)
    obtain ⟨B', b1, b2⟩ := ((ib.mul (ParabolicLieAlgebraBounds.HasBoundedIntEntries.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((J_has_bounded_int_entries.mul ib.translateWitt).mul J_has_bounded_int_entries).neg2).mono (he (D + N))
    refine ⟨B', b1, b2.trans ?_⟩
    have hDeltaEstimate := ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing ((rho_inv_mul_rho _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← symplectic_inv_eq_neg_J_mul_transpose_mul_J (lowFixing_mul2 ((rho_inv_mul_rho _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ParabolicLieAlgebraBounds.rat_matrix_inv, ParabolicLieAlgebraBounds.rat_matrix_inv, inv_inv,
      ← ParabolicLieAlgebraBounds.rat_matrix_inv δ]
    show _ = _ * ((E * E : ℚ) • (left_auxiliary_condition_proof α α' * A * (left_auxiliary_condition_proof α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ hDeltaEstimate]
  · rw [← (((hFrameAux _ _ _ h).2.2.2 _ _ ((hFrameAux _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨b1, -, b2⟩ := (hPullData g r T₁ h1).2.2.2 _ (hFrameAux _ _ _ h').1
    have first_index_card_le_two_pow_T := b2 _ h'
    rw [mul_nonsing_inv _ (ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing h'), ((fr.hL2 _).2.2.1 _).1] at first_index_card_le_two_pow_T
    rw [first_index_card_le_two_pow_T, ← (((hFrameAux _ _ _ h').2.2.2 _ _ ((hFrameAux _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, hPairCondition T₀ h0 _ b1 ?_, rfl⟩
    have hSingleLe2 := (((hFrameAux _ _ _ (hFrameAux _ _ _ hμ).1).2.2.2 _ _ (ParabolicLieAlgebraBounds.lie_conjugacy_inv hMuEstimate hQUpper)).2.2 _ ad.1).2.1 ad
    rwa [first_index_card_le_two_pow_T, ← act _ h0.1 _ b1, ← ((hPullData _ _ _ (((hCore g r g r).1 _ _).1.2 ⟨h0.1, b1⟩)).2.2.2 _ hμ).2.2 _ (hFrameAux _ _ _ hμ).1,
      nonsing_inv_mul _ hMuEstimate, ((fr.hL2 _).2.2.1 _).1] at hSingleLe2

end MixedShimura2.PointedDifferentialAlgebra
