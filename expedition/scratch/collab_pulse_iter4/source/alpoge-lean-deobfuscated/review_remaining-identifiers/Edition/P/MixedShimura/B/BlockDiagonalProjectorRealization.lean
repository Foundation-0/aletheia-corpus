/- Reading edition
Develops algebraic rules for repeated block-diagonal matrices, including transpose,
negation, vector action and commutation, then uses them to realize bounded centralizer
trace projections polynomially.
-/

import P.MixedShimura.I.IndexInclusionMatricesAndEmbeddings
import P.MixedShimura.B.BlockParabolicLieAlgebra
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2
open MixedShimura2.MixedArithmeticBounds (rowSchedule Ext)
open MixedShimura2.ParabolicLieAlgebraBounds (HasBoundedIntEntries intMatrixCast2 matrixFlatten quadratic_schedule_bound intVecToComplex DefiningMatrices HasBoundedIntegerCoefficients)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [CommRing R] (A B : MatrixFamily g R) (M : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) R)
theorem repeated_block_diagonal_mul : rowSchedule (Fin r) (A * B) = rowSchedule (Fin r) A * rowSchedule (Fin r) B := blockDiagonal_mul (fun _ => A) fun _ => B
theorem rowSchedule_transpose : (rowSchedule (Fin r) A)ᵀ = rowSchedule (Fin r) Aᵀ := blockDiagonal_transpose _
theorem repeated_block_diagonal_one : rowSchedule (Fin r) (1 : MatrixFamily g R) = 1 := blockDiagonal_one
theorem rowSchedule_neg : rowSchedule (Fin r) (-A) = -rowSchedule (Fin r) A := blockDiagonal_neg fun _ => A
theorem map_repeated_block_diagonal {S : Type} [CommRing S] (φ : R →+* S) : (rowSchedule (Fin r) A).map φ = rowSchedule (Fin r) (A.map φ) :=
  blockDiagonal_map _ _ (map_zero φ)
theorem rowSchedule_mulVec_flatten (w : MixedShimura2.IsPowerProductForm g r R) : rowSchedule (Fin r) A *ᵥ flattenMatrix w = flattenMatrix (A * w) := by
  funext ⟨i, j⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, rowSchedule, blockDiagonal_apply, flattenMatrix, Matrix.mul_apply]
theorem rowSchedule_commute_iff : rowSchedule (Fin r) A * M = M * rowSchedule (Fin r) A ↔ ∀ p : Fin r × Fin r,
    A * M.submatrix (·, p.1) (·, p.2) = M.submatrix (·, p.1) (·, p.2) * A := by
  have e1 : ∀ i j i' j', (rowSchedule (Fin r) A * M) (i, j) (i', j') = (A * M.submatrix (·, j) (·, j')) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, rowSchedule, blockDiagonal_apply, Matrix.mul_apply]
  have e2 : ∀ i j i' j', (M * rowSchedule (Fin r) A) (i, j) (i', j') = (M.submatrix (·, j) (·, j') * A) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, rowSchedule, blockDiagonal_apply, Matrix.mul_apply]
  exact ⟨fun h p => Matrix.ext fun i i' => by rw [← e1, h, e2], fun h => Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => by
    rw [e1, e2, h (j, j')]⟩
end
theorem trace_le_card_of_idempotent2 {κ : Type} [Fintype κ] [DecidableEq κ] {e : Matrix κ κ ℝ} (h : e * e = e) : e.trace ≤ Fintype.card κ := by
  have h1 : IsIdempotentElem (toLin' e) := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, h]
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h1).trace, ← Module.finrank_fintype_fun_eq_card ℝ]
  exact_mod_cast Submodule.finrank_le _

theorem centralizer_projections_of_action (routing_lower_bound : GramDeterminantBounds) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) {D P} (h : IsCompatibleScaledProjector (r := r) τ D P) (γ : SubFamily g) :
    IsCompatibleScaledProjector (act2 γ.1 τ) D (rowSchedule (Fin r) γ.1 * P * rowSchedule (Fin r) γ⁻¹.1) := by
  have hMulInv10 : ∀ γ : SubFamily g, γ.1 * γ⁻¹.1 = 1 := fun γ => congrArg Subtype.val (mul_inv_cancel γ)
  have hInvMulRow : rowSchedule (Fin r) γ⁻¹.1 * rowSchedule (Fin r) γ.1 = 1 := by
    rw [← repeated_block_diagonal_mul, show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), repeated_block_diagonal_one]
  have hTransposeMulJ : ∀ γ : SubFamily g, (rowSchedule (Fin r) γ.1)ᵀ * rowSchedule (Fin r) (J _ ℤ) = rowSchedule (Fin r) (J _ ℤ) * rowSchedule (Fin r) γ⁻¹.1 := fun γ => by
    rw [rowSchedule_transpose, ← repeated_block_diagonal_mul, ← repeated_block_diagonal_mul, ← mul_one (_ * J _ ℤ), ← hMulInv10 γ, ← mul_assoc, SymplecticGroup.mem_iff'.1 γ.2]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc _ (_ * P), ← mul_assoc _ _ P, hInvMulRow, one_mul, mul_assoc, ← mul_assoc P, h.2.1, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, hTransposeMulJ, ← mul_assoc Pᵀ, h.2.2.1, mul_assoc, ← mul_assoc, hTransposeMulJ, inv_inv]
    simp only [mul_assoc]
  · let φ := (Rat.castHom ℝ).comp (Int.castRingHom ℚ)
    have h4 : rowSchedule (Fin r) (hcLe2 τ) * P.map φ = P.map φ * rowSchedule (Fin r) (hcLe2 τ) := h.2.2.2
    have hMappedEq := congrArg (·.map φ) hInvMulRow
    simp only [Matrix.map_mul, map_repeated_block_diagonal, Matrix.map_one _ (map_zero φ) (map_one φ)] at hMappedEq
    show rowSchedule (Fin r) _ * (_ : Matrix _ _ ℤ).map φ = (_ : Matrix _ _ ℤ).map φ * rowSchedule (Fin r) _
    rw [(routing_lower_bound g).1, (((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 γ).1).2 τ hτ).2.1, show toR (intToRat γ.1) = γ.1.map φ from rfl,
      inv_eq_right_inv (B := γ⁻¹.1.map φ) (by rw [← Matrix.map_mul, hMulInv10, Matrix.map_one _ (map_zero φ) (map_one φ)]),
      Matrix.map_mul, Matrix.map_mul, map_repeated_block_diagonal, map_repeated_block_diagonal, repeated_block_diagonal_mul, repeated_block_diagonal_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (rowSchedule _ (γ⁻¹.1.map φ)), ← mul_assoc (rowSchedule _ (γ⁻¹.1.map φ)), hMappedEq, one_mul, one_mul, ← mul_assoc (rowSchedule _ (hcLe2 τ)), h4,
      mul_assoc]

theorem exists_poly_bound_projections (fr : ThetaAndLieBounds.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) : ∃ f, ParabolicLieAlgebraBounds.Poly f ∧ ∀ τ : CoordinateFamily g, IsReduced3 c₀ τ →
    ∀ D P, IsCompatibleScaledProjector (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', hc', hSmallConstantSpec⟩ := fr.reduction_exists2 g c₀ c0
  have hc := lt_min hc' one_pos
  obtain ⟨C, hConstantSpec⟩ := fr.constBound (SymplecticIndex g × Fin r) _ (pow_pos hc 2)
  refine ⟨_, (ParabolicLieAlgebraBounds.Poly.const ⌈C⌉₊).mul ((ParabolicLieAlgebraBounds.Poly.id2.mul (ParabolicLieAlgebraBounds.Poly.id2.mul (.const (Fintype.card (SymplecticIndex g × Fin r))))).add (.const 1)),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.nestedBound4 _ (Fin r) _ _ _ hc ((fr.nestedBound4 _ (Fin r) _ _ _ hc' (hSmallConstantSpec τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (extendModuli τ) (1 : Matrix (Fin r) (Fin r) ℝ) = rowSchedule (Fin r) (extendModuli τ) from kronecker_one _] at w
  have u : IsUnit (rowSchedule (Fin r) (extendModuli τ)).det := isUnit_det_of_right_inverse (B := rowSchedule (Fin r) (extendModuli τ)⁻¹) (by
    rw [← repeated_block_diagonal_mul, mul_nonsing_inv _ (by rw [((fr.hOneLeL4 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), repeated_block_diagonal_one])
  have tm : ∀ A B : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ, intMatrixToReal2 (A * B) = intMatrixToReal2 A * intMatrixToReal2 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg intMatrixToReal2 h.2.1
  have h3 := congrArg intMatrixToReal2 h.2.2.1
  have h4 : rowSchedule (Fin r) (hcLe2 τ) * ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey P) = ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey P) * rowSchedule (Fin r) (hcLe2 τ) := h.2.2.2
  rw [show ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey P) = intMatrixToReal2 P by ext; simp [ThetaMatrixArithmetic.realMatrix, ThetaMatrixArithmetic.queryKey, intMatrixToReal2]] at h4
  rw [tm, show intMatrixToReal2 ((D : ℤ) • P) = (D : ℝ) • intMatrixToReal2 P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show intMatrixToReal2 (rowSchedule (Fin r) (J (Fin g) ℤ)) = rowSchedule (Fin r) (J (Fin g) ℝ) from (map_repeated_block_diagonal _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show intMatrixToReal2 Pᵀ = (intMatrixToReal2 P)ᵀ from rfl] at h3
  have h5 : (intMatrixToReal2 P)ᵀ * rowSchedule (Fin r) (extendModuli τ) = rowSchedule (Fin r) (extendModuli τ) * intMatrixToReal2 P := by
    rw [extendModuli, rowSchedule_neg, repeated_block_diagonal_mul, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have hDPos : (0 : ℝ) < D := by exact_mod_cast h.1
  have hScaledMatrixSpec := trace_le_card_of_idempotent2 (e := (D : ℝ)⁻¹ • intMatrixToReal2 P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ hDPos.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ hDPos] at hScaledMatrixSpec
  have := hConstantSpec _ _ (D * (D * Fintype.card (SymplecticIndex g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hScaledMatrixSpec hDPos.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))

theorem projector_realization_holds : ProjectorRealizationFromExt := by
  rintro ⟨fr, -⟩ g r
  obtain ⟨c₀, c0, red⟩ := fr.reduction_const g
  obtain ⟨f, hf, H⟩ := exists_poly_bound_projections fr g r c0
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, hFrameAux, -⟩ := fr.existsSubspace g
  obtain ⟨f', hf', H'⟩ := ParabolicLieAlgebraBounds.exists_poly_bound_inf 𝔰.toSubmodule
  have k := ParabolicLieAlgebraBounds.Poly.const (Fintype.card (SymplecticIndex g))
  obtain ⟨e, he⟩ := (hf'.comp ((k.mul ((ParabolicLieAlgebraBounds.Poly.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((ParabolicLieAlgebraBounds.kernel_bound_poly (SymplecticIndex g × Fin r)).comp (hf.add (ParabolicLieAlgebraBounds.Poly.id2.mul (.const 1))))
  refine ⟨e, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := centralizer_projections_of_action fr.hL2 hτ h γ
  have hCastMul : ∀ A B : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ, ThetaMatrixArithmetic.queryKey (A * B) = ThetaMatrixArithmetic.queryKey A * ThetaMatrixArithmetic.queryKey B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have hCastBlockMatrix : ∀ A : MatrixFamily g ℤ, ThetaMatrixArithmetic.queryKey (rowSchedule (Fin r) A) = rowSchedule (Fin r) (intToRat A) := fun A => map_repeated_block_diagonal A (Int.castRingHom ℚ)
  have hMulInv10 : rowSchedule (Fin r) (intToRat γ⁻¹.1) * rowSchedule (Fin r) (intToRat γ.1) = 1 := by
    rw [← repeated_block_diagonal_mul, ← ParabolicLieAlgebraBounds.rat_matrix_inv, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), repeated_block_diagonal_one]
  have hInvMulRow : ∀ w, IsTrivialOn D (rowSchedule (Fin r) γ.1 * P * rowSchedule (Fin r) γ⁻¹.1) (intToRat γ.1 * w) ↔ IsTrivialOn D P w := fun w => by
    rw [IsTrivialOn, IsTrivialOn, ← rowSchedule_mulVec_flatten, mulVec_mulVec, hCastMul, hCastMul, hCastBlockMatrix, hCastBlockMatrix, mul_assoc, hMulInv10, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (rowSchedule (Fin r) (intToRat γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (rowSchedule (Fin r) (intToRat γ⁻¹.1)), hMulInv10, one_mulVec] using this
  generalize rowSchedule (Fin r) γ.1 * P * rowSchedule (Fin r) γ⁻¹.1 = P' at h' hInvMulRow
  have ib : HasBoundedIntEntries (f D) (ThetaMatrixArithmetic.queryKey P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, hSubmatrixSetSpec, hSubmatrixSetAux⟩ := hFrameAux (Set.range fun p : Fin r × Fin r => (ThetaMatrixArithmetic.queryKey P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at hSubmatrixSetSpec hSubmatrixSetAux
  let ψ : MixedShimura2.IsPowerProductForm g r ℚ →ₗ[ℚ] (SymplecticIndex g × Fin r → ℚ) := toLin' (ThetaMatrixArithmetic.queryKey P' - (D : ℚ) • 1) ∘ₗ (matrixFlatten ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ IsTrivialOn D P' w := fun w => by
    show (ThetaMatrixArithmetic.queryKey P' - (D : ℚ) • 1) *ᵥ flattenMatrix w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, IsTrivialOn]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    ParabolicLieAlgebraBounds.generator_bound_mono (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : SymplecticIndex g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((ThetaMatrixArithmetic.queryKey P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((ThetaMatrixArithmetic.queryKey P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (hSubmatrixSetSpec A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    ParabolicLieAlgebraBounds.generator_bound_mono (ParabolicLieAlgebraBounds.boundedBasis_of_definingEquations ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (hInvMulRow w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(hSubmatrixSetAux _).2 ((rowSchedule_commute_iff _ (ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey P'))).1 h'.2.2.2), (s2 _).2 ((fr.hOneLeL4 g).1 _ hγ.1).2.1⟩
  · rw [IsTrivialOn, ← rowSchedule_mulVec_flatten, mulVec_mulVec, ← (rowSchedule_commute_iff _ _).2 ((hSubmatrixSetSpec a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact ParabolicLieAlgebraBounds.boundedInt_iff_entries.2 fun i j => ParabolicLieAlgebraBounds.boundedInt_iff_entries.1 (((ParabolicLieAlgebraBounds.boundedInt_single i j).mul (ib.sub' (·, p.1) (·, p.2))).sub2
      ((ib.sub' (·, p.1) (·, p.2)).mul (ParabolicLieAlgebraBounds.boundedInt_single i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine ParabolicLieAlgebraBounds.boundedInt_iff_entries.2 fun i j => (ParabolicLieAlgebraBounds.boundedInt_iff_entries.1 (ib.sub2 (ParabolicLieAlgebraBounds.boundedInt_one.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((ThetaMatrixArithmetic.queryKey P' - (D : ℚ) • 1) *ᵥ flattenMatrix (single i j 1)) p
    rw [show flattenMatrix (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [flattenMatrix, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff

end MixedShimura2.PointedDifferentialAlgebra
