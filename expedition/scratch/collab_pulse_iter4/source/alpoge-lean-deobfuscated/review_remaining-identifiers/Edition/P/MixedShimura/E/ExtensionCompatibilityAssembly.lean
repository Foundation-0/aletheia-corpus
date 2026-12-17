/- Reading edition
Unpacks a packaged extension hypothesis and combines product compatibility with further
structural inputs to establish a statement about atypical intersections.
-/

import P.MixedShimura.B.BlockDiagonalSymplecticEmbeddings
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2
open MixedShimura2.MixedArithmeticBounds (rowSchedule Ext)
open MixedShimura2.ParabolicLieAlgebraBounds (HasBoundedIntEntries intMatrixCast2 matrixFlatten quadratic_schedule_bound intVecToComplex DefiningMatrices HasBoundedIntegerCoefficients)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem atypical_framework_holds : ProductIdentitiesReduction := by
  rintro ⟨fr, -, -, ⟨m1, hRhoInvMulRho, hBound2, hMul, -⟩, -, ⟨-, hTernaryWeights, -⟩, -⟩ hCore hPairing - g₀ g₁ r
  have hBlockSecond := fun {g} {T : CoordinateFamily (g + r)} h => ((hBound2 g r).1 T h).2.1
  have sg : ∀ T₀ ∈ siegelBlockMatrices g₀ r, ∀ T₁ ∈ siegelBlockMatrices g₁ r, blockDiagonal2 (tau2 T₀) (tau2 T₁) ∈ siegelProof (g₀ + g₁) := fun T₀ h₀ T₁ h₁ =>
    tau_product T₀ T₁ ▸ (((hCore g₀ r g₁ r).1 T₀ T₁).1.2 ⟨h₀, h₁⟩).2
  refine ⟨fun T₀ h₀ T₁ h₁ => ?_, fun T hT h => ?_⟩
  · obtain ⟨a1, a2, a3, hIterateT, hIteratePrime⟩ := (hBound2 _ r).2.1 _ (sg T₀ h₀ T₁ h₁)
      (coordinateInclusionMatrix ℝ (Fin.castAdd g₁ : Fin g₀ → _) * lowerUnit T₀ + coordinateInclusionMatrix ℝ (Fin.natAdd g₀ : Fin g₁ → _) * lowerUnit T₁) _ ((hBlockSecond h₀).add (hBlockSecond h₁))
    rw [← combined_eq_pointToModel_blockDiag h₀ h₁] at a1 a2 a3 hIterateT hIteratePrime
    have hSymAgree := (congrArg hcLe2 a2).trans (periodMap_blockDiag (τ₀ := tau2 T₀) (τ₁ := tau2 T₁) h₀.2 h₁.2)
    refine ⟨a1, hSymAgree, a3, hIterateT, ?_, fun S hS => ?_, fun M o c => ?_, fun β D hβ hD => ?_⟩
    · have r1 : ∀ {m n : Type} (A B : Matrix m n ℝ), local_rules (A + B) = local_rules A + local_rules B := fun A B => by ext; simp [local_rules]
      have r2 : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : MatrixFamily a ℝ), local_rules (up f A) = up f (local_rules A) := fun f => map_up ofRealHom
      have hToCMulEq : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : MixedShimura2.IsPowerProductForm a r ℝ), local_rules (coordinateInclusionMatrix ℝ f * A) = coordinateInclusionMatrix ℂ f * local_rules A := fun f A =>
        (Matrix.map_mul (f := ofRealHom)).trans (by rw [incl_map]; rfl)
      have hToCZeroEq : MixedShimura2.toC (lowerRightBlock2 (g₀ + g₁) r) = toSubmodule2 1 0 0 0 := (map_to_submodule _ _ _ _ (Rat.castHom ℂ).toAddMonoidHom).trans (by simp)
      rw [(hMul _ r _ a1).2.2.1, (hMul _ r _ h₀).2.2.1, (hMul _ r _ h₁).2.2.1, hSymAgree, a3, hIterateT, up_add_mul_embed_sum, pairing_direct_sum, up_ih_parabolicElement, up_ih_parabolicElement, hToCZeroEq,
        ParabolicLieAlgebraBounds.to_submodule_add_to_submodule (m1 := m1), ParabolicLieAlgebraBounds.smul_to_submodule (m1 := m1), ParabolicLieAlgebraBounds.to_submodule_sub_to_submodule (m1 := m1)]
      simp only [r1, r2, hToCMulEq]
      congr 1
      · simp
      · simp
      · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
      · module
    · obtain ⟨c1, c2, hCoeffBound40, slotLabels, -⟩ := (hBound2 _ r).2.1 (tau2 T₀) h₀.2 (lowerUnit T₀) _ ((hBlockSecond h₀).add hS)
      obtain ⟨d1, d2, d3, hDiagBound2, -⟩ := (hBound2 _ r).2.1 (tau2 T₁) h₁.2 (lowerUnit T₁) _ ((hBlockSecond h₁).add hS.neg)
      rw [((hBound2 _ r).1 _ h₀).2.2.2, ((hBound2 _ r).1 _ h₁).2.2.2, combined_eq_pointToModel_blockDiag c1 d1, c2, hCoeffBound40, slotLabels, d2, d3, hDiagBound2, combined_eq_pointToModel_blockDiag h₀ h₁,
        add_add_add_comm, add_neg_cancel, add_zero]
    · rw [(((hTernaryWeights _ r).1 _ a1).2.2.2 M _).1, (((hTernaryWeights _ r).1 _ h₀).2.2.2 M _).1, (((hTernaryWeights _ r).1 _ h₁).2.2.2 M _).1, a2, hIterateT,
        ← (congrArg _ a3).trans (inclT_mul_embed_sum _ _).1, ← (congrArg _ a3).trans (inclT_mul_embed_sum _ _).2, inclT_mul_eq_submatrix, inclT_mul_eq_submatrix, mul_mul_mul_comm,
        ← B.ex_add, add_mulVec, dotProduct_add, add_div, eval2, eval2, eval2, lowerTail, lowerTail, lowerTail, blockDiagonal2, hPairing _ _ (tau2 T₀) h₀.2 (tau2 T₁) h₁.2,
        mul_mul_mul_comm (ex _), ← B.ex_add, B.symplectic_pairing_cast_eq, B.symplectic_pairing_cast_eq, B.symplectic_pairing_cast_eq]
      congr 3
      simp [dotProduct, mulVec, Fin.sum_univ_add, B.pre_finiteness_statement_holds, B.finiteness_statement_holds]
      ring
    · obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((hRhoInvMulRho g₁ r).1 ℚ).1 β).1 hβ
      have s1 := padIdentity_mem_symplectic (a := g₀) hγ
      obtain ⟨c0, hCZeroSpec, -⟩ := ((fr.hL2 g₁).2.2.2 γ hγ).2 (tau2 T₁) h₁.2
      have hGammaBound := ((hBound2 _ r).2.1 (tau2 T₁) h₁.2 (lowerUnit T₁) _ (hBlockSecond h₁)).2.2.2.2 γ hγ b c hc
      rw [((hBound2 _ r).1 _ h₁).1] at hGammaBound
      obtain ⟨c1, c2, hCoeffBound40, slotLabels, -⟩ := (hBound2 _ r).2.1 _ c0 (toR γ * lowerUnit T₁ + realMatrix b) _ ((hBlockSecond h₁).add (((hc.map (Rat.cast : ℚ → ℝ)).add
        ((ParabolicLieAlgebraBounds.pairing_is_symm2 (m1 := m1) (v := realMatrix b) (v' := toR γ * lowerUnit T₁)).smul (2 : ℝ)⁻¹)).map ofReal))
      refine ⟨jacobiBlockMatrix (extendByIdentity2 g₀ γ) (coordinateInclusionMatrix ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) c,
        (((hRhoInvMulRho _ r).1 ℚ).1 _).2 ⟨_, s1, _, c, hc, rfl⟩, ?_, ?_⟩
      · obtain ⟨hDOnePos, X, x1, hBetaLe⟩ := denominator_iff_bounded_entries.1 hD
        obtain ⟨hOneLeY, y2, hCubeAux, hDeltaFourth⟩ := (boundedEntries_matrixBlock_iff x1).1 hBetaLe
        have hNatAddBlock : HasBoundedIntEntries 1 (coordinateInclusionMatrix ℚ (Fin.natAdd g₀ : Fin g₁ → _)) := ParabolicLieAlgebraBounds.boundedInt_one.sub' _ _
        have i0 : HasBoundedIntEntries 1 (coordinateInclusionMatrix ℚ (Fin.castAdd g₁ : Fin g₀ → _)) := ParabolicLieAlgebraBounds.boundedInt_one.sub' _ _
        have hCombinedSmul := (((i0.mul ParabolicLieAlgebraBounds.boundedInt_one).mul i0.translateWitt).smul D).add ((hNatAddBlock.mul hOneLeY).mul hNatAddBlock.translateWitt)
        have hFirstProduct := hNatAddBlock.mul y2
        have hSecondProduct := hCubeAux.mul hNatAddBlock.translateWitt
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at hCombinedSmul
        rw [Matrix.mul_smul] at hFirstProduct
        rw [Matrix.smul_mul] at hSecondProduct
        refine denominator_iff_bounded_entries.2 ⟨hDOnePos, X + (_ + (_ + _)), x1.trans (Nat.le_add_right _ _), (boundedEntries_matrixBlock_iff (x1.trans (Nat.le_add_right _ _))).2
          ⟨hCombinedSmul.mono (le_add_left (Nat.le_add_right _ _)), hFirstProduct.mono (le_add_left (le_add_left (Nat.le_add_right _ _))),
            Eq.mp (congrArg (fun A => HasBoundedIntEntries _ ((D : ℚ) • A)) ?_) (hSecondProduct.mono (le_add_left (le_add_left (Nat.le_add_left _ _)))),
            Eq.mp (congrArg (fun A => HasBoundedIntEntries _ ((D : ℚ) • (c - (2 : ℚ)⁻¹ • A))) ?_) (hDeltaFourth.mono (Nat.le_add_right _ _))⟩⟩
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), inclT_mul_J, extendByIdentity2, up, up]
          simp only [Matrix.mul_assoc, (inclT_mul_embed_sum _ _).2, Matrix.neg_mul]
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), inclT_mul_J]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc _ᵀ (coordinateInclusionMatrix _ _), inclT_mul_incl (Fin.natAdd_injective g₁ g₀), Matrix.one_mul]
      · have t1 : toR (extendByIdentity2 g₀ γ) = up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ) :=
          (Matrix.map_add _ (map_add (Rat.castHom ℝ)) _ _).trans (by
            rw [map_up, map_up, Matrix.map_one _ (map_zero _) (map_one _)]; rfl)
        have t2 : realMatrix (coordinateInclusionMatrix ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) = coordinateInclusionMatrix ℝ (Fin.castAdd g₁ : Fin g₀ → _) * (0 : MixedShimura2.IsPowerProductForm g₀ r ℝ) + coordinateInclusionMatrix ℝ (Fin.natAdd g₀ : Fin g₁ → _) * realMatrix b :=
          (Matrix.map_mul (f := Rat.castHom ℝ)).trans (by rw [incl_map, Matrix.mul_zero, zero_add]; rfl)
        have hDetUnit : IsUnit (toR γ).det := (Rat.castHom ℝ).map_det γ ▸ (SymplecticGroup.symplectic_det hγ).map (Rat.castHom ℝ)
        obtain ⟨d0, hDZeroSpec, -⟩ := ((fr.hL2 _).2.2.2 _ s1).2 _ (sg T₀ h₀ T₁ h₁)
        have d1 := sg T₀ h₀ _ c1
        rw [hIteratePrime _ s1 _ c hc, hGammaBound]
        erw [combined_eq_pointToModel_blockDiag h₀ c1, c2, hCoeffBound40, slotLabels]
        rw [c2] at d1
        rw [t1, t2, up_add_mul_embed_sum, pairing_direct_sum, ParabolicLieAlgebraBounds.pairing_zero_left4, (fr.hOneLeL4 _).2.1 d0 d1 (by
          rw [hDZeroSpec, periodMap_blockDiag (τ₀ := tau2 T₀) (τ₁ := tau2 T₁) h₀.2 h₁.2, periodMap_blockDiag (τ₀ := tau2 T₀) h₀.2 c0, hCZeroSpec, t1,
            inv_eq_right_inv (B := up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ)⁻¹) (by
              rw [up_add_mul_up_add, mul_nonsing_inv _ hDetUnit, mul_one, up_castAdd_add_up_natAdd]), up_add_mul_up_add, up_add_mul_up_add, one_mul, mul_one])]
        congr 1
        · simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.one_mul]; abel
        · rw [zero_add, add_assoc]; rfl
  · have e0 := fromBlocks_blockDiag_eq_up_add (R := ℝ) (a := g₀) (b := g₁) 0 0 0 0 1 0 0 1
    rw [fromBlocks_zero, fromBlocks_one, up_zero, zero_add, show blockDiagonal2 (0 : Matrix (Fin g₀) (Fin g₀) ℝ)
      (0 : Matrix (Fin g₁) (Fin g₁) ℝ) = 0 by simp [blockDiagonal2]] at e0
    rw [← e0, hcLe2, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h
    have u : IsUnit ((tau2 T).map im).det := hT.2.2.det_pos.ne'.isUnit
    have hImCommutes : (tau2 T).map im * blockDiagonal2 0 1 = blockDiagonal2 0 1 * (tau2 T).map im := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * blockDiagonal2 0 1) u, mul_assoc _ (blockDiagonal2 0 1), ← h.2.2.1, mul_nonsing_inv_cancel_left _ _ u]
    have hReCommutes : (tau2 T).map re * blockDiagonal2 0 1 = blockDiagonal2 0 1 * (tau2 T).map re := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * blockDiagonal2 0 1) u, mul_assoc _ (blockDiagonal2 0 1), ← h.2.2.1, ← mul_assoc, h.1, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ u]
    have hOffDiagZero : ∀ x y, tau2 T (Fin.castAdd g₁ x) (Fin.natAdd g₀ y) = 0 := fun x y => Complex.ext
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, blockDiagonal2, Matrix.one_apply] using congrFun₂ hReCommutes (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, blockDiagonal2, Matrix.one_apply] using congrFun₂ hImCommutes (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
    have hOffDiagZeroFlip : ∀ x y, tau2 T (Fin.natAdd g₀ y) (Fin.castAdd g₁ x) = 0 := fun x y => (hT.2.1.apply _ _).trans (hOffDiagZero x y)
    obtain ⟨c1, c2, hCoeffBound40, slotLabels, -⟩ := (hBound2 _ r).2.1 ((tau2 T).submatrix (Fin.castAdd g₁) (Fin.castAdd g₁))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.castAdd_injective _ _)⟩ ((coordinateInclusionMatrix ℝ (Fin.castAdd g₁ : Fin g₀ → _))ᵀ * lowerUnit T) _ (hBlockSecond hT)
    obtain ⟨d1, d2, d3, hDiagBound2, -⟩ := (hBound2 _ r).2.1 ((tau2 T).submatrix (Fin.natAdd g₀) (Fin.natAdd g₀))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.natAdd_injective _ _)⟩ ((coordinateInclusionMatrix ℝ (Fin.natAdd g₀ : Fin g₁ → _))ᵀ * lowerUnit T) 0 isSymm_zero
    refine ⟨_, c1, _, d1, ?_⟩
    rw [combined_eq_pointToModel_blockDiag c1 d1, c2, hCoeffBound40, slotLabels, d2, d3, hDiagBound2, ← split, add_zero, show blockDiagonal2 _ _ = tau2 T from
      ext_finSum (by rintro (x | x) (y | y) <;> simp [blockDiagonal2, hOffDiagZero, hOffDiagZeroFlip]), ((hBound2 _ r).1 _ hT).1]

end MixedShimura2.PointedDifferentialAlgebra
