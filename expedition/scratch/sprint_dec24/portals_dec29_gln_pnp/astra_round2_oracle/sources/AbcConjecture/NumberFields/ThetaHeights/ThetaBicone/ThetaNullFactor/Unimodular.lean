module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullFactorLevelTwo

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private abbrev complexMatrix (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  U.map (Int.cast : ℤ → ℂ)

private lemma complexMatrix_mul_inv (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    complexMatrix U * complexMatrix U⁻¹ = 1 := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (mul_nonsing_inv U hU)
  simp only [Matrix.map_mul] at h
  simpa using h

private def transposeMulVecEquiv (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun n := U⁻¹ᵀ *ᵥ n
  left_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

private lemma intVector_transpose_mulVec (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    intVector (Uᵀ *ᵥ n) = (complexMatrix U)ᵀ *ᵥ intVector n := by
  ext j
  have h := RingHom.map_mulVec (Int.castRingHom ℂ) Uᵀ n j
  exact h

private lemma thetaSeries_unimodular (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    thetaSeries (complexMatrix U * τ * (complexMatrix U)ᵀ) 0 0 (complexMatrix U *ᵥ z) =
      thetaSeries τ 0 0 z := by
  have key : ∀ v w : Fin g → ℂ,
      v ⬝ᵥ complexMatrix U *ᵥ w = ((complexMatrix U)ᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec, mulVec_transpose]
  unfold thetaSeries
  simp only [add_zero]
  rw [← (transposeMulVecEquiv U hU).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * (intVector m ⬝ᵥ τ *ᵥ intVector m) +
      2 * Real.pi * I * (intVector m ⬝ᵥ z)))]
  congr 1
  ext n
  simp only [transposeMulVecEquiv, Equiv.coe_fn_mk, intVector_transpose_mulVec]
  rw [← mulVec_mulVec, ← mulVec_mulVec, key, key]

theorem thetaNullFactorUnimodularValue_holds : ThetaNullFactorUnimodularValue := by
  intro g U hU _
  have hinv := complexMatrix_mul_inv U hU
  have hmap : (fromBlocks U 0 0 U⁻¹ᵀ).map (Int.cast : ℤ → ℂ) =
      fromBlocks (complexMatrix U) 0 0 (complexMatrix U⁻¹)ᵀ := by
    rw [fromBlocks_map]
    simp [complexMatrix, Matrix.transpose_map]
  have hdenom : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      siegelActionDenom (fromBlocks U 0 0 U⁻¹ᵀ) τ = (complexMatrix U⁻¹)ᵀ := by
    intro τ
    simp [siegelActionDenom, hmap]
  have hdenomInv : ((complexMatrix U⁻¹)ᵀ)⁻¹ = (complexMatrix U)ᵀ := by
    apply inv_eq_right_inv
    rw [← transpose_mul, hinv, transpose_one]
  refine ⟨(I : ℂ) • 1, ⟨?_, ?_⟩, 1, ?_, ?_⟩
  · simp [Matrix.IsSymm]
  · have : ((I : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this]
    exact PosDef.one
  · intro z
    have haction : siegelAction (fromBlocks U 0 0 U⁻¹ᵀ) ((I : ℂ) • 1) =
        complexMatrix U * ((I : ℂ) • 1) * (complexMatrix U)ᵀ := by
      simp only [siegelAction, hmap, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        add_zero]
      rw [hdenom, hdenomInv]
    rw [haction, hdenom, hdenomInv, transpose_transpose, hmap, toBlocks_fromBlocks₂₁,
      thetaSeries_unimodular U hU]
    simp
  · rw [hdenom, det_transpose, one_pow]
    have h := congrArg Matrix.det hinv
    rw [det_mul, det_one] at h
    simpa [complexMatrix, Int.cast_det] using h.symm

end AbcNumberFields.ThetaHeights
