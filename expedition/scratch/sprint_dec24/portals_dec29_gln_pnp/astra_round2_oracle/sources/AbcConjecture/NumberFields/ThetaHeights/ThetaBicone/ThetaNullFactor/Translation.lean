module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullFactorLevelTwo

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma translation_map (B : Matrix (Fin g) (Fin g) ℤ) :
    (fromBlocks 1 (2 • B) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map
        (Int.cast : ℤ → ℂ) =
      fromBlocks 1 (2 • B.map (Int.cast : ℤ → ℂ)) 0 1 := by
  rw [fromBlocks_map]
  congr 1
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one
  · ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, nsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    rfl
  · exact (Matrix.map_zero _ Int.cast_zero).trans rfl
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma translation_denom (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegelActionDenom (fromBlocks 1 (2 • B) 0 1) τ = 1 := by
  rw [siegelActionDenom, translation_map, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, zero_mul,
    zero_add]

private lemma translation_action (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    siegelAction (fromBlocks 1 (2 • B) 0 1) τ = τ + 2 • B.map (Int.cast : ℤ → ℂ) := by
  rw [siegelAction, translation_denom, translation_map]
  simp

private lemma dotProduct_mulVec_intVector (B : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    intVector n ⬝ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ intVector n = ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
  simp only [intVector, dotProduct, mulVec, map_apply]
  push_cast
  rfl

private lemma thetaSeries_add_two_smul (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    thetaSeries (τ + 2 • B.map (Int.cast : ℤ → ℂ)) 0 0 z = thetaSeries τ 0 0 z := by
  unfold thetaSeries
  refine tsum_congr fun n => ?_
  simp only [add_zero]
  have hsplit : intVector n ⬝ᵥ (τ + 2 • B.map (Int.cast : ℤ → ℂ)) *ᵥ intVector n =
      intVector n ⬝ᵥ τ *ᵥ intVector n + 2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      dotProduct_mulVec_intVector, nsmul_eq_mul]
    push_cast
    ring
  have hone : exp (Real.pi * I * (2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ))) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n ⬝ᵥ B *ᵥ n, by ring⟩
  rw [hsplit, mul_add, add_right_comm, Complex.exp_add _ (Real.pi * I * _), hone, mul_one]

private lemma siegel_I_smul_one : Siegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(isSymm_one).smul I, ?_⟩
  have : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [this]
  exact PosDef.one

theorem thetaNullFactorTranslationValue_holds : ThetaNullFactorTranslationValue := by
  intro g B _
  refine ⟨I • 1, siegel_I_smul_one, 1, ?_, ?_⟩
  · intro z
    rw [translation_action, translation_denom, translation_map, thetaSeries_add_two_smul]
    simp
  · rw [translation_denom]
    simp

end AbcNumberFields.ThetaHeights
