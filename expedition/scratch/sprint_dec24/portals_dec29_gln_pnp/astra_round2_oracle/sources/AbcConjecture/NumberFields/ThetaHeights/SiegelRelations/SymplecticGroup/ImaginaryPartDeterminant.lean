module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.SiegelBound

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

private lemma symplectic_block_relations {g : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 hγ)
  simp only [Matrix.map_mul, transpose_map, Matrix.map_J] at h
  rw [← fromBlocks_toBlocks (γ.map (Int.castRingHom ℂ)), Matrix.J, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h11, h12, h21, h22⟩ := fromBlocks_inj.1 h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero] at h11 h12 h21 h22
  have e11 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₁ = γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) := rfl
  have e12 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₂ = γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := rfl
  have e21 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₁ = γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := rfl
  have e22 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₂ = γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := rfl
  simp only [e11, e12, e21, e22] at h11 h12 h21 h22
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← neg_eq_zero, ← h11]
    noncomm_ring
  · rw [← sub_eq_zero, ← neg_eq_zero, ← h22]
    noncomm_ring
  · have h12' := congrArg Neg.neg h12
    rw [neg_neg] at h12'
    rw [← h12']
    noncomm_ring
  · rw [← h21]
    noncomm_ring

private lemma numerator_denominator_relation {g : ℕ} {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (hDA : Dᵀ * A - Bᵀ * C = 1) (W Z : Matrix (Fin g) (Fin g) ℂ) :
    (A * W + B)ᵀ * (C * Z + D) - (C * W + D)ᵀ * (A * Z + B) = Wᵀ - Z := by
  simp only [transpose_add, transpose_mul]
  calc _ = Wᵀ * (Aᵀ * C - Cᵀ * A) * Z + Wᵀ * (Aᵀ * D - Cᵀ * B) - (Dᵀ * A - Bᵀ * C) * Z +
        (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    _ = Wᵀ - Z := by rw [hAC, hBD, hAD, hDA]; noncomm_ring

private lemma sub_map_conj {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℂ) :
    Y - Y.map (starRingEnd ℂ) = (2 * I) • (Y.map Complex.im).map Complex.ofRealHom := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.sub_conj]
  push_cast
  ring

private lemma denominator_map_conj {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (symplecticDenominator γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [symplecticDenominator, Matrix.mul_apply, map_sum]

private lemma numerator_map_conj {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (symplecticNumerator γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [symplecticNumerator, Matrix.mul_apply, map_sum]

theorem imagDetTransform_holds : ImagDetTransform := by
  intro g γ hγ τ hτ
  obtain ⟨hAC, hBD, hAD, hDA⟩ := symplectic_block_relations hγ
  by_cases hdet : (symplecticDenominator γ τ).det = 0
  · rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · rw [det_isEmpty] at hdet
      exact absurd hdet one_ne_zero
    · have hinv : (symplecticDenominator γ τ)⁻¹ = 0 :=
        nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact hdet)
      rw [symplecticAction, hinv, Matrix.mul_zero, hdet]
      simp
  · have hu : IsUnit (symplecticDenominator γ τ).det := isUnit_iff_ne_zero.2 hdet
    have hτs : τᵀ = τ := hτ.1
    have hτbs : (τ.map (starRingEnd ℂ))ᵀ = τ.map (starRingEnd ℂ) := by
      rw [← transpose_map, hτs]
    have h1 := numerator_denominator_relation hAC hBD hAD hDA (τ.map (starRingEnd ℂ)) τ
    have h2 := numerator_denominator_relation hAC hBD hAD hDA (τ.map (starRingEnd ℂ))
      (τ.map (starRingEnd ℂ))
    rw [hτbs, sub_self, sub_eq_zero, ← numerator_map_conj, ← denominator_map_conj] at h2
    rw [hτbs, ← numerator_map_conj, ← symplecticDenominator, ← symplecticNumerator,
      ← denominator_map_conj] at h1
    have hdetb : ((symplecticDenominator γ τ).map (starRingEnd ℂ)).det =
        starRingEnd ℂ (symplecticDenominator γ τ).det :=
      (RingHom.map_det (starRingEnd ℂ) _).symm
    have hub : IsUnit ((symplecticDenominator γ τ).map (starRingEnd ℂ)).det := by
      rw [hdetb, isUnit_iff_ne_zero, map_ne_zero]
      exact hdet
    have hXM : symplecticAction γ τ * symplecticDenominator γ τ = symplecticNumerator γ τ :=
      nonsing_inv_mul_cancel_right _ _ hu
    have hXb : (symplecticAction γ τ).map (starRingEnd ℂ) =
        (symplecticNumerator γ τ).map (starRingEnd ℂ) *
          ((symplecticDenominator γ τ).map (starRingEnd ℂ))⁻¹ := by
      rw [← hXM, Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ hub]
    have key : ((symplecticDenominator γ τ).map (starRingEnd ℂ))ᵀ *
        (symplecticAction γ τ - (symplecticAction γ τ).map (starRingEnd ℂ)) *
          symplecticDenominator γ τ = τ - τ.map (starRingEnd ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (symplecticAction γ τ), hXM, hXb,
        ← Matrix.mul_assoc, ← h2, mul_nonsing_inv_cancel_right _ _ hub, ← neg_sub, h1, neg_sub]
    have hd := congrArg Matrix.det key
    have hreal : ∀ Y : Matrix (Fin g) (Fin g) ℝ,
        (Y.map Complex.ofRealHom).det = ((Y.det : ℝ) : ℂ) := fun Y => (RingHom.map_det _ Y).symm
    rw [det_mul, det_mul, det_transpose, sub_map_conj, sub_map_conj, det_smul, det_smul, hdetb,
      hreal, hreal] at hd
    have h2I : (2 * I) ^ Fintype.card (Fin g) ≠ 0 := pow_ne_zero _ (by simp)
    have h3 : ((‖(symplecticDenominator γ τ).det‖ ^ 2 *
        ((symplecticAction γ τ).map Complex.im).det : ℝ) : ℂ) = ((τ.map Complex.im).det : ℝ) := by
      apply mul_left_cancel₀ h2I
      rw [← hd]
      push_cast
      rw [← Complex.mul_conj']
      ring
    have hn : ‖(symplecticDenominator γ τ).det‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hdet)
    rw [eq_div_iff hn, ← Complex.ofReal_injective h3]
    ring
