module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullFactorSquare
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.TransformedThetaSeries
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Transformation.SiegelSymplecticAction
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.LevelTheta.Span
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.ThetaFunctionNonzero

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma half_eq_intVector {u : Fin g → ℤ} (hu : ∀ i, 2 ∣ u i) :
    (fun i => ((u i : ℤ) : ℂ) / 2) = intVector (fun i => u i / 2) := by
  ext i
  obtain ⟨k, hk⟩ := hu i
  simp only [intVector, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma thetaSeries_intVector_intVector (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) : thetaSeries τ (intVector u) (intVector v) z = thetaSeries τ 0 0 z := by
  have h1 := thetaSeries_add_intVector_left τ 0 (intVector v) z u
  have h2 := thetaSeries_add_intVector_right τ 0 0 z v
  rw [zero_add] at h1 h2
  rw [h1, h2, zero_dotProduct, mul_zero, Complex.exp_zero, one_mul]

private lemma two_dvd_toBlocks₂₁ {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CongruentOne 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₂₁ i j := by
  have := h (Sum.inr i) (Sum.inl j)
  simpa [toBlocks₂₁] using this

private lemma two_dvd_toBlocks₁₂ {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CongruentOne 2 γ) (i j : Fin g) : 2 ∣ γ.toBlocks₁₂ i j := by
  have := h (Sum.inl i) (Sum.inr j)
  simpa [toBlocks₁₂] using this

private lemma congruentOne_of_mul {n m : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (h : CongruentOne (n * m) γ) : CongruentOne m γ := fun i j =>
  dvd_trans (by exact_mod_cast Dvd.intro_left n rfl) (h i j)

theorem exists_isThetaNullFactor {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : CongruentOne 2 γ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : ∃ s : ℂ, s ≠ 0 ∧ IsThetaNullFactor γ τ s := by
  obtain ⟨s, hs0, hs⟩ := exists_transformed_thetaSeries_eq_ne_zero symplecticActionSiegel_holds
    levelThetaSpan_holds thetaFunctionNonzero_holds hγ hτ
  have hCD : ∀ i, 2 ∣ (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => (two_dvd_toBlocks₂₁ h2 i k).mul_right _
  have hAB : ∀ i, 2 ∣ (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i := fun i => by
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => by
      simpa [transpose_apply] using (two_dvd_toBlocks₁₂ h2 i k).mul_left (γ.toBlocks₁₁ i k)
  have e1 : (fun i => (((γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i : ℤ) : ℂ) / 2) =
      intVector (fun i => (γ.toBlocks₂₁ * γ.toBlocks₂₂ᵀ) i i / 2) := half_eq_intVector hCD
  have e2 : (fun i => (((γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i : ℤ) : ℂ) / 2) =
      intVector (fun i => (γ.toBlocks₁₁ * γ.toBlocks₁₂ᵀ) i i / 2) := half_eq_intVector hAB
  refine ⟨s, hs0, fun z => ?_⟩
  have hz := hs z
  rw [e1, e2, thetaSeries_intVector_intVector] at hz
  exact hz

theorem thetaNullSquareCongruence_of_factorSquare (hF : ThetaNullFactorSquare) :
    ThetaNullSquareCongruence := by
  intro g
  obtain ⟨K, hK, hF'⟩ := hF g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ z => ?_⟩
  have hK' : CongruentOne K γ := congruentOne_of_mul hcong
  have h2 : CongruentOne 2 γ := congruentOne_of_mul (by rwa [mul_comm] at hcong)
  obtain ⟨s, -, hs⟩ := exists_isThetaNullFactor hγ h2 hτ
  have hsq := hF' γ hγ hK' τ hτ s hs
  set q := z ⬝ᵥ ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (siegelActionDenom γ τ)⁻¹ᵀ) *ᵥ z with hq
  have hθ : thetaSeries (siegelAction γ τ) 0 0 ((siegelActionDenom γ τ)⁻¹ᵀ *ᵥ z) =
      s * thetaSeries τ 0 0 z * exp (Real.pi * I * q) := by
    rw [← hs z, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hexp : exp (2 * Real.pi * I * q) = exp (Real.pi * I * q) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hθ, ← hsq, hexp]
  ring

theorem thetaNullFactorSquareOf_holds : ThetaNullFactorSquareOf := by
  intro hC hV g
  obtain ⟨K, hK, hV'⟩ := hV g
  refine ⟨2 * K, by omega, fun γ hγ hcong τ hτ s hs => ?_⟩
  have hK' : CongruentOne K γ := congruentOne_of_mul hcong
  have h2 : CongruentOne 2 γ := congruentOne_of_mul (by rwa [mul_comm] at hcong)
  obtain ⟨c, hc⟩ := hC g γ hγ h2
  obtain ⟨τ₀, hτ₀, s₀, hs₀, hsq₀⟩ := hV' γ hγ hK'
  have hdet : (siegelActionDenom γ τ₀).det ≠ 0 :=
    (symplecticActionSiegel_holds g γ hγ τ₀ hτ₀).1.ne_zero
  have hc₀ := hc τ₀ hτ₀ s₀ hs₀
  rw [hsq₀] at hc₀
  have hc1 : c = 1 := by
    have h0 : (c - 1) * (siegelActionDenom γ τ₀).det = 0 := by linear_combination -hc₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hdet)
  rw [hc τ hτ s hs, hc1, one_mul]

end AbcNumberFields.ThetaHeights
