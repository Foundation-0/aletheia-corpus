module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix

private theorem symplecticAction_one {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h11 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₂]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]
  have h22 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]
  simp [symplecticAction, symplecticNumerator, symplecticDenominator, h11, h12, h21, h22]

private theorem symplectic_inv_mul {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (((⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))

theorem frameJacobianNonvanishingOf_holds : FrameJacobianNonvanishingOf := by
  intro hact hred hjac htr g
  obtain ⟨c, hc, hτ⟩ := hred g
  obtain ⟨M₁, hM₁⟩ := hjac g c hc
  refine ⟨2 * max M₁ 1, by positivity, ?_⟩
  intro M hM hdvd τ hτs
  have h2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hle : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    have := le_max_left M₁ 1
    omega
  obtain ⟨γ, hγ, hr⟩ := hτ τ hτs
  obtain ⟨-, hs, hcomp⟩ := hact g γ hγ τ hτs
  obtain ⟨f, hf⟩ := hM₁ M hle _ hs hr
  set γ' : symplecticGroup (Fin g) ℤ :=
    (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ with hγ'
  have htrans := htr g M h2 γ'.1 γ'.2 _ hs ⟨f, hf⟩
  rwa [← hcomp γ'.1 γ'.2, hγ', symplectic_inv_mul, symplecticAction_one] at htrans

end AbcNumberFields.ThetaHeights
