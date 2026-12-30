module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.StabilizerOrbits

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial

def OneSheetSmooth : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ), P.IsPrime →
    (∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 →
      ∃ (d : ℕ) (W : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → ι → ℂ) (w₀ : Fin d → ℂ),
        IsOpen W ∧ w₀ ∈ W ∧ Φ w₀ = x ∧ DifferentiableOn ℂ Φ W ∧
        Function.Injective (fderiv ℂ Φ w₀) ∧ Φ '' W ⊆ zeroLocus ℂ P ∧
        ∀ V ∈ nhds w₀, ∃ O ∈ nhds x, zeroLocus ℂ P ∩ O ⊆ Φ '' V) →
    Algebra.Smooth ℂ (Localization.Away (Ideal.Quotient.mk P h))

def ThetaNullConeOneSheet : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    haveI : NeZero M := ⟨hM.ne'⟩
    ∀ s, IsHalfTransversal s → ∀ x ∈ zeroLocus ℂ (nullIdeal g M),
      eval x (nullTransversalProduct M s) ≠ 0 →
        ∃ (d : ℕ) (W : Set (Fin d → ℂ)) (Φ : (Fin d → ℂ) → Characteristic g M → ℂ)
          (w₀ : Fin d → ℂ), IsOpen W ∧ w₀ ∈ W ∧ Φ w₀ = x ∧ DifferentiableOn ℂ Φ W ∧
          Function.Injective (fderiv ℂ Φ w₀) ∧ Φ '' W ⊆ zeroLocus ℂ (nullIdeal g M) ∧
          ∀ V ∈ nhds w₀, ∃ O ∈ nhds x, zeroLocus ℂ (nullIdeal g M) ∩ O ⊆ Φ '' V

def QuarterClassNonzero : Prop :=
  ∀ (g M : ℕ) [NeZero M], 4 ∣ M → ∀ v : (Fin g → Fin 2) × (Fin g → Fin 2),
    ∃ u : (Fin g → Fin 4) × (Fin g → Fin 4), (∀ j, (u.1 j : ℕ) % 2 = v.1 j ∧
      (u.2 j : ℕ) % 2 = v.2 j) ∧ X (quarterCharacteristic M u) ∉ nullIdeal g M

end AbcNumberFields.ThetaHeights
