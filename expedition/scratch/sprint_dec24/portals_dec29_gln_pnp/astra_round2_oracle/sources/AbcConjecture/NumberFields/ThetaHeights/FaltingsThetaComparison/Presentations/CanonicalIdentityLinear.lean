module

public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ThetaJet

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

def CanonicalIdentityLinear (g M : ℕ) : Prop :=
  0 < M → ∀ (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M),
    ∃ (ι : Type) (ℓ : ι → (MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ ×
        MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) →ₗ[ℂ] ℂ),
      (∀ i m, ℓ i (monomial m 1, 0) ∈ levelCyclotomicField M ∧
        ℓ i (0, monomial m 1) ∈ levelCyclotomicField M) ∧
      ∀ A B, IsCanonicalIdentity M I b A B ↔ ∀ i, ℓ i (A, B) = 0

def CanonicalIdentityLinearOf : Prop :=
  ∀ g M : ℕ, JetFourierExpansion g M → JetFourierLattice g M → FourierUniquenessSiegel g →
    CanonicalIdentityLinear g M

end AbcNumberFields.ThetaHeights
