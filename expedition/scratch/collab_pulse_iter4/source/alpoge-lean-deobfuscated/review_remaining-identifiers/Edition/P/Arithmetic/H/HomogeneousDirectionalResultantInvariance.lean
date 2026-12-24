/- Reading edition
States that the directional resultant of two homogeneous polynomials of equal degree is
invariant along the chosen direction and under their common translation symmetries.
-/

module
public import P.Arithmetic.F.FormalTaylorFlowsAndDirectionalResultants
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves

def ShearResultantTranslation : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  H₁.IsHomogeneous n → H₂.IsHomogeneous n →
    (∀ c : k, IsTranslationInvariant (directionalResultant n v H₁ H₂) (c • v)) ∧
      ∀ w : Fin g → k, IsTranslationInvariant H₁ w → IsTranslationInvariant H₂ w →
        IsTranslationInvariant (directionalResultant n v H₁ H₂) w

end ArithmeticCore.HankelDeterminantsAndCurves
