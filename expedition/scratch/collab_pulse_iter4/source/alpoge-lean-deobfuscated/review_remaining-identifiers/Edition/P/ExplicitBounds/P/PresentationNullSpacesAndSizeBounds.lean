/- Reading edition
Defines null submodules associated with Witt evaluations of presentation equations and
formulates common bounds on variable counts, equation counts, parameters, and polynomial
degrees.
-/

import P.ExplicitBounds.P.PolynomialPresentationBounds
import P.Arithmetic.H.HeightBoundEliminationSetup

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial _root_.NumberField ArithmeticCore

def presentationNull (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (m k : ℕ)
    (ρ : PresentationEquation N q d → MvPolynomial (PresentationVariable N q d) R)
    (τ : PresentationVariable N q d → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        PresentationVariable N q d × Fin d => m) :=
  null (ι := PresentationVariable N q d × Fin d) (κ := PresentationEquation N q d × Fin d) (φ :=
      Unit) p (PrimeCoordinates.PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => wittVariables p (fun _ : PresentationVariable N q d × Fin d => m) (PrimeCoordinates.PrimeFieldClosure p)
          (l, x.2)) (ρ x.1))
    (fun x => τ x.1) γ
    (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (distinguishedVariable j, i))) ^ g j)

section Field
variable {F : Type} [Field F] [NumberField F]

def normProduct2 {N q d : ℕ} (z : PresentationVariable N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z PresentationVariable.energy) * Algebra.norm ℤ (z PresentationVariable.g) * Algebra.norm ℤ
      (z PresentationVariable.fifthSingleton) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

end Field

def PresentationSizeBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (PresentationVariable N q d) ≤ auxiliaryBound N q d t u ∧ Fintype.card (PresentationEquation N q d) ≤
        auxiliaryBound N q d t u ∧
    d + 1 ≤ auxiliaryBound N q d t u ∧ presentationQuadraticDegree N q t + 1 ≤ auxiliaryBound N q d t u ∧ (∀ j ≤ d,
        presentationExponentSequence N q d t u j ≤ auxiliaryBound N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q)
      (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (x : PresentationEquation N q d),
      (presentationPolynomial R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (presentationEnergyExponent N q d t) (shiftDifferenceBound N q t)
          (scaledShiftBound N q t) x).totalDegree ≤ auxiliaryBound N q d t u

end ArithBounds.SubspaceTheorem2
