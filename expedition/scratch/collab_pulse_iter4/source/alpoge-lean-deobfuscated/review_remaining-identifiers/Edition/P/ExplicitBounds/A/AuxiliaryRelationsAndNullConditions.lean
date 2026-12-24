/- Reading edition
Defines the auxiliary polynomial relations, their Witt null spaces, and conditions
governing integral solutions, coefficient heights, variable weights and total degrees.
-/

import P.ExplicitBounds.A.AuxiliaryPolynomialWeightParameters
import P.ExplicitBounds.O.OrthogonalVectorHeightReductions
import P.ExplicitBounds.A.ArithmeticRelationAndNullSpaceData

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial _root_.NumberField ArithmeticCore

def auxiliaryRelations (N q d t : ℕ) (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) : PresentationEquation N q d → MvPolynomial (PresentationVariable N q d) R :=
  presentationEquationPolynomial R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (weightDenominator N q d t) (complementProductExponent N q t)
      (scalarExponent N q t) (substitutionPower N q t)

def auxiliaryNullSpace (p : ℕ) [Fact p.Prime] (N q d : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (m k : ℕ)
    (ρ : PresentationEquation N q d → MvPolynomial (PresentationVariable N q d) R) (τ : PresentationVariable N q d →
        ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        PresentationVariable N q d × Fin d => m) :=
  null (ι := PresentationVariable N q d × Fin d) (κ := PresentationEquation N q d × Fin d) (φ :=
      Unit) p (PrimeCoordinates.PrimeFieldClosure p) m k
    (fun x => eval₂ ((WittVector.map C).comp (σ x.2))
      (fun l => wittVariables p (fun _ : PresentationVariable N q d × Fin d => m) (PrimeCoordinates.PrimeFieldClosure p)
          (l, x.2)) (ρ x.1))
          (fun x => τ x.1) γ
    (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (X (distinguishedVariable j, i))) ^ g j)

def AuxiliaryNullMembership : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
  ∀ (p : ℕ) [Fact p.Prime], complexityBound N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    shiftCoeff2 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ ex : Fin d → ℕ,
    wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p)
            (∏ i, X (PresentationVariable.energy, i) ^ initialExponent N q d t * X (PresentationVariable.g,
                i) ^ stageIncrement N q d t * X (PresentationVariable.fifthSingleton, i) ^ ex i) ∈
      auxiliaryNullSpace p N q d σ (wittOrder N q t + 1) (complexityBound N q d t u)
        (auxiliaryRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂) (variableWeight N q d t c h')
            (nullWeightThreshold N q d t u h')
            (nullExponent N q d t u) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]

def normProduct {N q d : ℕ} (z : PresentationVariable N q d → 𝓞 F) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (M M₀ : ℤ) : ℤ :=
  Algebra.norm ℤ (z PresentationVariable.energy) * Algebra.norm ℤ (z PresentationVariable.g) * Algebra.norm ℤ
      (z PresentationVariable.fifthSingleton) * M * M₀ *
    ∏ f, Algebra.norm ℤ (B f).det

structure IntegralSolutionBounds (N q d t u : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (matrixIndex : Fin d → Fin q)
    (M M₀ : ℤ)
    (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' o J : ℝ) (z : PresentationVariable N q d → 𝓞 F) : Prop where
  rel : ∀ x, eval z (auxiliaryRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x) = 0
  coeff : ∀ x a, HeightElimination.logHouse ((auxiliaryRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x).coeff a) ≤ o
  size : ∀ l, HeightElimination.logHouse (z l) ≤ variableWeight N q d t c h' l * J
  weight : ∀ l, variableWeight N q d t c h' l ≤ complexityBound N q d t u
  hbHeight : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1
  hb : 0 ≤ h'
  hShiftLe3 : shiftCoeff2 ≤ d
  hIndexNe4 : j₁ ≠ j₂
  sum_product_of_injective_placement : ∀ j ≤ d, ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z
      (distinguishedVariable j))) ≤ (complexityBound N q d t u : ℝ) * J ∧ 0 ≤
          nullWeightThreshold N q d t u h' j ∧
    nullWeightThreshold N q d t u h' j + 1 / (complexityBound N q d t u : ℝ) ≤
        nullExponent N q d t u j * (ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z (distinguishedVariable j))) / J)
  ne : normProduct z B M M₀ ≠ 0
  small : ArithmeticCore.integerLogHeight (normProduct z B M M₀) ≤ (complexityBound N q d t u : ℝ) * J
end Field

def IntegralSolutionExistence (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (matrixIndex2 : InfinitePlace F → Fin q) (hSmulFixed5 : FinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F), LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ w i, c w i ≤ 1) → (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ f i, ∃ b, blockMatrixRow B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finiteExponentSum T a ≤ 6 * (d : ℝ) * N * J →
    (∀ w i b, w (blockMatrixRow B (matrixIndex2 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (∀ v ∈ T, ∀ i b, v (blockMatrixRow B (hSmulFixed5 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∑ w : InfinitePlace F, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finiteExponentExcessSum T a ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) →
    (cF N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J →
    (substitutionScale N q t : ℝ) * Real.log (placesNormProduct T) ≤ J →
    ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
        J / ((u : ℝ) + 1) < absoluteLogProjectiveHeight ξ →
    ∃ (z : PresentationVariable N q d → 𝓞 F) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
      (c' : Fin d → Fin N → ℝ) (h' : ℝ), IntegralSolutionBounds N q d t u B matrixIndex M M₀ shiftCoeff2 j₁ j₂ c' h'
          ((cF N q d t u : ℝ) * matrixDiscriminantHeight B) J z

def AuxiliaryComplexityBounds : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    Fintype.card (PresentationVariable N q d) ≤ complexityBound N q d t u ∧ Fintype.card (PresentationEquation N q d) ≤
        complexityBound N q d t u ∧
    d + 1 ≤ complexityBound N q d t u ∧ wittOrder N q t + 1 ≤ complexityBound N q d t u ∧ (∀ j ≤ d,
        nullExponent N q d t u j ≤ complexityBound N q d t u) ∧
    ∀ (R : Type) [CommRing R] (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ)
        (shiftCoeff2 : ℕ)
      (j₁ j₂ : Fin N) (x : PresentationEquation N q d),
      (auxiliaryRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x).totalDegree ≤ complexityBound N q d t u

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
