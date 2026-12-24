/- Reading edition
Specifies auxiliary data at infinite and finite places and for pairs of minors, together
with numerical inequalities and a combined height threshold for assembling them.
-/

import P.ExplicitBounds.A.AuxiliaryRelationsAndNullConditions
import P.ExplicitBounds.A.ArithmeticSolutionComponentBounds

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField ArithmeticCore

section Field
variable {F : Type} [Field F] [NumberField F]

structure InfinitePlaceData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (matrixIndex2 : InfinitePlace F → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (c : InfinitePlace F → Fin N → ℝ) (J : ℝ)
    (num : InfinitePlace F → Fin d)
    (ε : Fin d → 𝓞 F) (θ : 𝓞 F) : Prop where
  inj : Function.Injective num
  zero : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0
  hYHeight : ∀ b i, HeightElimination.logHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J
  epsilonHeightLe : ∀ ρ, HeightElimination.logHouse (ε ρ) ≤ (2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)) * J
  hThetaHeight : HeightElimination.logHouse θ ≤ 2 * importedKappa11 N q d t * J
  hEpsCombHeight : ∀ w i b, HeightElimination.logHouse (ε (num w) * ∑ j, B (matrixIndex2 w) i j * y b j) ≤
    (2 * importedKappa11 N q d t + c w i + 1 / (2 * weightDenominator N q d t)) * J
  hEpsThetaHeight : ∀ w, HeightElimination.logHouse (ε (num w) * θ) ≤ (3 * importedKappa11 N q d t - infinitePlaceWeightSum q t
      (c w) + 1 / (2 * weightDenominator N q d t)) * J
  scaledThetaHeightLe : HeightElimination.logHouse ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) ≤
    ((2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)) * weightDenominator N q d t + 2 * importedKappa11 N q d t) * J
  hPowNeZero : (∑ ρ, ε ρ) ^ weightDenominator N q d t * θ ≠ 0
  coefficientBound3 : ((d : ℝ) * (2 * importedKappa11 N q d t * weightDenominator N q d t + importedKappa11 N q d t) -
      importedKappa9 N q t * ∑ w : InfinitePlace F, ∑ i, (w.mult : ℝ) * c w i - d * N * importedKappa8 N q - d) * J ≤
    Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) : ℝ)|

structure FinitePlaceData (N q d t : ℕ) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (T : Finset (FinitePlace F))
    (a : FinitePlace F → Fin N → ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ)
    (u : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F)
    (A : Fin q → 𝓞 F) (M : ℤ) : Prop where
  hMNeZero : M ≠ 0
  hMHeight2 : ArithmeticCore.integerLogHeight M ≤ o
  uNeZero : ∀ g, u g ≠ 0
  hScaledEq3 : ∀ f i b, (M : 𝓞 F) ^ substitutionPower N q t * ∑ j, B f i j * y b j = u (f, i) ^ substitutionPower N q t * y' (f, i, b)
  sumProdEqPower : ∑ f, A f * ∏ f' ∈ Finset.univ.erase f, ∏ i, u (f', i) ^ complementProductExponent N q t = (M : 𝓞 F) ^ scalarExponent N q t
  huHeight : ∀ g, HeightElimination.logHouse (u g) ≤ (8 * (d : ℝ) * N + 8) * J
  yPrimeHeightLe : ∀ x, HeightElimination.logHouse (y' x) ≤ defaultVariableWeight N q d t * J
  hAHeight : ∀ g, HeightElimination.logHouse (A g) ≤ defaultVariableWeight N q d t * J
  auxiliary_structure_of_components : importedKappa9 N q t * finiteExponentExcessSum T a - importedKappa9 N q t *
      d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * importedKappa8
      N q * J ≤
    ∑ g, (complementProductExponent N q t : ℝ) * Real.log |(Algebra.norm ℤ (u g) : ℝ)|

structure MinorPairData (N q d t u : ℕ) (y : Fin (N - 1) → Fin N → 𝓞 F) (o J : ℝ) (j₁ j₂ : Fin N)
    (shiftCoeff2 : ℕ)
    (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ) : Prop where
  hIndexNe4 : j₁ ≠ j₂
  hShiftLe3 : shiftCoeff2 ≤ d
  hM0NeZero : M₀ ≠ 0
  mZeroHeightLe : ArithmeticCore.integerLogHeight M₀ ≤ o
  hFirstEq3 : (M₀ : 𝓞 F) * signedMaximalMinor y j₁ = g * a
  hCombEq : (M₀ : 𝓞 F) * (signedMaximalMinor y j₂ + (shiftCoeff2 : 𝓞 F) * signedMaximalMinor y j₁) = g * cc
  bezoutIdentity : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)
  hgNeZero2 : g ≠ 0
  ccNeZero : cc ≠ 0
  h_pos : 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h'
  h_le : h' ≤ N
  haHeight : HeightElimination.logHouse a ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  ccHeightLe : HeightElimination.logHouse cc ≤ (1 + 1 / (4 * (d : ℝ))) * h' * J
  hgHeight : HeightElimination.logHouse g ≤ N * J
  sZeroHeightLe : HeightElimination.logHouse s₀ ≤ defaultVariableWeight N q d t * J
  tZeroHeightLe : HeightElimination.logHouse t₀ ≤ defaultVariableWeight N q d t * J
  norm : ((d : ℝ) - 1 / 4) * h' * J ≤ Real.log |(Algebra.norm ℤ cc : ℝ)|
end Field

def InfinitePlaceDataExistence (parameterBound2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (matrixIndex2 : InfinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (c : InfinitePlace F → Fin N → ℝ) (J : ℝ), (∀ w i, c w i ≤ 1) →
      (∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) →
    (∀ w i b, w (blockMatrixRow B (matrixIndex2 w) i fun j => ((y b j : 𝓞 F) : F)) ≤ Real.exp (c w i * J)) →
    (parameterBound2 N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J →
    ∃ (num : InfinitePlace F → Fin d) (ε : Fin d → 𝓞 F) (θ : 𝓞 F),
        InfinitePlaceData N q d t B matrixIndex2 y c J num ε θ

def FinitePlaceDataExistence (cN : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)), (∀ f, (B f).det ≠ 0) →
  ∀ (T : Finset (FinitePlace F)) (hSmulFixed5 : FinitePlace F → Fin q) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ (a : FinitePlace F → Fin N → ℕ) (J : ℝ),
    (∀ f i, ∃ b, blockMatrixRow B f i (fun j => ((y b j : 𝓞 F) : F)) ≠ 0) →
    (∀ v ∈ T, 2 ≤ ∑ i, a v i) →
    (∀ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J) →
    finiteExponentSum T a ≤ 6 * (d : ℝ) * N * J →
    (∀ v ∈ T, ∀ i b, v (blockMatrixRow B (hSmulFixed5 v) i fun j => ((y b j : 𝓞 F) : F)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a v i)⁻¹) →
    (∀ b i, HeightElimination.logHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) →
    (cN N q d t u : ℝ) * matrixDiscriminantHeight B ≤ J →
    (substitutionScale N q t : ℝ) * Real.log (placesNormProduct T) ≤ J →
    ∃ (upperUnit : Fin q × Fin N → 𝓞 F) (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F)
      (A : Fin q → 𝓞 F) (M : ℤ),
      FinitePlaceData N q d t B T a y ((cN N q d t u : ℝ) * matrixDiscriminantHeight B) J upperUnit y' A M

def MinorPairDataExistence (growthBound3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (y : Fin (N - 1) → Fin N → 𝓞 F),
    LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F)) →
  ∀ J : ℝ, (∀ b i, HeightElimination.logHouse (y b i) ≤ (1 + 1 / (8 * (N : ℝ))) * J) → (growthBound3 N q d t u :
      ℝ) * matrixDiscriminantHeight B ≤ J →
  ∀ ξ : Fin N → F, ξ ≠ 0 → (∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      J / ((u : ℝ) + 1) < absoluteLogProjectiveHeight ξ →
    ∃ (j₁ j₂ : Fin N) (shiftCoeff2 : ℕ) (M₀ : ℤ) (a cc g s₀ t₀ : 𝓞 F) (h' : ℝ),
      MinorPairData N q d t u y ((growthBound3 N q d t u : ℝ) * matrixDiscriminantHeight B) J j₁ j₂ shiftCoeff2 M₀ a cc g s₀ t₀ h'

def InitialExponentInequality : Prop :=
  ∀ (N q d t u : ℕ) (S E psiCoeff radius6 x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J →
    S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)) →
    ((d : ℝ) * (2 * importedKappa11 N q d t * weightDenominator N q d t + importedKappa11 N q d t) - importedKappa9 N q t *
        S - d * N * importedKappa8 N
        q - d) * J ≤ psiCoeff →
    importedKappa9 N q t * E - importedKappa9 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * importedKappa8 N q * J ≤ radius6 →
    psiCoeff + radius6 ≤ x →
    0 ≤ nullWeightThreshold N q d t u 0 0 ∧ nullWeightThreshold N q d t u 0 0 + 1 / (complexityBound N q d t u :
        ℝ) ≤ nullExponent N q d t u 0 * (x / J)

def PositiveIndexExponentInequality : Prop :=
  ∀ (N q d t u : ℕ) (h' x J : ℝ), 2 ≤ N → 1 ≤ d → 0 < J → 1 < ((u : ℝ) + 1) * ((N : ℝ) - 1) * h' →
      h' ≤ N →
    ((d : ℝ) - 1 / 4) * h' * J ≤ x →
    ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ nullWeightThreshold N q d t u h' j ∧ nullWeightThreshold N q d t u h' j + 1 / (complexityBound N q d t u : ℝ) ≤
          nullExponent N q d t u j * (x / J)

def combinedHeightThreshold (parameterBound2 cN growthBound3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (scalarExponent N q t + substitutionPower N q t + weightDenominator N q d t * d + d + 4) * (parameterBound2 N q d t u +
      cN N q d t u + growthBound3 N q d t u + 1)

def ArithmeticDataAssembly : Prop :=
  ∀ parameterBound2 cN growthBound3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ, InfinitePlaceDataExistence parameterBound2 →
      FinitePlaceDataExistence cN → MinorPairDataExistence growthBound3 → InitialExponentInequality →
      PositiveIndexExponentInequality →
    NormAndPlaceLowerBounds → IntegralSolutionExistence (combinedHeightThreshold parameterBound2 cN growthBound3)

def infinitePlaceHeightThreshold (N q d t _ : ℕ) : ℕ := 8 * (N + 1) * (weightDenominator N q d t + 1) * importedKappa24 N d

def importedKappa26 (N q d t _u : ℕ) : ℕ :=
  importedKappa3 d * (2 + typeCount N q t * d + (d + 2) * scalarExponent N q t * typeCount N q t + scalarExponent N q t * typeCount N
      q t * d +
    typeCount N q t + substitutionPower N q t * typeCount N q t * d + substitutionPower N q t * d) + N + 1

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
