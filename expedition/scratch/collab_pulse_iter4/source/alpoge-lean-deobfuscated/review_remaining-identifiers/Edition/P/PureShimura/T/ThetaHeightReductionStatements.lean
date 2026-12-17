/- Reading edition
Packages the intermediate statements of the theta height argument, including normalized
theta monomial sums, local Zariski density, prime divisors of polynomial values, and
reductions assembling them into a uniform height bound.
-/

import P.PureShimura.Z.ZilberPinkReductionInputs

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H
open Matrix Complex MvPolynomial PureShimura2.Datum2 NumberField
abbrev ComplexSubfield := IntermediateField ℚ ℂ
variable (D : Datum2) {κ : Type} [Fintype κ]

def thetaMonomialSum (θ : Vec2 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) (y : Vec2 D.n ℝ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖
def modularAction (α : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) : Vec2 D.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def HasBoundedDenominator (q : ℕ) (α : SquareMatrix D.n ℚ) : Prop := D.EquivariantBasisChanges D α ∧ ∀ i j, (α i j).den ∣ q

def WeightedTensor (S : Scheme2) : Prop := ∀ D : Datum2, ∃ (k : ℕ) (B₀ : Frame2 D.L D.y₀), 0 < k ∧ IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀ ∧ ∀ γ ∈ D.level2 3, ∀ y ∈ D.X,
  ∀ g : SquareMatrix (complexDimension2 D.L D.y₀) ℂ, γ.1.map (Int.cast : ℤ → ℂ) * (D.e2 (D.co D.y₀ y) * of B₀) =
    D.e2 (D.co D.y₀ (act2 γ y)) * of B₀ * g → (S.C D).θ 3 (act2 γ y) = g.det ^ k • (S.C D).θ 3 y
def PowerGrowthBound : Prop := ∀ (D : Datum2) (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ m : ℕ,
  ∃ (q : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ ∀ y ∈ D.X, ∃ α, HasBoundedDenominator D q α ∧ c * thetaMonomialSum D θ 𝒯 y ≤ thetaMonomialSum D θ 𝒯 (modularAction D α y) ^ m
def LocalZariskiDensityOfBlocks : Prop := ForAllThetaBases fun D _ _ _ θ => ∀ W, Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W → ∃ U y, ∃ B ⊆ W, y ∈ B ∧ D.IsMinimalLie U y ∧
  B ⊆ D.subspaceSlice U y ∧ (∀ f ∈ Siegel2.F.coordForm θ, (∀ x ∈ B, f x = 0) → ∀ x ∈ W, f x = 0) ∧ ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.subspaceSlice U y, eval (D.co D.y₀ x) P = 0

def LargePrimeDividesPolyValue : Prop := ∀ f : Polynomial ℤ, f.Monic → 0 < f.natDegree → (f.map (Int.castRingHom ℚ)).Separable → ∃ c : ℕ,
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l : ℕ) (a : ℤ), l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧
    |a| ≤ Z ^ c ∧ f.eval a ≠ 0 ∧ (l : ℤ) ∣ f.eval a
def DerivativeIdealCriterion : Prop := ∀ (σ A : Type) [Fintype σ] [DecidableEq σ] [CommRing A] (T : σ → A) (d : σ → Derivation ℤ A A) (𝔞 : Ideal A)
  (P : MvPolynomial σ ℤ) (ν : σ →₀ ℕ), (∀ i j, d i (T j) = if i = j then 1 else 0) → (∀ i, ∀ a ∈ 𝔞, d i a ∈ 𝔞) →
  aeval T P ∈ 𝔞 → ν.degree = P.totalDegree → (((∏ i, (ν i).factorial : ℕ) * P.coeff ν : ℤ) : A) ∈ 𝔞
def PigeonholeBound : Prop := ∀ (h : ℕ → ℝ) (H a b C : ℝ) (i J : ℕ), 0 < J → 0 ≤ C → -a ≤ h 0 → h (J * i) ≤ b →
  (∀ j < J, H ≤ C * (h ((j + 1) * i) - h (j * i))) → H ≤ C * (a + b) / J

variable {D} (C : D.ThetaFamilyData)
def BlockStatementFamily (S : Scheme2) : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (SquareMatrix D.n ℚ)),
  l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ (∀ α ∈ 𝒜, HasBoundedDenominator D q α ∧ ∀ γ ∈ D.level2 3, α * γ.1.map Int.cast ∈ 𝒜) ∧
  (∀ γ ∈ D.level2 3, (∀ α ∈ 𝒜, ∃ δ ∈ D.level2 3, α * γ.1.map Int.cast = δ.1.map Int.cast * α) → sameValueAt l γ.1 1) ∧
  ∀ y ∈ D.X, ∀ i, ∃ (w : Fin ((S.C D).r 3) → ℕ) (e : ℕ) (P : Fin (e + 1) → MvPolynomial (Fin ((S.C D).r 3)) ℤ),
    (∀ j, w j ≤ Z ^ c) ∧ e ≤ Z ^ c ∧ (∀ j, (P j).IsHomogeneous (Z ^ c) ∧ ∀ ν, |(P j).coeff ν| ≤ 2 ^ Z ^ c) ∧
    aeval ((S.C D).θ 3 y) (P (Fin.last e)) ≠ 0 ∧ ∀ α ∈ 𝒜, ∀ x ∈ D.X, ∑ j : Fin (e + 1), aeval ((S.C D).θ 3 x) (P j) *
      (S.C D).θ 3 (modularAction D α x) i ^ (j : ℕ) * (∑ a, w a * (S.C D).θ 3 (modularAction D α x) a) ^ (e - j) = 0
def errorSubspace (y : Vec2 D.n ℝ) (O : ValuationSubring ℂ) : Prop := ∃ c₀, (∀ i, C.θ 3 y i / C.θ 3 y c₀ ∈ O) ∧ C.θ 3 y c₀ ≠ 0 ∧
  ∀ T ∈ C.𝒯 3, O.valuation (∏ i ∈ T, C.θ 3 y i / C.θ 3 y c₀) < 1
def BadPrimesBound (k : ComplexSubfield) [NumberField k] (y : Vec2 D.n ℝ) (R : ℝ) : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧
  ((p : ℤ) ∣ discr k ∨ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ errorSubspace C y O)) → ∑ p ∈ s, Real.log p ≤ R
def GeneralPosition2 (k : ComplexSubfield) (y : Vec2 D.n ℝ) : Prop := C.Support2 k y ∧ ∀ k', C.Support2 k' y → k ≤ k'
def ThetaRatioHeightBound (S : Scheme2) : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y (k : ComplexSubfield) [NumberField k] (R : ℝ), (S.C D).Support2 k y → BadPrimesBound (S.C D) k y R →
  (S.C D).HasIntegralHeightBound k y ((Module.finrank ℚ k + 2) ^ c * (R + 1))
def PrimeSumHeightBound2 (S : Scheme2) : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y (k : ComplexSubfield) [NumberField k] (N : ℕ) (η A : ℝ), GeneralPosition2 (S.C D) k y → D.KernelTestBounds y N →
  (S.C D).HasIntegralHeightBound k y η → Module.finrank ℚ k + Real.log (3 * N) + 2 ≤ A → BadPrimesBound (S.C D) k y (η / A + A ^ c) ∨
    ∃ (U : RationalSubspace D.n) (X : ℕ), U ≠ ⊥ ∧ D.IsMinimalLie U y ∧ U ≤ D.partner y ∧ D.PrimePowerOrbitLocalSpec U X ∧ (X : ℝ) ≤ A ^ c
def mainImplication : Prop := AdaptedPolynomialBasis → UniformGenusBound → CharacterizationStatement → GaloisTransportOfHomomorphisms → LocalZariskiDensityOfBlocks → LargePrimeDividesPolyValue → ∀ S, WeightedTensor S → BlockStatementFamily S
def HeightFromDiscriminant : Prop := AdaptedPolynomialBasis → UniformGenusBound → CharacterizationStatement → ThetaAlgebraicityFromTorsion → GaloisTransportOfHomomorphisms → LocalZariskiDensityOfBlocks → PowerGrowthBound → DerivativeIdealCriterion → PigeonholeBound → ∀ S, WeightedTensor S → ThetaRatioHeightBound S
def MainStepReduction2 : Prop := AdaptedPolynomialBasis → UniformGenusBound → QuadraticProjectionBound → CharacterizationStatement → PrimeFiltrationFamily → LocalZariskiDensityOfBlocks → GaloisTransportOfHomomorphisms → GaloisTransportOfLieDomains → DerivativeIdealCriterion → ∀ S, BlockStatementFamily S → uniformKernelLevelBound S → PrimeSumHeightBound2 S
def FinalTheoremReduction : Prop := ∀ S, ThetaRatioHeightBound S → PrimeSumHeightBound2 S → uniformHeightOrSubspace S
end PureShimura2.H
