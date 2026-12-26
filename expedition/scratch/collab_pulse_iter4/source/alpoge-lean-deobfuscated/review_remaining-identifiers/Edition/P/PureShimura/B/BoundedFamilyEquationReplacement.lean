/- Reading edition
States orbit density on irreducible subvarieties, exponential lower bounds for theta
coordinates, and Galois-compatible bounded families of functions at small primes,
assembling them into replacement statements for every scheme.
-/

import P.PureShimura.T.ThetaHeightReductionStatements
import P.PureShimura.V.ValuativeIntegralityStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H
open Matrix Complex MvPolynomial PureShimura2.Datum2
abbrev countable4 {n : ℕ} (γ : SquareMatrix n ℤ) : SquareMatrix n ℚ := γ.map Int.cast

def OrbitDensityOnSubvarieties : Prop := ForAllThetaBases fun D M _ _ θ => (∀ x ∈ D.X, ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ γ ∈ D.level2 M, eval (D.co D.y₀ (act2 γ x)) P = 0) → ∀ y ∈ D.X, eval (D.co D.y₀ y) P = 0) ∧
  ∀ W, Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W → ∃ (B : Set (Vec2 D.n ℝ)) (h : Vec2 D.n ℝ → ℂ) (U : RationalSubspace D.n), B ⊆ W ∧ h ∈ Siegel2.F.coordForm θ ∧
    (∃ y ∈ W, h y ≠ 0) ∧ (∀ y ∈ W, h y ≠ 0 → y ∈ orbitSet (D.level2 M) B) ∧
    (∀ f f', D.IsHolomorphicAtIdentity f → D.IsHolomorphicAtIdentity f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    ∀ y ∈ B, D.IsMinimalLie U y ∧ B ⊆ D.subspaceSlice U y ∧ (∀ f, D.IsHolomorphicAtIdentity f → (∀ᶠ x in nhdsWithin y B, f x = 0) → ∀ x ∈ B, f x = 0) ∧
      ∀ P : MvPolynomial (Fin D.n) ℂ, (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.subspaceSlice U y, eval (D.co D.y₀ x) P = 0
def boundedRepresentatives : Prop := ∀ (D : Datum2) (c : D.NilpotentConeData), ∃ π : Fin 5 → SquareMatrix D.n ℚ, (∀ j, π 4 *ᵥ matrixCentralizer (c.N j) = matrixCentralizer (c.N j)) ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∑ a, π a = 1 ∧
  ∀ s : ℚ, 0 < s → D.EquivariantBasisChanges D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def ExponentialThetaLowerBound : Prop := ∀ (D : Datum2) (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.NilpotentConeData,
  ∃ C : ℝ, ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ thetaMonomialSum D θ 𝒯 y
def SaturationStatement : Prop := boundedRepresentatives → ExponentialThetaLowerBound → PowerGrowthBound

variable {D : Datum2} (C : D.ThetaFamilyData)
structure HasCompatibleGaloisLift (k j l q Y : ℕ) (ζ : ℂ) (𝒜 : Set (SquareMatrix D.n ℚ)) {m : ℕ} (b : Fin m → SquareMatrix D.n ℚ → Vec2 D.n ℝ → ℂ) : Prop where
  den : ∀ α ∈ 𝒜, HasBoundedDenominator D q α ∧ HasBoundedDenominator D q α⁻¹ ∧ ∀ a, D.IsAutomorphicForm (3 * q ^ 2) (k * j) (b a α)
  sigma_equivariant : ∀ α ∈ 𝒜, ∀ γ ∈ D.level2 3, α * countable4 γ.1 ∈ 𝒜 ∧ countable4 γ.1 * α ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b a (countable4 γ.1 * α) x = b a α x ∧
    b a α (act2 γ x) = D.idx5 (γ.1.map Int.cast) x ^ (k * j) * b a (α * countable4 γ.1) x
  is_galois_of_algebraic_alg_closed : ∀ σ x x' u, σ ζ = ζ → C.GaloisCompatibleData σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ x'' u'', C.GaloisCompatibleData σ (modularAction D α x) x'' u'' ∧ IsRationallyIntertwined u u'' α β) ∧
    ∀ a i, σ (b a α x / C.θ 3 x i ^ j) = b a β x' / C.θ 3 x' i ^ j
  small : ∀ a, ∃ p : Polynomial (MvPolynomial (Fin (C.r 3)) ℤ), p.Monic ∧ p.natDegree ≤ Y ∧
    (∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e)) ∧ ∀ ν, |(p.coeff e).coeff ν| ≤ 2 ^ Y) ∧
    ∀ α ∈ 𝒜, ∀ x ∈ D.X, p.eval₂ (aeval (C.θ 3 x)).toRingHom (b a α x) = 0
  sep : ∀ U, D.IsMinimalLie U D.y₀ → ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b a α x = b a β x) →
    ∃ δ ∈ D.level2 3, ∀ v ∈ U, β *ᵥ v = (countable4 δ.1 * α) *ᵥ v
  core : ∀ U, D.IsMinimalLie U D.y₀ → ∀ w : SquareMatrix D.n ℤ, IsCoprime w.det q →
    (∀ x, sameValueAt (q ^ 2) (w * ad D.L ℤ x) (ad D.L ℤ (w *ᵥ x) * w)) →
    (∀ α ∈ 𝒜, ∀ v, matrixCentralizer v ∈ U.map α.mulVecLin → ∃ v', (α * countable4 w * α⁻¹) *ᵥ matrixCentralizer v = matrixCentralizer v') →
      D.subspaceSlice U D.y₀ = D.X → ∀ v, matrixCentralizer v ∈ U → ∀ i, (l : ℤ) ∣ (w *ᵥ v - v) i
def boundedFamilyEquationReplacement (S : Scheme2) : Prop := ∀ D : Datum2, ∃ (c k j m : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ (∀ i, D.IsAutomorphicForm 3 k fun y => (S.C D).θ 3 y i) ∧
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (SquareMatrix D.n ℚ)) (b : Fin m → _), l.Prime ∧ Z ≤ l ∧
    ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ HasCompatibleGaloisLift (S.C D) k j l q (Z ^ c) ζ 𝒜 b
def BoundedFamilyAssembly : Prop := GaloisTransportOfHomomorphisms → OrbitDensityOnSubvarieties → LargePrimeDividesPolyValue → N.GaloisAnnihilatorHeightBound → N.cuspFactorCountingBound → ∀ S, boundedFamilyEquationReplacement S
def UniformGenusAssembly : Prop := AdaptedPolynomialBasis → UniformGenusBound → GaloisTransportOfHomomorphisms → OrbitDensityOnSubvarieties → PowerGrowthBound → ∀ S, ThetaRatioHeightBound S
def FullReplacementAssembly : Prop := AdaptedPolynomialBasis → UniformGenusBound → QuadraticProjectionBound → CharacterizationStatement → PrimeFiltrationFamily → GaloisTransportOfHomomorphisms → GaloisTransportOfLieDomains → StabilizerFixesCentralizerModLevel → ExponentialThetaLowerBound → N.EmbeddingDifferenceNonvanishing → N.InertiaAutomorphismRoot → N.boundedAuxiliaryFamilyExists →
  ∀ S, boundedFamilyEquationReplacement S → uniformKernelLevelBound S → PrimeSumHeightBound2 S
end PureShimura2.H
