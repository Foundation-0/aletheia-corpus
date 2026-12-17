/- Reading edition
States étale lifting, finite-index conjugation, neat congruence decomposition and
unipotent-generated torus actions, and records implications reducing chart lifting and
coprime p-power factorization to earlier inputs.
-/

import P.PureShimura.H.HeckeTubeRelationAxioms
import P.PureShimura.F.FrobeniusGaloisCompatibilityHypotheses
import P.PureShimura.E.ExtendedGaloisImageStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix
open Lie (isAutomorphismMatrix)

def LevelSubgroupEtaleReduction : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), TorsionApproximation p R →
  (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) → ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B →
  (p : B) ∈ I → ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (t i) = τ i
def Wiring2 : Prop := ∀ n l (H : Transfer4.WeightedLieData n l), FiniteGrowthAlgebra.Std H → ∃ N : ℕ, 0 < N ∧ (∀ g : SquareMatrix n ℂ, isAutomorphismMatrix H.L g → g ^ N ∈ FiniteGrowthAlgebra.G H ⊤ ⊤ ∧
  ∀ k ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ FiniteGrowthAlgebra.G H ⊤ ⊤) ∧
  ∃ cl : SquareMatrix n ℂ → Fin N, ∀ g g', isAutomorphismMatrix H.L g → isAutomorphismMatrix H.L g' → cl g = cl g' → g * g'⁻¹ ∈ FiniteGrowthAlgebra.G H ⊤ ⊤
def NthRootJordanDecomposition : Prop := ∀ n (L : LieLattice2 n) (α : SquareMatrix n ℚ) (N : ℕ), (killingMatrix2 L ℚ).det ≠ 0 → isAutomorphismMatrix L α → 0 < N →
  (∀ i j, ((α - 1) i j / 3).den.Coprime 3) → ∃ s u : SquareMatrix n ℂ, isAutomorphismMatrix L s ∧ isAutomorphismMatrix L u ∧ normProduct.ratMatrixToComplex α = s ^ N * u ^ N ∧
    ∀ W : Submodule ℂ (Vec2 n ℂ), (∀ x, ∀ y ∈ W, ad L ℂ x *ᵥ y ∈ W) → (∀ y ∈ W, normProduct.ratMatrixToComplex α *ᵥ y ∈ W) → ∀ y ∈ W, s *ᵥ y ∈ W ∧ u *ᵥ y ∈ W
def UnipotentGeneratedTorusAction : Prop := ∀ n (L : LieLattice2 n), (killingMatrix2 L ℚ).det ≠ 0 → ∃ c : ℕ, 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : Vec2 n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : Vec2 n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
def ChartPointLiftsAlongMorphism : Prop := forAllBoundedCharts fun p _ _ _ H μ Λ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : LocalAlgebraicChart _ m' R') (η : R' →+* R) Γ,
  a'.withinBounds p H μ Λ → isLatticeAutomorphism H Λ Γ → isWeightTriangular H μ Γ → (∀ i, isGaugeCompatible H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) (x : R →+* A) y,
    isChartPlace p I π → AsympMonotone (Ideal.span {π}) (x.comp η) y → ∃ x', AsympMonotone (Ideal.span {π}) x x' ∧ x'.comp η = y
def PeriodCoordinatesSatisfyDomain : Prop := ∀ (D : Datum2) 𝔱, Top.IsVariableOrZero D → normProduct.IsAdaptedSelfCentralizingSubspace D D.y₀ 𝔱 → E.SourceSlot D ∧ ∃ (l : ℕ) (H : Transfer4.WeightedLieData D.n l) (P : SquareMatrix D.n ℂ), FiniteGrowthAlgebra.Std H ∧
  IsUnit P ∧ (∀ i j, IsAlgebraic ℚ (P i j)) ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, FiniteGrowthAlgebra.IsZeroWeightSupported H x → P *ᵥ x ∈ Submodule.span ℂ (permutationTags '' (project2 𝔱 : Set (Vec2 D.n ℝ)))
def LargePrimeCoprimeFactorization : Prop := ∀ (D : Datum2) 𝔱, Top.IsVariableOrZero D → normProduct.IsAdaptedSelfCentralizingSubspace D D.y₀ 𝔱 → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (e : Loc p), c < p →
  e.v.σ ζ = ζ → (∀ h ∈ Submodule.span ℂ (permutationTags '' (project2 𝔱 : Set (Vec2 D.n ℝ))), (∀ (x : Vec2 D.n ℂ) (l : ℂ), x ≠ 0 →
    ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', normProduct.DiagonalTorsion e.w 𝔱 3 h δ') → hasCoprimePPowerFactorization D p
def WiringOfKernelAndAutomorphism : Prop := FiniteGrowthAlgebra.BoundedSeminormKernelGenerators → FiniteGrowthAlgebra.domainAutomorphismProperties → Wiring2
def JordanImpliesNeatDecomposition : Prop := FiniteGrowthAlgebra.JordanSl2Decomposition → NthRootJordanDecomposition
def JordanImpliesUnipotentTorus : Prop := FiniteGrowthAlgebra.JordanSl2Decomposition → UnipotentGeneratedTorusAction
def ChartLiftFromTransportInputs : Prop := FiniteGrowthAlgebra.BoundedSeminormKernelGenerators → FiniteGrowthAlgebra.boundedCommonFieldExtension → UniqueFrobeniusLift → TransportNaturalUnderChartMaps → HasInvariantPlacementSize → ChartPointLiftsAlongMorphism
def CoprimeFactorizationFromInputs : Prop := FiniteGrowthAlgebra.BoundedSeminormKernelGenerators → FiniteGrowthAlgebra.domainAutomorphismProperties → FiniteGrowthAlgebra.IwasawaDecomposition → E.ArithmeticElementsLiftToSiegel → LinearGroup.IsogenyImageLevelCompatibility → boundedFiberWitnesses → PeriodCoordinatesSatisfyDomain → LargePrimeCoprimeFactorization
end PureShimura2.LatticeModel
