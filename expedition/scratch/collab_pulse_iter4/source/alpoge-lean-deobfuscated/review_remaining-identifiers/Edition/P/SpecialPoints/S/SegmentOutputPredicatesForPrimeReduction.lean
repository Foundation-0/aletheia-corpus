/- Reading edition
Defines predicates for bounded integral generators, lattice coset counting bounds and
combined local segment data at primes, packaged into the segment output statement for
reductions.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.PureShimura.T.TorusCentralizerAndCoreReduction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.QuantitativeReduction
open Matrix PureShimura2 PureShimura2.LatticeModel NumberField
open PureShimura2.Transfer4 (RulePiece Lower2 coordWeight queryKey)
open PureShimura2.SourceHypotheses (shareChannel Good weightedSimplex)
def hasBoundedIntegralGenerator {D : Datum2} (p E : ℕ) (δ : SquareMatrix D.n ℚ) : Prop :=
  (UniformDedekindZetaZeroFreeRegion → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, Lower2 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ True
def latticeCosetCountBound {D : Datum2} (m p E : ℕ) (t : Vec2 D.n ℤ) (γ : ℕ → SquareMatrix D.n ℤ) (w : ℕ → IntGL D.n) (𝔱 : RationalSubspace D.n) : Prop := 0 < m ∧
  ∀ (N : ℕ) (g : SquareMatrix D.n ℚ), Transfer4.logT p N → D.Hom D g → g *ᵥ matrixCentralizer t = matrixCentralizer t → Lower2 N g → (∃ A, queryKey (γ (N ^ 2)) * g = g * queryKey A) →
    Set.encard {Λ : Set (SquareMatrix D.n ℚ) | ∃ (s : SquareMatrix D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ Lower2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : SquareMatrix D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s ^ m * queryKey (w (N ^ 2))⁻¹.1 * g * queryKey A}} ≤ E
def segmentLocalData {D : Datum2} (m p E : ℕ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (y x : Vec2 D.n ℝ) (γ : ℕ → SquareMatrix D.n ℤ) (w : ℕ → IntGL D.n) (𝔱 : RationalSubspace D.n) : Prop :=
  latticeCosetCountBound m p E t γ w 𝔱 ∧ x ∈ D.subspaceSlice U y ∧ 𝔱 ≤ U ∧ (∀ M, Transfer4.logT p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, queryKey (w M).1 *ᵥ a ∈ U) ∧ True
def mul_supported (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
variable (S : Scheme2) (D : Datum2) (R : ℕ)
section
variable (r₀ : ℕ) [Fact r₀.Prime]
def auxiliaryPrimeGeneratorCondition (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : RulePiece p) y γ, PadicFrobeniusLift.tailComplementSum v → SourceHypotheses.Condition D r₀ y → sameValueAt r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → Good (S.C D) v y →
    (S.C D).GaloisCompatibleData v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ coordWeight c p ∧ hasBoundedIntegralGenerator p (p ^ c') δ
def exceptionalPrimeFieldCondition (c c' m : ℕ) : Prop := 0 < c ∧
  ∀ y k η U (t : Vec2 D.n ℤ) (B : ℕ), SourceHypotheses.Condition D r₀ y → (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → GeneralPosition2 D U t y → D.PrimePowerOrbitLocalSpec U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : RulePiece p) γ, PadicFrobeniusLift.tailComplementSum v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisCompatibleData v.σ y y γ → sameValueAt r₀ (γ r₀) 1 → weightedSimplex r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ coordWeight c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        segmentLocalData m p E U t y x γ w 𝔱
def BoundedReductionWitnesses : Prop := (∃ c, ∃ c' ≤ R, ∃ ζ, flagWeightsSatisfy R ζ ∧ auxiliaryPrimeGeneratorCondition S D r₀ c c' ζ) ∧
  (Lie.IsIrreducibleRational D.L → ∃ c, ∃ c' ≤ R, exceptionalPrimeFieldCondition S D r₀ c c' (mul_supported D.n))
end

end PureShimuraBounds2.QuantitativeReduction
