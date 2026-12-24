/- Reading edition
States the reduction steps for height lower bounds of orbits of homogeneous self maps over
number fields, chaining cyclic orbit estimates, valuation height comparisons and a cubic
transform height bound into special point bounds.
-/

import P.AdditionalResults.P.PlaneCanonicalHeightLowerBound
import P.AdditionalResults.S.SlowHeightGrowthSetProperties
import P.AdditionalResults.P.PreperiodicPointsAndCurveFamilies
set_option autoImplicit false

namespace SupportingContext.DegreeBalance
open MvPolynomial Module ArithmeticBackground SupplementaryConditions SupplementaryConditions.C
noncomputable section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ}

structure MassReindexing (f : SupplementaryConditions.ProjectiveEndomorphism K δ) (δ0 : 0 < δ) (D a : ℕ) (x : CoordSpace K 2) : Type 1 where
  σ : Type
  [fin : Finite σ]
  C : σ → CoordinateFamily (PrimeFieldClosure K) 2
  hxPolar : σ → σ
  o : ∀ s, Over (planeMapOverAlgebraicClosure f δ0) (C s) (C (hxPolar s))
  hPeriodic15 : ∃ l, 0 < l ∧ l ≤ D ∧ ∀ s, hxPolar^[l] s = s
  all : ∃ s₀, ∀ s, ∃ j ≤ D, hxPolar^[j] s₀ = s
  le : ∀ s, (C s).e ≤ D
  coefficientDescent_holds : ∀ s, sectionDefect (C s)
  co : ∀ s, ∃ O z, Invariant2 (C s) O ∧ FiniteCoords (C s) O z ∧ ∃ j ≤ a, O.orthogonalCore (C s).y (up (f.act2^[j] x))
def MassReindexingOfOrbitNotInGeneralPosition : Prop := ∀ δ (δ0 : 0 < δ), ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ) (D : ℕ) (x : CoordSpace K 2),
  x ≠ 0 → ¬ f.FrameReduction x → ¬ GeneralPosition2 D {y | ∃ j ≤ c * D ^ c, y = f.act2^[j] x} → Nonempty (MassReindexing f δ0 D (c * D ^ c) x)
def exponent_arith_bound {σ : Type} (hxPolar : σ → σ) {e : σ → ℕ} (ψ : ∀ s, SupplementaryConditions.HomogeneousSelfMap K 1 (e s)) (z : σ × CoordSpace K 1) : σ × CoordSpace K 1 :=
  (hxPolar z.1, (ψ z.1).act2 z.2)
def smallOrbitHeightSet {σ : Type} (T : σ × CoordSpace K 1 → σ × CoordSpace K 1) (δ : ℕ) (s : σ) (ε : ℝ) : Set (CoordSpace K 1) :=
  {t | t ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (T^[n] (s, t)).2 ≤ ε * (δ : ℝ) ^ n + C}
def FiniteStateEpsilonLowerBound : Prop := ∀ δ, 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (hxPolar : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, SupplementaryConditions.HomogeneousSelfMap K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, hxPolar^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (hxPolar s) = δ * m s) →
  (∀ s, GeneralPosition2 (c * finrank ℚ K ^ c) (smallOrbitHeightSet (exponent_arith_bound hxPolar ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def cyclicOrbitBound_of_heightReduction : Prop := chainHeightDecay → FiniteStateEpsilonLowerBound
def MassReindexingEpsilonLowerBound : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ) (D a : ℕ)
  (x : CoordSpace K 2) (ε : ℝ) (Z : MassReindexing f δ0 D a x), ¬ f.FrameReduction x → x ∈ asymptoticallyBoundedPoints f.toHomogeneousSelfMap2 ε → (∀ s, ¬ NoSimplePole (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ c) * ε
def MassReindexingBoundOfFiniteStateBound : Prop := FiniteStateEpsilonLowerBound → MassReindexingEpsilonLowerBound
def FixedPlaceEpsilonLowerBound2 : Prop := ∃ c : ℕ, ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ) (P : CoordinateFamily (PrimeFieldClosure K) 2)
  (O : IndexSet (PrimeFieldClosure K) P.Φ) (z : P.Φ) (x : CoordSpace K 2) (ε : ℝ), Over (planeMapOverAlgebraicClosure f δ0) P P → sectionDefect P → NoSimplePole P → Invariant2 P O → FiniteCoords P O z →
    O.orthogonalCore P.y (up x) → ¬ f.FrameReduction x → x ∈ asymptoticallyBoundedPoints f.toHomogeneousSelfMap2 ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ c) * ε
def DoublePoleValueHeightBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : CoordinateFamily (PrimeFieldClosure K) 2) (O : IndexSet (PrimeFieldClosure K) P.Φ) (z : P.Φ), weightedSimplex O z →
  O.ord2 z = -2 → ∃ (T : Set (IndexSet (PrimeFieldClosure K) P.Φ)) (C : ℝ), T.Finite ∧ ∀ v ∉ T, ∀ (p : CoordSpace K 2) (c : K), v.orthogonalCore P.y (up p) →
    Val P z v c → ht (![c, 1] : CoordSpace K 1) ≤ (2 * P.e + 4) * ht p + C
def CubicAdditionHeightBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (p q r : K), ∃ C : ℝ, ∀ a b c : K, a ^ 3 + p * a ^ 2 + q * a + r ≠ 0 →
  (c - a) ^ 2 * (b - a) ^ 2 - 2 * (c - a) * (2 * (a ^ 3 + p * a ^ 2 + q * a + r) + (3 * a ^ 2 + 2 * p * a + q) * (b - a)) +
    (3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = 0 →
  ht (![c, 1] : CoordSpace K 1) ≤ 40 * (ht (![a, 1] : CoordSpace K 1) + ht (![b, 1] : CoordSpace K 1)) + C
def fixedPlaceEpsilonLowerBound_of_estimates : Prop := UniformBoundStatement6 → DoublePoleValueHeightBound → CubicAdditionHeightBound → FixedPlaceEpsilonLowerBound2
def PlaneCanonicalHeightLowerBoundOfInputs : Prop := UniformBoundStatement6 → MassReindexingOfOrbitNotInGeneralPosition → MassReindexingEpsilonLowerBound → FixedPlaceEpsilonLowerBound2 → LowerHeightBound

end
end SupportingContext.DegreeBalance
