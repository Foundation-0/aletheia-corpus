/- Reading edition
Defines theta uniformizations, asymptotic quadratic height bounds for point multiples, and
conditional criteria relating these bounds to heights of algebraic theta constants.
-/

import P.Periods.D.DenseCyclicThetaOrbitBounds
import P.Periods.B.BoundedProjectiveModelsOfAbelianVarieties
import P.Periods.A.AdelicGaloisPolarizationStatements

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyGalois AlgebraicGeometry Matrix Height Module NumberField

structure ThetaUniformization3 {K : ComplexSubfield} (A : AbelianVariety3 K) (σ : K →+* ℂ) (g k N m : ℕ) where
  chart2 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, chart2)
  exp : (Fin g → ℂ) →+ CoordinateFamily A σ
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  toChartAtlas : importedCharts A.X (Fin m)
  form : Fin m → V (Fin g) → ℂ
  dim_eq : dim A = g
  uniformization2 : IsNormalizedExponential parameter exp
  siegelProof : CellAssignment Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  kernel : ∀ v, exp (linear *ᵥ v) = 0 → v ∈ periodLattice3 Ω
  exponent : ∀ v ∈ periodLattice3 Ω, k • exp (linear *ᵥ v) = 0
  isSection4 : ∀ l, IsHolomorphicAtIdentity Ω (N ^ 2 : ℕ) (form l)
  periodic : ∀ l x, exp (linear *ᵥ remaining_condition Ω x) = 0 → translateWitt (N ^ 2 : ℕ) x (form l) = form l
  hSpan35 : ∀ b, (fun x => trivialAbelianVariety N Ω ((N : ℝ) • x) b) ∈ Submodule.span ℂ (Set.range form)
  unitFactor2 : ∀ x, toChartAtlas.IsChartCoordinates (exp (linear *ᵥ remaining_condition Ω x)).schemeHom (form · x)

def HasQuadraticHeightGrowth {K ι : Type} [Field K] [NumberField K] (z : ℕ → ι → K) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (z j) ≤ (η + ε) * j ^ 2

def ThetaHeightFromOrbitGrowth (g k N d c : ℕ) (p : ℤ → Prop) : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) σ m
  (X : ThetaUniformization3 A σ g k N m) (P : CoordinateFamily A (RingHom.id K)) (z : ℕ → Fin m → K) (η : ℝ), finrank ℚ K ≤ d →
  p (discr K) → HasDenseMultiples P → (∀ j, X.toChartAtlas.IsChartCoordinates (j • P).schemeHom (z j)) → HasQuadraticHeightGrowth z η →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    LatticeDescription i y (thetaNullValue N X.Ω) ∧ finrank ℚ L ≤ c ∧ 1 + logHeight y ≤ c * η

def AdmissibleUniformizationLevel (g N : ℕ) : Prop := g ≠ 0 ∧ 2 * reductionConstant g ≤ N ∧ 16 ∣ N

def ConditionalThetaHeightTransfers : Prop :=
  (HeightFunctions.CenteredGaussianCombinations → ∀ g k N n, AdmissibleUniformizationLevel g N → ∃ c, ThetaHeightFromOrbitGrowth g k N n c (·.natAbs ≤ n)) ∧
  (HeightFunctions.IsEffective → ∃ c : ℕ → ℕ, Computable c ∧ ∀ g k N n, g + k + N ≤ n → AdmissibleUniformizationLevel g N →
    ThetaHeightFromOrbitGrowth g k N n (c n) (·.natAbs ≤ n)) ∧
  (HeightFunctions.MatrixHeightBoundExists → ∀ g k N d, AdmissibleUniformizationLevel g N → ∃ c, ThetaHeightFromOrbitGrowth g k N d c fun _ => True)

def ThetaUniformizationExistence : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) g (F : UniformizationData A e g) χ E
  k N, IsCyclotomicCharacter χ → IsPolarizationForm F.complex E k → k ≠ 0 → (∀ s, ScalesPolarization (F.law s) (χ s) E E) → N ≠ 0 →
  16 ∣ N → ∃ m, Nonempty (ThetaUniformization3 A (e.comp (algebraMap K AlgNumbers)) g k N m)

def OrbitCoordinatesWithQuadraticGrowth : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) σ g k N m (X : ThetaUniformization3 A σ g k N m)
  (P : CoordinateFamily A (RingHom.id K)), N ≠ 0 → 16 ∣ N → HasDenseMultiples P →
  ∃ z : ℕ → Fin m → K, (∀ j, X.toChartAtlas.IsChartCoordinates (j • P).schemeHom (z j)) ∧ ∃ η, HasQuadraticHeightGrowth z η

def DimensionOneUniformizationExistence : Prop := ∀ N, N ≠ 0 → 16 ∣ N → ∃ (K : ComplexSubfield) (_ : NumberField K) (A : AbelianVariety3 K) (σ : _) (m : ℕ)
  (_ : ThetaUniformization3 A σ 1 1 N m) (P : CoordinateFamily A (RingHom.id K)), HasDenseMultiples P

end PeriodLatticeRealization
