/- Reading edition
Defines polynomial field and value frames on cones, compatible metrics, admissible
weights, weighted disk energies and the estimates required for extremal disk arguments.
-/

import P.Hyperbolicity.P.ProjectiveDiscChainSeparation

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace ArithmeticCore.Hyperbolic2.Log2

variable {N n : ℕ}

def evalFieldCombination {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : ComplexVec N) (c : ComplexVec R) : ComplexVec P :=
  fun l => ∑ i, c i * MvPolynomial.eval y (σ i l)

structure Pair (N n : ℕ) extends Cone N n where
  R : ℕ
  P : ℕ
  s : ℕ
  e : ℕ
  k : ℕ
  field : Fin R → Fin N → MvPolynomial (Fin N) ℂ
  value : Fin R → Fin P → MvPolynomial (Fin N) ℂ
  euler : Fin P → MvPolynomial (Fin N) ℂ
  basePolys : Fin s → MvPolynomial (Fin N) ℂ
  degrees : (∀ i l, (field i l).IsHomogeneous e) ∧ (∀ i a, (value i a).IsHomogeneous (e + k)) ∧
    ∀ a, (euler a).IsHomogeneous (k + 1)
  eval_pairing_cancels : ∀ i l, ∃ A : Fin s → MvPolynomial (Fin N) ℂ, ∀ y ∈ toCone.periodPoints2,
    MvPolynomial.eval y (∑ j, field i j * MvPolynomial.pderiv j (basePolys l)) = MvPolynomial.eval y (∑ l', A l' * basePolys l')
  fibre : ∀ y ∈ toCone.periodPoints2, (∀ c, toCone.IsTangent2 y (evalFieldCombination field y c)) ∧
    (Matrix.of fun i a => MvPolynomial.eval y (value i a)).rank = n + 1 ∧
    (∀ c, evalFieldCombination value y c = 0 → evalFieldCombination field y c = 0) ∧
    (∃ c, evalFieldCombination field y c = y ∧ evalFieldCombination value y c = fun a => MvPolynomial.eval y (euler a)) ∧
    ((∀ V, toCone.IsTangent2 y V → ∃ c, evalFieldCombination field y c = V) ↔ ∃ l, MvPolynomial.eval y (basePolys l) ≠ 0)

namespace Pair
variable (C : Pair N n)

def openLocus : Set (ComplexVec N) := {y ∈ C.periodPoints2 | ∃ l, MvPolynomial.eval y (C.basePolys l) ≠ 0}

def valueFrame (y : ComplexVec N) (c : Fin n → ComplexVec C.R) : Fin (n + 1) → ComplexVec C.P :=
  Fin.cons (fun a => MvPolynomial.eval y (C.euler a)) fun j => evalFieldCombination C.value y (c j)

def IsPolyBasis (y : ComplexVec N) (c : Fin n → ComplexVec C.R) : Prop := y ∈ C.periodPoints2 ∧ LinearIndependent ℂ (C.valueFrame y c)

def weightedLogGramPotential (δ : ℝ) (φ : ComplexVec N → ℝ) (y : ComplexVec N) (c : Fin n → ComplexVec C.R) : ℝ :=
  (1 + δ) * Real.log (blockMinGram (C.valueFrame y c)) - ((n + 1) * (C.k + 1) - δ) * Real.log (normSq2 y) + φ y

def IsLogGramMetricMatrix (K : ComplexVec N → Fin N → Fin N → ℂ) : Prop := ContinuousOn K C.periodPoints2 ∧
  (∀ y ∈ C.periodPoints2, (Matrix.of (K y)).PosSemidef ∧ (Matrix.of (K y)).mulVec y = 0 ∧
    ∀ a : ℂ, a ≠ 0 → K y = (‖a‖ ^ 2 : ℝ) • K (a • y)) ∧
  ∀ (X : ℂ → ComplexVec N) (c : ℂ → Fin n → ComplexVec C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.IsPolyBasis (X t) (c t)) →
      leviForm2 (fun t => Real.log (blockMinGram (C.valueFrame (X t) (c t)))) z 1 = realQuadraticForm (Matrix.of (K (X z))) (deriv X z)

def IsSmoothFormDisk (X : ℂ → ComplexVec N) : Prop := DifferentiableOn ℂ X (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, X z ∈ C.openLocus

def hasTangentGrowthBound (x : ComplexVec N) (D : ℝ) : Prop := ∀ X, C.IsSmoothFormDisk X → X 0 = x → projectiveMetricSq x (deriv X 0) ≤ D

def LowerBoundCondition (δ : ℝ) (x : ComplexVec N) : Prop := ∃ A : ℝ, ∀ (X : ℂ → ComplexVec N) (c : ℂ → Fin n → ComplexVec C.R),
  AnalyticOnNhd ℂ X (closedBall 0 1) → AnalyticOnNhd ℂ c (closedBall 0 1) → X 0 = x →
  (∀ z ∈ closedBall (0 : ℂ) 1, C.IsPolyBasis (X z) (c z)) →
    C.weightedLogGramPotential δ 0 x (c 0) - A ≤ Real.circleAverage (fun z => C.weightedLogGramPotential δ 0 (X z) (c z)) 0 1

def isBoundedDiskWithDualFrame (T : ℝ) (X : ℂ → ComplexVec N) (c : ℂ → Fin n → ComplexVec C.R) (L : ℂ → Fin (n + 1) → ComplexVec C.P) : Prop :=
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2 ∧ ∀ a b, L z a ⬝ᵥ C.valueFrame (X z) (c z) b = if a = b then 1 else 0) ∧
    isBoundedAnalyticDisk T X ∧ isBoundedAnalyticDisk T c ∧ isBoundedAnalyticDisk T L

def SlopeInequality2 (x : ComplexVec N) (A : ℝ) : Prop := ∀ c : Fin n → ComplexVec C.R, blockMinGram (C.valueFrame x c) ≤
  Real.exp A * normSq2 x ^ ((n + 1) * C.k) * blockMinGram (Fin.cons x fun j => evalFieldCombination C.field x (c j) : Fin (n + 1) → ComplexVec N)

end Pair

structure MetricCone3 (N n : ℕ) extends Pair N n where
  centeredComb : ComplexVec N → Fin N → Fin N → ℂ
  isGaussUnit : toPair.IsLogGramMetricMatrix centeredComb

namespace MetricCone3
variable (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ)

def tripleForm (y V : ComplexVec N) : ℝ :=
  (1 + δ) * realQuadraticForm (Matrix.of (C.centeredComb y)) V - ((n + 1) * (C.k + 1) - δ) * projectiveMetricSq y V + leviForm2 φ y V

def IsGoodPoint3 (y : ComplexVec N) : Prop := ∃ c, C.IsPolyBasis y c ∧ ∑ j, C.tripleForm δ φ y (evalFieldCombination C.field y (c j)) < n ∧
  Real.exp (-φ y) * normSq2 y ^ ((n + 1) * (C.k + 1)) < blockMinGram (C.valueFrame y c)

def isAdmissibleWeight2 : Prop := isScaleInvariantSmooth φ ∧ ∀ y ∈ C.periodPoints2, C.IsGoodPoint3 δ φ y

def infimumEnvelope (y : ComplexVec N) : ℝ := sInf {a | ∃ ψ, C.isAdmissibleWeight2 δ ψ ∧ ψ y = a}

def weightedGreenEnergy (X : ℂ → ComplexVec N) : ℝ :=
  ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) * C.tripleForm δ φ (X z) (deriv X z)

def diskFunctional (ε : ℝ) (X : ℂ → ComplexVec N) : ℝ := projectiveMetricSq (X 0) (deriv X 0) - C.weightedGreenEnergy δ φ X - ε * diskEnergy X

def IsAdmissibleDisc (x : ComplexVec N) (X : ℂ → ComplexVec N) : Prop := C.toPair.IsSmoothFormDisk X ∧ (∃ a : ℂ, X 0 = a • x) ∧
  IntegrableOn (fun z => normSq2 (deriv X z) / normSq2 (X z)) (ball 0 1)

def isExtremalDisk (ε : ℝ) (x : ComplexVec N) (X : ℂ → ComplexVec N) : Prop :=
  C.IsAdmissibleDisc x X ∧ ∀ Y, C.IsAdmissibleDisc x Y → C.diskFunctional δ φ ε Y ≤ C.diskFunctional δ φ ε X

def isFrameCertificate (h : Fin C.R → Fin C.R → MvPolynomial (Fin N × Fin N) ℂ) : Prop := ∀ y ∈ C.periodPoints2, normSq2 y = 1 →
  (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j)).PosDef ∧ ∀ c, C.IsPolyBasis y c →
    (∀ ξ : ComplexVec C.P, (ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.euler a)) = 0 → normSq2 (fun j => ξ ⬝ᵥ evalFieldCombination C.value y (c j)) =
      realQuadraticForm (Matrix.of fun i j => MvPolynomial.eval (fun p => y p.1 * star (y p.2)) (h i j))
        fun i => ξ ⬝ᵥ fun a => MvPolynomial.eval y (C.value i a)) →
    ∑ j, C.tripleForm δ φ y (evalFieldCombination C.field y (c j)) ≤ n ∧ Real.exp (-φ y) ≤ blockMinGram (C.valueFrame y c)

end MetricCone3

def PairFrameProperties : Prop := ∀ (N n : ℕ) (C : Pair N n), ∀ y ∈ C.periodPoints2, (∃ c, C.IsPolyBasis y c) ∧
  (∀ c, C.IsPolyBasis y c → (∀ b, ∃ (a₀ : ℂ) (a : Fin n → ℂ), evalFieldCombination C.value y b = a₀ • C.valueFrame y c 0 +
      ∑ j, a j • evalFieldCombination C.value y (c j) ∧ evalFieldCombination C.field y b = a₀ • y + ∑ j, a j • evalFieldCombination C.field y (c j)) ∧
    (y ∈ C.openLocus ↔ C.IsFrame2 y (Fin.cons y fun j => evalFieldCombination C.field y (c j)))) ∧
  (y ∈ C.openLocus → (∀ a : ℂ, a ≠ 0 → a • y ∈ C.openLocus) ∧ ∃ A, ∀ᶠ x in 𝓝[C.periodPoints2] y, C.SlopeInequality2 x A) ∧
  ∀ (χ : ComplexVec n → ComplexVec N) (t₀ : ComplexVec n), AnalyticAt ℂ χ t₀ → χ t₀ = y → y ∈ C.openLocus →
    (∀ᶠ t in 𝓝 t₀, C.IsFrame2 (χ t) (chartFrame2 χ t)) → ∃ c : ComplexVec n → Fin n → ComplexVec C.R, AnalyticAt ℂ c t₀ ∧
      ∀ᶠ t in 𝓝 t₀, C.IsPolyBasis (χ t) (c t) ∧ ∀ j, evalFieldCombination C.field (χ t) (c t j) = fderiv ℂ χ t (restrictToVar j)

def MetricMatrixExists : Prop := ∀ (N n : ℕ) (C : Pair N n), ∃ K, C.IsLogGramMetricMatrix K

def FormRepresentationInput : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ), isScaleInvariantSmooth φ →
  (∃ H : ComplexVec N → Fin N → Fin N → ℂ, ContinuousOn H C.periodPoints2 ∧ ∀ y ∈ C.periodPoints2, (Matrix.of (H y)).IsHermitian ∧
    ∀ V, C.tripleForm δ φ y V = realQuadraticForm (Matrix.of (H y)) V) ∧
  (∃ b, ∀ y ∈ C.periodPoints2, |φ y| ≤ b ∧ ∀ V, |C.tripleForm δ φ y V| ≤ b * projectiveMetricSq y V ∧ |leviForm2 φ y V| ≤ b * projectiveMetricSq y V ∧
    ∀ c a : ℂ, c ≠ 0 → C.tripleForm δ φ (c • y) (c • V + a • y) = C.tripleForm δ φ y V) ∧
  (∀ (X : ℂ → ComplexVec N) (c : ℂ → Fin n → ComplexVec C.R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ c z →
    (∀ᶠ t in 𝓝 z, C.IsPolyBasis (X t) (c t)) → ContDiffAt ℝ 2 (fun t => C.weightedLogGramPotential δ φ (X t) (c t)) z ∧
      leviForm2 (fun t => C.weightedLogGramPotential δ φ (X t) (c t)) z 1 = C.tripleForm δ φ (X z) (deriv X z)) ∧
  ∀ (X : ℂ → ComplexVec N) (c : ℂ → Fin n → ComplexVec C.R), AnalyticOnNhd ℂ X (closedBall 0 1) →
    AnalyticOnNhd ℂ c (closedBall 0 1) → (∀ z ∈ closedBall (0 : ℂ) 1, C.IsPolyBasis (X z) (c z)) → C.weightedGreenEnergy δ φ X =
      Real.circleAverage (fun z => C.weightedLogGramPotential δ φ (X z) (c z)) 0 1 - C.weightedLogGramPotential δ φ (X 0) (c 0)

def DiscRescalingEstimates : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ), isScaleInvariantSmooth φ → ∃ b, ∀ x X,
  C.IsAdmissibleDisc x X → ∀ r ∈ Ioo (0 : ℝ) 1, C.IsAdmissibleDisc x (fun z => X (r * z)) ∧
    diskEnergy (fun z => X (r * z)) = ∫ z in ball (0 : ℂ) r, normSq2 (deriv X z) / normSq2 (X z) ∧
    |C.weightedGreenEnergy δ φ X - C.weightedGreenEnergy δ φ fun z => X (r * z)| ≤ b * diskEnergy X * (-Real.log r)

def UniformRescaledDiskFrames : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℂ → ComplexVec N), IsAdmissibleFunction X →
  (∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.periodPoints2) → ∃ T, ∀ r ∈ Ioo (0 : ℝ) 1, ∃ c L, C.isBoundedDiskWithDualFrame T (fun z => X (r * z)) c L

def RegularDiskLimitClosure : Prop := ∀ (N n : ℕ) (C : Pair N n) (X : ℕ → ℂ → ComplexVec N) (Y : ℂ → ComplexVec N), (∀ i, C.IsSmoothFormDisk (X i)) →
  TendstoLocallyUniformlyOn X Y atTop (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0) → Y 0 ∈ C.openLocus → C.IsSmoothFormDisk Y

def SmallPenaltyMaximizerExistence : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (x : ComplexVec N) (D : ℝ), isScaleInvariantSmooth φ →
  x ∈ C.openLocus → C.toPair.hasTangentGrowthBound x D → C.toPair.LowerBoundCondition δ x → ∀ η > 0, ∃ ε > 0, ∃ X, C.isExtremalDisk δ φ ε x X ∧
    ε * (1 + diskEnergy X) ≤ η ∧ C.weightedGreenEnergy δ φ X ≤ D

def Regular2 : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (x : ComplexVec N) (ε : ℝ) (X : ℂ → ComplexVec N),
  isScaleInvariantSmooth φ → 0 < ε → C.isExtremalDisk δ φ ε x X →
    ∃ Y, IsAdmissibleFunction Y ∧ EqOn Y X (ball 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1, Y z ∈ C.periodPoints2

def HeightEstimates3 : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ T', ∀ X c L (η : ℂ → ℂ) B M B' M', C.isBoundedDiskWithDualFrame T X c L →
  AnalyticOnNhd ℂ η (closedBall 0 1) → C.IsBoundedDualFrame T X B M → C.IsBoundedDualFrame T (fun z => exp (η z) • X z) B' M' →
    ∃ L', C.isBoundedDiskWithDualFrame T' (fun z => exp (η z) • X z) c L'

def Certificate : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ), C.isAdmissibleWeight2 δ φ →
  ∃ h, C.isFrameCertificate δ φ h

def AdmissibleWeightDiskFrameBounds : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ), C.isAdmissibleWeight2 δ φ → ∃ A, ∀ T, ∃ T',
  ∀ X c L, C.isBoundedDiskWithDualFrame T X c L → (∀ z ∈ sphere (0 : ℂ) 1, normSq2 (X z) = 1) → ∃ b : ℂ → Fin n → ComplexVec C.R, isBoundedAnalyticDisk T' b ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, C.IsPolyBasis (X z) (b z)) ∧
    (∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.tripleForm δ φ (X z) (evalFieldCombination C.field (X z) (b z j)) ≤ n ∧
      ∑ j, projectiveMetricSq (X z) (evalFieldCombination C.field (X z) (b z j)) ≤ A ∧ Real.exp (-φ (X z)) ≤ blockMinGram (C.valueFrame (X z) (b z))) ∧
    ∑ j, ∫ z in ball (0 : ℂ) 1, leviForm2 (fun t => projectiveMetricSq (X t) (t • evalFieldCombination C.field (X t) (b t j))) z 1 ≤ A * (1 + diskEnergy X)

def UniformAnalyticFieldDeformation : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ E : ComplexVec N × ComplexVec C.R → ComplexVec N, ∀ y, ‖y‖ ≤ T →
  E (y, 0) = y ∧ (∀ c, fderiv ℂ E (y, 0) (0, c) = evalFieldCombination C.field y c) ∧ ∀ c ∈ closedBall (0 : ComplexVec C.R) ρ,
    AnalyticAt ℂ E (y, c) ∧ (y ∈ C.periodPoints2 → E (y, c) ∈ insert 0 C.periodPoints2) ∧ (y ∈ C.openLocus → E (y, c) ∈ insert 0 C.openLocus)

def Consequences2 : Prop := ∀ (N n : ℕ) (C : Pair N n) (T : ℝ), ∃ ρ > 0, ∃ T', ∀ X c L (b : ℂ → ComplexVec C.R),
  C.isBoundedDiskWithDualFrame T X c L → isBoundedAnalyticDisk T b → isBoundedAnalyticDisk T' (fun z => z • evalFieldCombination C.field (X z) (b z)) ∧
    ∃ Y, C.IsRegularFamily ρ T' X (fun z => z • evalFieldCombination C.field (X z) (b z)) Y ∧
      ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.openLocus → Y t z ∈ C.openLocus

def WeightedDiscVariationBound : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (ρ T : ℝ), isScaleInvariantSmooth φ →
  0 < ρ → ∀ η > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ X c L V Y, C.isBoundedDiskWithDualFrame T X c L → isBoundedAnalyticDisk T V → C.IsRegularFamily ρ T X V Y →
    CircleIntegrable (fun t => C.weightedGreenEnergy δ φ (Y t)) 0 s ∧
    Real.circleAverage (fun t => C.weightedGreenEnergy δ φ (Y t)) 0 s ≤
      C.weightedGreenEnergy δ φ X + s ^ 2 * (Real.circleAverage (fun z => C.tripleForm δ φ (X z) (V z)) 0 1 + η)

def NearMaximizerWeightLowerBound : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ), 0 ≤ δ → C.isAdmissibleWeight2 δ φ → ∃ A,
  ∀ (T ε : ℝ), 0 < ε → ∀ η > 0, ∃ θ > 0, ∀ x X c L B M v, C.isBoundedDiskWithDualFrame T X c L → C.IsBoundedDualFrame T X B M → C.IsAdmissibleDisc x X →
    C.SlopeInequality2 x v → (∀ Y, C.IsAdmissibleDisc x Y → C.diskFunctional δ φ ε Y ≤ C.diskFunctional δ φ ε X + θ) →
      -C.weightedGreenEnergy δ φ X - A * ε * (1 + diskEnergy X) - η - v ≤ φ x

def AdmissiblePotentialLowerBound : Prop := ∀ (N n : ℕ) (C : MetricCone3 N n) (δ : ℝ) (φ : ComplexVec N → ℝ) (x : ComplexVec N) (D v : ℝ), 0 ≤ δ →
  C.isAdmissibleWeight2 δ φ → x ∈ C.openLocus → C.toPair.hasTangentGrowthBound x D → C.toPair.LowerBoundCondition δ x → C.SlopeInequality2 x v → -D - v ≤ φ x

end ArithmeticCore.Hyperbolic2.Log2
