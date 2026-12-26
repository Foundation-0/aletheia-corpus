/- Reading edition
Defines analytic conditions linking viscosity bounds, smoothing, separated points and
weighted holomorphic approximation to lower bounds on the number of independent polynomial
sections.
-/

import P.Hyperbolicity.P.PeriodRepresentationAnalyticConditions
import P.Hyperbolicity.C.ConeDiscVariationConditions

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff

namespace ArithmeticCore.Brody2
open Hyperbolic2

variable {n : ℕ}

def viscosityLeviBoundAt (c : ℝ) (w : ComplexVec n → ℝ) (y : ComplexVec n) : Prop :=
  ∀ ψ : ComplexVec n → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y → hasMongeAmpereLowerBound c ψ y

def complexJacobianNormSq (f : ComplexVec n → ComplexVec n) (y : ComplexVec n) : ℝ := ‖(Matrix.of fun j => fderiv ℂ f y (restrictToVar j)).det‖ ^ 2

def penalizedMollification (ρ : ComplexVec n → ℝ) (τ : ℝ) (a w : ComplexVec n → ℝ) (y : ComplexVec n) : ℝ :=
  sInf ((fun σ => convolve ρ (Real.exp σ) w y - τ * σ - τ * Real.log (a y - σ)) '' Iio (a y))

def truncatedLogPerturbation (ε x : ℝ) : ℝ := if x ≤ 1 then Real.log (max x ε) + 1 - x else 0

def SmoothPlurisubharmonicWeight (Z : PeriodRepresentation n) (W : ComplexVec n × ℂ → ℝ) : Prop := ∀ U t, Z.IsLocalSection U t →
  ContDiffOn ℝ ∞ (fun ξ => W (ξ, t ξ)) U ∧ ∀ y ∈ U, ∀ v, 0 ≤ leviForm2 (fun ξ => W (ξ, t ξ)) y v

def HasWeightedChartVolume (Z : PeriodRepresentation n) (μ : ℝ) (Q : Set (ComplexVec n) → Set (ComplexVec n) → (ComplexVec n → ℂ) → ℝ → Prop) : Prop :=
  ∃ (k : ℕ) (U K : Fin k → Set (ComplexVec n)) (t : Fin k → ComplexVec n → ℂ) (c : Fin k → ℝ),
    (∀ i, Z.IsLocalSection (U i) (t i) ∧ IsCompact (K i) ∧ K i ⊆ U i ∧ 0 < c i ∧ Q (U i) (K i) (t i) (c i)) ∧
    (Pairwise fun i j => ∀ ξ ∈ K i ∩ K j, t i ξ ≠ t j ξ) ∧ μ ≤ ∑ i, c i * (volume (K i)).toReal

def HasViscosityMass (Z : PeriodRepresentation n) (w : ComplexVec n × ℂ → ℝ) (μ : ℝ) : Prop :=
  HasWeightedChartVolume Z μ fun U _ t c => isViscosityMongeAmpereBound U c fun ξ => w (ξ, t ξ)

def HasPointwiseLeviMass (Z : PeriodRepresentation n) (W : ComplexVec n × ℂ → ℝ) (μ : ℝ) : Prop :=
  HasWeightedChartVolume Z μ fun _ K t c => ∀ y ∈ K, hasMongeAmpereLowerBound c (fun ξ => W (ξ, t ξ)) y

def HasLocalLeviMatrixLowerBound (Z : PeriodRepresentation n) (W : ComplexVec n × ℂ → ℝ) (μ : ℝ) : Prop :=
  HasWeightedChartVolume Z μ fun U _ t c => ∃ P : Matrix (Fin n) (Fin n) ℂ, c ≤ ‖P.det‖ ^ 2 ∧
    ∀ y ∈ U, ∀ v, normSq2 (P *ᵥ v) ≤ leviForm2 (fun ξ => W (ξ, t ξ)) y v

def IsIndependentWeightedFamily (Z : PeriodRepresentation n) (a : ℕ) (W : ComplexVec n × ℂ → ℝ) {k : ℕ} (h : Fin k → ComplexVec n × ℂ → ℂ) : Prop :=
  (∀ i, Z.isHolomorphicOnBranches (h i) ∧ Z.hasUniformWeightedMassBound a (fun p => W p + Real.log (1 + normSq2 p.1)) (h i)) ∧
    ∀ c : Fin k → ℂ, (∀ p ∈ Z.periodPoints2, ∑ i, c i * h i p = 0) → c = 0

def RealComplexDeterminantIdentity : Prop := ∀ (n : ℕ) (L : ComplexVec n →L[ℂ] ComplexVec n),
  (L.restrictScalars ℝ).det = ‖(Matrix.of fun j => L (restrictToVar j)).det‖ ^ 2

def PolynomialNullityAndBallVolume : Prop := ∀ n : ℕ, (∀ f : MvPolynomial (Fin n) ℂ, f ≠ 0 → volume {y | MvPolynomial.eval y f = 0} = 0) ∧
  ∀ (y : ComplexVec n) (r : ℝ), 0 < r → volume (ball y r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n)

def ChartBranchUniqueness : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n) (U V S : Set (ComplexVec n)) (t u : ComplexVec n → ℂ), Z.IsLocalSection U t →
  Z.IsLocalSection V u → IsPreconnected S → S ⊆ U ∩ V → ∀ y ∈ S, t y = u y → EqOn t u S

def JointMollificationSmoothness : Prop := ∀ (n : ℕ) (Ω : Set (ComplexVec n)) (w ρ : ComplexVec n → ℝ), IsOpen Ω → IsExpBounded2 Ω w → isRadialMollifier ρ →
  ∀ (y : ComplexVec n) (s : ℝ), 0 < s → closedBall y s ⊆ Ω →
    ContDiffAt ℝ ∞ (fun p : ComplexVec n × ℝ => convolve ρ p.2 w p.1) (y, s)

def JointMollificationLeviNonneg : Prop := ∀ (n : ℕ) (Ω : Set (ComplexVec n)) (w ρ : ComplexVec n → ℝ), IsOpen Ω → isPlurisubharmonic Ω w → isRadialMollifier ρ →
  ∀ (y : ComplexVec n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω → ∀ v,
    0 ≤ leviForm2 (fun p : ComplexVec n × ℂ => convolve ρ ‖p.2‖ w p.1) (y, s) v

def JointMollificationTraceBound : Prop := ∀ (n : ℕ) (Ω : Set (ComplexVec n)) (w ρ : ComplexVec n → ℝ) (c : ℝ), IsOpen Ω → isPlurisubharmonic Ω w → isRadialMollifier ρ →
  isViscosityMongeAmpereBound Ω c w → ∀ (y : ComplexVec n) (s : ℂ), s ≠ 0 → closedBall y ‖s‖ ⊆ Ω →
    ∀ (M : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ), 1 < c * ‖M.det‖ ^ 2 →
      (n : ℝ) / 2 ≤ ∑ j, leviForm2 (fun p : ComplexVec n × ℂ => convolve ρ ‖p.2‖ w p.1) (y, s) (M j, μ j)

def SmoothMinimumAndLeviLift : Prop := ∀ (n : ℕ) (U : Set (ComplexVec n)) (a : ComplexVec n → ℝ) (G : ComplexVec n × ℝ → ℝ), IsOpen U →
  ContinuousOn a U → (∀ y ∈ U, (∀ σ < a y, ContDiffAt ℝ ∞ G (y, σ) ∧ 0 < deriv (deriv fun x => G (y, x)) σ) ∧
    ∃ σ < a y, IsMinOn (fun x => G (y, x)) (Iio (a y)) σ) →
  ContDiffOn ℝ ∞ (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) U ∧ ∀ y ∈ U, ∃ σ < a y, ∀ v, ∃ μ : ℂ,
    leviForm2 (fun y => sInf ((fun x => G (y, x)) '' Iio (a y))) y v =
      leviForm2 (fun p : ComplexVec n × ℂ => G (p.1, p.2.re)) (y, σ) (v, μ)

def PenalizedMollificationEstimates : Prop := ∀ (n : ℕ) (Ω U : Set (ComplexVec n)) (w ρ a : ComplexVec n → ℝ) (τ : ℝ), IsOpen Ω → IsOpen U →
  isPlurisubharmonic Ω w → isRadialMollifier ρ → 0 < τ → ContDiffOn ℝ ∞ a U →
  (∀ y ∈ U, closedBall y (Real.exp (a y)) ⊆ Ω ∧ ∀ v, leviForm2 a y v ≤ 0) →
  ContDiffOn ℝ ∞ (penalizedMollification ρ τ a w) U ∧ ∀ y ∈ U, (∀ v, 0 ≤ leviForm2 (penalizedMollification ρ τ a w) y v) ∧
    (∀ b, (∀ z ∈ closedBall y (Real.exp (a y)), w z ≤ b) → penalizedMollification ρ τ a w y ≤ b - τ * (a y - 1)) ∧
    ∀ c, isViscosityMongeAmpereBound Ω c w → hasMongeAmpereLowerBound (c / 2 ^ n) (penalizedMollification ρ τ a w) y

def PeriodWeightRegularization : Prop := ∀ (n N e b : ℕ) (Z : PeriodRepresentation n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : ComplexVec n × ℂ → ℝ) (a A μ τ : ℝ), 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.additional_joint_input_proof ^ e) → Z.isViscosityPshOnBranches w →
  (∀ p ∈ Z.periodPoints2, w p ≤ A + a * Real.log (1 + normSq2 p.1) - b * Real.log (normSq2 (Z.normalizedPolynomialEval X e p))) → HasViscosityMass Z w μ →
  ∃ (W : ComplexVec n × ℂ → ℝ) (A' : ℝ), SmoothPlurisubharmonicWeight Z W ∧ HasPointwiseLeviMass Z W (μ / 2 ^ n) ∧
    ∀ p ∈ Z.periodPoints2, W p ≤ A' + (a + τ) * Real.log (1 + normSq2 p.1) - b * Real.log (normSq2 (Z.normalizedPolynomialEval X e p))

def LocalLeviMatrixLowerBound : Prop := ∀ (n : ℕ) (f : ComplexVec n → ℝ) (y : ComplexVec n) (c : ℝ), 0 < n → 0 < c → ContDiffAt ℝ 2 f y →
  hasMongeAmpereLowerBound c f y → ∃ P : Matrix (Fin n) (Fin n) ℂ, c / 2 ≤ ‖P.det‖ ^ 2 ∧ ∀ᶠ z in 𝓝 y, ∀ v, normSq2 (P *ᵥ v) ≤ leviForm2 f z v

def LeviLowerBoundAtQuarterMass : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n) (W : ComplexVec n × ℂ → ℝ) (μ : ℝ), 0 < n → SmoothPlurisubharmonicWeight Z W → HasPointwiseLeviMass Z W μ →
  HasLocalLeviMatrixLowerBound Z W (μ / 4)

def CompactLinearPackingBound : Prop := ∀ (n : ℕ) (K : Set (ComplexVec n)) (P : Matrix (Fin n) (Fin n) ℂ) (δ : ℝ), IsCompact K → 0 < δ →
  ∃ (k : ℕ) (y : Fin k → ComplexVec n), (∀ i, y i ∈ K) ∧ (Pairwise fun i j => δ ≤ ‖P *ᵥ (y i - y j)‖) ∧
    ‖P.det‖ ^ 2 * (volume K).toReal ≤ k * (Real.pi * δ ^ 2) ^ n

def TruncatedLogPerturbation : Prop := ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), Continuous (truncatedLogPerturbation ε) ∧ (∀ x ≥ 0, truncatedLogPerturbation ε x ≤ 0) ∧
  ∀ (n : ℕ) (U : Set (ComplexVec n)) (W : ComplexVec n → ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (y : ComplexVec n) (N : ℝ), IsOpen U →
    0 ≤ N → ContDiffOn ℝ ∞ W U → (∀ ξ ∈ U, ∀ v, N * normSq2 (P *ᵥ v) ≤ leviForm2 W ξ v) →
      isViscosityPsh U fun ξ => W ξ + N * truncatedLogPerturbation ε (normSq2 (P *ᵥ (ξ - y)))

def IsSeparatedLeviChartFamily (Z : PeriodRepresentation n) (W : ComplexVec n × ℂ → ℝ) {k : ℕ} (U : Fin k → Set (ComplexVec n)) (t : Fin k → ComplexVec n → ℂ)
    (y : Fin k → ComplexVec n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i, Z.IsLocalSection (U i) (t i) ∧ (P i).det ≠ 0 ∧ {ξ | normSq2 (P i *ᵥ (ξ - y i)) ≤ 1} ⊆ U i ∧
    ∀ ξ ∈ U i, ∀ v, (n + 1) * normSq2 (P i *ᵥ v) ≤ leviForm2 (fun ζ => W (ζ, t i ζ)) ξ v) ∧
  Pairwise fun i j => ∀ ξ ∈ U i ∩ U j, t i ξ ≠ t j ξ

def ChartPerturbationGluing : Prop := ∀ (n k : ℕ) (Z : PeriodRepresentation n) (W : ComplexVec n × ℂ → ℝ) (U : Fin k → Set (ComplexVec n))
  (t : Fin k → ComplexVec n → ℂ) (y : Fin k → ComplexVec n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ), SmoothPlurisubharmonicWeight Z W →
  IsSeparatedLeviChartFamily Z W U t y P → ∀ ε ∈ Ioc (0 : ℝ) (1 / 3), ∃ w, Z.isViscosityPshOnBranches w ∧ (∀ p, w p ≤ W p) ∧
    ∀ i, ∀ ξ ∈ U i, w (ξ, t i ξ) = W (ξ, t i ξ) + (n + 1) * truncatedLogPerturbation ε (normSq2 (P i *ᵥ (ξ - y i)))

def WeightedHolomorphicApproximation : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n), ∃ a : ℕ, ∀ (U : Set (ComplexVec n)) (t : ComplexVec n → ℂ) (y₀ : ComplexVec n)
  (r : ℝ), Z.IsLocalSection U t → closedBall y₀ r ⊆ U → ∃ C : NNReal, ∀ (w : ComplexVec n × ℂ → ℝ) (g : ComplexVec n → ℂ),
    Z.isViscosityPshOnBranches w → isTestFunctionOn (ball y₀ r) g → ∃ h, Z.isHolomorphicOnBranches h ∧
      Z.hasUniformWeightedMassBound a (fun p => w p + Real.log (1 + normSq2 p.1)) h ∧ ∀ V u, Z.IsLocalSection V u →
        mass2 V (fun ξ => Z.scaledEvalPower a ξ * ‖{ζ | u ζ = t ζ}.indicator g ξ - h (ξ, u ξ)‖ ^ 2)
            (fun ξ => w (ξ, u ξ) + Real.log (1 + normSq2 ξ)) ≤
          C * mass2 (ball y₀ r) (fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j))
            (fun ξ => w (ξ, t ξ) + Real.log (1 + normSq2 ξ))

def IndependentFamilyFromLeviCharts : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n), ∃ a : ℕ, ∀ (k : ℕ) (W : ComplexVec n × ℂ → ℝ)
  (U : Fin k → Set (ComplexVec n)) (t : Fin k → ComplexVec n → ℂ) (y : Fin k → ComplexVec n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
    SmoothPlurisubharmonicWeight Z W → IsSeparatedLeviChartFamily Z W U t y P → ∃ h : Fin k → ComplexVec n × ℂ → ℂ, IsIndependentWeightedFamily Z a W h

def AsymptoticLeviChartPacking : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n) (W : ComplexVec n × ℂ → ℝ) (μ : ℝ), SmoothPlurisubharmonicWeight Z W → HasLocalLeviMatrixLowerBound Z W μ →
  ∀ᶠ m : ℕ in atTop, SmoothPlurisubharmonicWeight Z (fun p => m * W p) ∧ ∃ (k : ℕ) (U : Fin k → Set (ComplexVec n))
    (t : Fin k → ComplexVec n → ℂ) (y : Fin k → ComplexVec n) (P : Fin k → Matrix (Fin n) (Fin n) ℂ),
      IsSeparatedLeviChartFamily Z (fun p => m * W p) U t y P ∧ μ * m ^ n ≤ k * (30 * (n + 1)) ^ n

def IndependentPolynomialSectionBound : Prop := ∀ (n N e b : ℕ) (Z : PeriodRepresentation n) (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ))
  (w : ComplexVec n × ℂ → ℝ) (a A μ τ : ℝ), 0 < n → 0 ≤ a → 0 < τ → X 0 = Polynomial.C (Z.additional_joint_input_proof ^ e) → Z.isViscosityPshOnBranches w →
  (∀ p ∈ Z.periodPoints2, w p ≤ A + a * Real.log (1 + normSq2 p.1) - b * Real.log (normSq2 (Z.normalizedPolynomialEval X e p))) → HasViscosityMass Z w μ →
  ∃ E : ℕ, ∀ᶠ m : ℕ in atTop, ∃ (k : ℕ) (S : Fin k → Polynomial (MvPolynomial (Fin n) ℂ)),
    μ * m ^ n ≤ k * (240 * (n + 1)) ^ n ∧ LinearIndependent ℂ S ∧ ∀ i, (S i).natDegree < Z.eqn.natDegree ∧ ∃ B : ℝ,
      ∀ p ∈ Z.periodPoints2, ‖evalAt4 (S i) p‖ ^ 2 * normSq2 (Z.normalizedPolynomialEval X e p) ^ (b * m) ≤ B * (1 + normSq2 p.1) ^ (⌈m * (a + τ)⌉₊ + E)

def ViscosityMassFromJacobian : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n) (w : ComplexVec n × ℂ → ℝ) (η : ComplexVec n × ℂ → ComplexVec n) (Q : Set (ComplexVec n))
  (κ : ℝ), 0 < κ → IsOpen Q → Q ⊆ η '' Z.periodPoints2 → (∀ j, Z.isHolomorphicOnBranches fun p => η p j) →
  (∀ U t, Z.IsLocalSection U t → (∀ ξ ∈ U, η (ξ, t ξ) ∈ Q) → ∀ ξ ∈ U,
    viscosityLeviBoundAt (κ * complexJacobianNormSq (fun ζ => η (ζ, t ζ)) ξ) (fun ζ => w (ζ, t ζ)) ξ) → HasViscosityMass Z w (κ * (volume Q).toReal / 4)

def ChartBranchUniquenessStep : Prop := RootMonodromy → ChartBranchUniqueness
def JointMollificationLeviNonnegStep : Prop := leviFormCalculus → diskGreenFormulas → JointMollificationSmoothness → JointMollificationLeviNonneg
def JointMollificationTraceBoundStep : Prop := leviFormCalculus → viscosityPshEquivalence → viscosityMeanValueInequality → JointMollificationSmoothness → JointMollificationTraceBound
def PenalizedMollificationStep : Prop := leviFormCalculus → mollifierRegularizesPsh → JointMollificationSmoothness → JointMollificationLeviNonneg → JointMollificationTraceBound → SmoothMinimumAndLeviLift → PenalizedMollificationEstimates
def PeriodWeightRegularizationStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → viscosityPshEquivalence → mollifierRegularizesPsh → RootMonodromy → ChartBranchUniqueness → PenalizedMollificationEstimates → PeriodWeightRegularization
def LocalLeviMatrixLowerBoundStep : Prop := leviFormCalculus → mongeAmpereLeviBounds → LocalLeviMatrixLowerBound
def QuarterMassLeviBoundReduction : Prop := LocalLeviMatrixLowerBound → LeviLowerBoundAtQuarterMass
def CompactLinearPackingFromVolumeBounds : Prop := RealComplexDeterminantIdentity → PolynomialNullityAndBallVolume → CompactLinearPackingBound
def TruncatedLogPerturbationStep : Prop := leviFormCalculus → GramExistenceAndDeterminantChange → TruncatedLogPerturbation
def ChartPerturbationGluingStep : Prop := ChartBranchUniqueness → TruncatedLogPerturbation → ChartPerturbationGluing
def WeightedHolomorphicApproximationStep : Prop := leviFormCalculus → holomorphicMeanValueAndMontel → viscosityPshEquivalence → hormanderEstimateWithPshWeight → RootMonodromy → HolomorphicRootNeighborhood → WeightedHolomorphicApproximation
def IndependentWeightedFamilyReduction : Prop := holomorphicMeanValueAndMontel → PolynomialNullityAndBallVolume → ChartPerturbationGluing → WeightedHolomorphicApproximation → IndependentFamilyFromLeviCharts
def ScaledChartPackingStep : Prop := CompactLinearPackingBound → AsymptoticLeviChartPacking
def IndependentPolynomialSectionStep : Prop := LowerDegreeGradientBound → polynomialGrowthRepresentation → PeriodWeightRegularization → LeviLowerBoundAtQuarterMass → AsymptoticLeviChartPacking → IndependentFamilyFromLeviCharts →
  IndependentPolynomialSectionBound
def ViscosityMassFromJacobianStep : Prop := holomorphicMeanValueAndMontel → RootMonodromy → RealComplexDeterminantIdentity → ViscosityMassFromJacobian

end ArithmeticCore.Brody2
