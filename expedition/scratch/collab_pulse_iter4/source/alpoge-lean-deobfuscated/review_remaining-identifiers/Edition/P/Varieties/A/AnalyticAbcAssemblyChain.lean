/- Reading edition
Defines analytic statements on weighted L² solvability, compactness of holomorphic
families, weighted section existence and division, and packages implications combining
them with an abc input into logarithmic tensor results.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.A.AlgebraicOrLogFormsAlternative

noncomputable section

open MvPolynomial Metric Filter Topology ArithmeticCore ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2

def ExpSubharmonicHessianBound : Prop := ∀ (p : ℕ) (w ψ : ComplexVec p → ℝ) (y v : ComplexVec p) (κ : ℝ), ContDiffAt ℝ 2 ψ y → IsLocalMax (w - ψ) y →
  SmoothHypersurfaces2.HasLogSupport (fun t => Real.exp (w (y + t • v))) 0 κ → κ ≤ leviForm2 ψ y v

def logDistanceWeight2 {n : ℕ} (l : ℝ) (y : ComplexVec n) (q : ComplexVec n × ℂ) : ℝ := l * Real.log (1 + normSq2 (q.1 - y))

open Classical in
def WeightedL2Solvability : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n), ∃ a : ℕ, ∀ (U : Set (ComplexVec n)) (t : ComplexVec n → ℂ) (y : ComplexVec n) (r : ℝ),
  Z.IsLocalSection U t → closedBall y r ⊆ U → ∃ C : NNReal, ∀ (w : ComplexVec n × ℂ → ℝ) (l : ℝ) (g : ComplexVec n → ℂ),
    Z.isViscosityPshOnBranches w → 1 ≤ l → isTestFunctionOn (ball y r) g → ∃ h, Z.isHolomorphicOnBranches h ∧ ∀ U' t', Z.IsLocalSection U' t' →
      mass2 U' (fun ξ => Z.scaledEvalPower a ξ * ‖(if t' ξ = t ξ then g ξ else 0) - h (ξ, t' ξ)‖ ^ 2)
          (fun ξ => w (ξ, t' ξ) + logDistanceWeight2 l y (ξ, t' ξ)) ≤
        C * mass2 (ball y r) (fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j)) fun ξ => w (ξ, t ξ) + logDistanceWeight2 l y (ξ, t ξ)

def IsAdmissibleExtension {n : ℕ} (Z : PeriodRepresentation n) (W : ComplexVec n × ℂ → ℝ) : Prop := (∀ q ∈ Z.periodPoints2, 0 ≤ W q) ∧ (∃ q ∈ Z.periodPoints2, 0 < W q) ∧
  (∀ U t, Z.IsLocalSection U t → ContinuousOn (fun ξ => W (ξ, t ξ)) U) ∧ ∀ ε > 0, Z.isViscosityPshOnBranches fun q => Real.log (max (W q) ε)

def NormalFamilyCompactness : Prop := ∀ (n : ℕ) (Z : PeriodRepresentation n) (h : ℕ → ComplexVec n × ℂ → ℂ), (∀ i, Z.isHolomorphicOnBranches (h i)) →
  (∀ U t, Z.IsLocalSection U t → ∀ y ∈ U, ∃ r > 0, ∃ B : NNReal, ∀ i, mass2 (ball y r) (fun ξ => ‖h i (ξ, t ξ)‖ ^ 2) 0 ≤ B) →
    ∃ (f : ComplexVec n × ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ Z.isHolomorphicOnBranches f ∧
      ∀ q ∈ Z.periodPoints2, Tendsto (fun i => h (σ i) q) atTop (𝓝 (f q))

def WeightedSectionExistence : Prop := ∀ (n m : ℕ) (Z : PeriodRepresentation n) (W : ComplexVec n × ℂ → ℝ), IsAdmissibleExtension Z W → ∃ (a l : ℕ) (h : ComplexVec n × ℂ → ℂ)
  (B : NNReal), Z.isHolomorphicOnBranches h ∧ (∃ q ∈ Z.periodPoints2, h q ≠ 0) ∧ ∀ ε > 0, ∀ U t, Z.IsLocalSection U t →
    mass2 U (fun ξ => Z.scaledEvalPower a ξ * ‖h (ξ, t ξ)‖ ^ 2)
      (fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) + l * Real.log (1 + normSq2 ξ)) ≤ B

def VanishingSectionDivision : Prop := ∀ (n c : ℕ) (Z : PeriodRepresentation n) (W : ComplexVec n × ℂ → ℝ) (π : ComplexVec n × ℂ → ℂ) (B : ℝ), IsAdmissibleExtension Z W →
  (∀ U t, Z.IsLocalSection U t → ∀ y ∈ U, W (y, t y) = 0 → ∃ C : ℝ, ∀ᶠ ξ in 𝓝 y, W (ξ, t ξ) ≤ C * ‖ξ - y‖) →
  (∀ q ∈ Z.periodPoints2, (1 + ‖π q‖ ^ 2) * W q * ‖eval q.1 Z.additional_joint_input_proof‖ ^ c ≤ B * (1 + normSq2 q.1) ^ c) →
    ∃ S, (∃ q ∈ Z.periodPoints2, evalAt4 S q ≠ 0) ∧ (∀ q ∈ Z.periodPoints2, W q = 0 → evalAt4 S q = 0) ∧
      (Z.isHolomorphicOnBranches π → (∀ q ∈ Z.periodPoints2, 0 < W q) → ∃ S', ∀ q ∈ Z.periodPoints2, evalAt4 S' q = evalAt4 S q * π q)

def PeriodParametrizationExists : Prop := forAllComplexDifferentialModels fun _ _ _ p _ A τ _ _ y => ∀ g₀ : A, g₀ ≠ 0 → ∃ (Z : PeriodRepresentation p)
  (ev : ComplexVec p × ℂ → A →ₐ[ℂ] ℂ) (g₁ : A) (B : ℝ) (c : ℕ), g₁ ≠ 0 ∧
    (∀ q ∈ Z.periodPoints2, ev q g₀ ≠ 0 ∧ ∀ i, ‖ev q (y i)‖ * ‖eval q.1 Z.additional_joint_input_proof‖ ≤ B * (1 + normSq2 q.1) ^ c) ∧
    (∀ U t, Z.IsLocalSection U t → IsLocalSection τ U fun w => ev (w, t w)) ∧ (∀ φ : A →ₐ[ℂ] ℂ, φ g₁ ≠ 0 → ∃ q ∈ Z.periodPoints2, ev q = φ) ∧
    ∀ S, ∃ f g : A, g ≠ 0 ∧ (∀ q ∈ Z.periodPoints2, ev q f = ev q g * evalAt4 S q) ∧ (f = 0 → ∀ q ∈ Z.periodPoints2, evalAt4 S q = 0)

structure ExplicitEstimateStatements : Prop extends SmoothHypersurfaces2.ArithBounds where
  baseConsequence : viscosityPshEquivalence
  independentInput2 : viscosityMeanValueInequality
  intermediate_condition : hormanderEstimateWithPshWeight
  baseComparison : HolomorphicRootNeighborhood
  pointwise : LowerDegreeGradientBound
  paired_pointwise_condition : polynomialGrowthRepresentation
  right_terminal_step : SmoothHypersurfaces2.AnalyticPeriodChartExistence

structure AbcReductionSteps : Prop where
  resolve : ExplicitEstimateStatements → SmoothChartCoverExists
  baseData3 : ExplicitEstimateStatements → SmoothHypersurfaces2.DerivationCriteria → LogDerivativeUnitCover
  ofAbc : ExplicitEstimateStatements → ExpSubharmonicHessianBound
  ofJacobianPower : ExplicitEstimateStatements → IsNegligible → ExpSubharmonicHessianBound → meanValueBoundOffHypersurface
  firstOfAbc : ExplicitEstimateStatements → WeightedL2Solvability
  secondOfAbc : ExplicitEstimateStatements → NormalFamilyCompactness
  combineInputs4 : ExplicitEstimateStatements → WeightedL2Solvability → NormalFamilyCompactness → WeightedSectionExistence
  ofCombinedBound : ExplicitEstimateStatements → WeightedSectionExistence → VanishingSectionDivision
  finalOfAbc : ExplicitEstimateStatements → PeriodParametrizationExists
  assemble5 : LocalAnalyticChartExists → chartNonvanishingDensity → ExpSubharmonicHessianBound → VanishingSectionDivision → PeriodParametrizationExists → weightedAnalyticRationality

theorem log_tensor_results_of_abc (o : DirectionsIncluded) (u : UniformBoundInputs) (q : FoundationalImplications) (hWitness : ExistsIteratedDerivativeModel) (z : ExplicitEstimateStatements) (y : AbcReductionSteps) : logTensorOfPotentialGoodReduction ∧ projectiveIdealLogTensorExistence :=
  log_tensor_and_existence o u q hWitness (y.resolve z) (y.ofJacobianPower z (q.null o) (y.ofAbc z)) (y.assemble5 (q.comparisonData2 o) (q.directionInput o)
    (y.ofAbc z) (y.ofCombinedBound z (y.combineInputs4 z (y.firstOfAbc z) (y.secondOfAbc z))) (y.finalOfAbc z))
    (y.baseData3 z o.latticeInput)

end ProjectiveVarieties2
