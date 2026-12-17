/- Reading edition
Defines the regularity, growth, coordinate change and cusp estimates required for finite
covers and assembles their implications into a common package of estimates.
-/

import P.GeometricBounds.W.WeightedExtensionAndPositivityInputs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

def HolomorphicZeroSetProperties : Prop := ∀ (n : ℕ) (O : Set (ComplexVec n)) (h : ComplexVec n → ℂ), IsOpen O → IsPreconnected O →
  DifferentiableOn ℂ h O → (∃ ξ ∈ O, h ξ ≠ 0) → O ⊆ closure {ξ ∈ O | h ξ ≠ 0} ∧ volume {ξ ∈ O | h ξ = 0} = 0 ∧
    IsPreconnected {ξ ∈ O | h ξ ≠ 0}

def Liouville : Prop := ∀ (n m : ℕ) (Δ : MvPolynomial (Fin n) ℂ) (f : ComplexVec n → ℂ) (C : ℝ), Δ ≠ 0 →
  DifferentiableOn ℂ f {ξ | MvPolynomial.eval ξ Δ ≠ 0} →
  (∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → ‖f ξ‖ ^ 2 ≤ C * (1 + normSq2 ξ) ^ m) → ∃ Q : MvPolynomial (Fin n) ℂ,
    Q.totalDegree ≤ m ∧ ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 → f ξ = MvPolynomial.eval ξ Q

def PolynomialLocalVariationBound : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c > (0 : ℝ), ∀ ξ,
  c * ‖MvPolynomial.eval ξ Δ‖ ≤ (1 + normSq2 ξ) ^ Δ.totalDegree ∧
    ∀ ζ ∈ closedBall ξ (c * ‖MvPolynomial.eval ξ Δ‖ / (1 + normSq2 ξ) ^ Δ.totalDegree),
      2 * ‖MvPolynomial.eval ζ Δ - MvPolynomial.eval ξ Δ‖ ≤ ‖MvPolynomial.eval ξ Δ‖

def RegularFunctionPolynomialFacts : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n), U.IsFiniteCover →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.IsRegularFunction fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.IsRegularFunction f → U.IsRegularFunction g → U.IsRegularFunction (f + g) ∧ U.IsRegularFunction (f * g)) ∧
  (∀ f g, U.IsRegularFunction f → EqOn f g U.Ω → U.IsRegularFunction g) ∧
  ∀ f, U.IsRegularFunction f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.stableLead ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)

def RegularFamilyLowerBound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (r : ℕ) (W : Fin r → X → ℂ),
  U.IsFiniteCover → (∀ i, U.IsRegularFunction (W i)) → (∀ x ∈ U.Ω, 0 < exists_lattice_matrix_factorization W x) → ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a ≤ C * (1 + normSq2 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) * exists_lattice_matrix_factorization W x

def ExteriorDiscGrowthBound : Prop := ∀ (T : Finset ℂ) (u : ℂ → ℝ) (m : ℕ) (b C : ℝ), (∀ s ∈ T, 1 < ‖s‖) →
  (∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = exists_lattice_matrix_factorization f z) →
  (∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) → (∀ s, ‖s‖ = 1 → u s ≤ b) → ∀ s ∉ T, 1 ≤ ‖s‖ → u s ≤ b * ‖s‖ ^ (2 * m)

def LocalWeightOscillation : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (B : X → ℝ), U.IsFiniteCover →
  U.IsLogSumOfSquares B → ∃ (a : ℕ) (c : ℝ), 0 < c ∧ ∀ ξ r σ, U.IsLocalSection (ball ξ r) σ →
    r ≤ c * (‖MvPolynomial.eval ξ U.Δ‖ / (1 + normSq2 ξ) ^ (U.Δ.totalDegree + 1)) ^ a →
      ∀ ζ ∈ ball ξ r, |B (σ ζ) - B (σ ξ)| ≤ 1

def RatioDependenceAndSeparability : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (h : X → ℂ), U.IsConnectedFiniteCover →
  U.IsRegularFunction h → (∀ f : Fin (n + 1) → X → ℂ, (∀ i, U.IsRegularFunction (f i)) → ¬ U.Indep f h) ∧
  ∀ (f : Fin n → X → ℂ) (g g' : X → ℂ), (∀ i, U.IsRegularFunction (f i)) → U.Indep f h → U.IsRegularFunction g → U.IsRegularFunction g' →
    (∃ x ∈ U.Ω, g' x ≠ 0) → ∃ Q : Polynomial (MvPolynomial (Fin n) ℂ),
      (∀ x ∈ U.Ω, h x ≠ 0 → g' x ≠ 0 → Q.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) = 0) ∧
      ∃ x ∈ U.Ω, h x ≠ 0 ∧ g' x ≠ 0 ∧ Q.derivative.eval₂ (MvPolynomial.eval fun i => f i x / h x) (g x / g' x) ≠ 0

def RegularCoordinateDerivatives : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (f : X → ℂ), U.IsFiniteCover →
  U.IsRegularFunction f → ∃ D : Fin n → X → ℂ, (∀ j, U.IsRegularFunction (D j)) ∧ ∀ O σ, U.IsLocalSection O σ → ∀ ξ ∈ O, ∀ j,
    fderiv ℂ (f ∘ σ) ξ (Pi.single j 1) = D j (σ ξ)

def withDomain {X : Type} {n : ℕ} (U V : BranchedDomain X n) : BranchedDomain X n := ⟨V.Ω, U.p, U.Δ⟩

def CoordinateChangeTransfer : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : BranchedDomain X n) (J : X → ℂ), U.IsConnectedFiniteCover →
  U.IsLeadingScaledAuto V J → V.IsConnectedFiniteCover ∧ U.Ω ⊆ closure V.Ω ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.IsCoveringOfDegree π d → V.IsCoveringOfDegree π d ∧
    π ⁻¹' U.Ω ⊆ closure (π ⁻¹' V.Ω) ∧ (∀ f, ((withDomain U V).pull π).IsRegularAlong f ↔ (V.pull π).IsRegularAlong f) ∧
      ∀ f, (U.pull π).IsRegularFunction f → (V.pull π).IsRegularFunction f

def JacobianMassFormula : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : BranchedDomain X n) (J : X → ℂ), U.IsConnectedFiniteCover →
  U.IsLeadingScaledAuto V J → ∀ g : X → ℝ≥0∞, ContinuousOn g V.Ω → V.mass2 g = U.mass2 fun x => ‖J x‖ₑ ^ 2 * g x

def PuncturedDiskCoverDecomposition : Prop := ∀ (Y : Type) [TopologicalSpace Y] (q : Y → ℂ) (r : ℝ), 0 < r →
  IsCoveringMapOn q (ball 0 r \ {0}) → (∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) →
    ∃ (k : ℕ) (e : Fin k → ℕ) (σ : Fin k → ℂ → Y), (∀ i, 0 < e i ∧ ContinuousOn (σ i) (puncturedRootDisc (e i) r) ∧
      ∀ s ∈ puncturedRootDisc (e i) r, q (σ i s) = s ^ e i) ∧
      ∀ x, q x ∈ ball (0 : ℂ) r \ {0} → ∃! z : Fin k × ℂ, z.2 ∈ puncturedRootDisc (e z.1) r ∧ σ z.1 z.2 = x

def CuspMassCriterion : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.IsFiniteCover → C.HasCuspCharts β e σ r →
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.mass2 (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in puncturedRootDisc (e i) (r / 2), g (σ i s) * ‖deriv (puiseuxCoord (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def CuspGrowthAndDegree : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.IsFiniteCover → C.HasCuspCharts β e σ r →
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, HasLogGrowth (σ i) φ (a i)) → C.HasLogarithmicFiberSumGrowth φ (-∑ i, a i)) ∧
  ∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.indexWeight

def ZeroLocusFromCountingAndExtension : Prop := HyperbolicInputs → L2RiemannExtension → HolomorphicZeroSetProperties

def L2ExtensionFromCounting : Prop := HyperbolicInputs → L2RiemannExtension

def ChartFactsFromZeroLocus : Prop := HolomorphicZeroSetProperties → BranchedDomainBasicProperties

def MeasureAndSpanFromChartFacts : Prop := BranchedDomainBasicProperties → MeasureAndSpanFacts

def ChartDerivativeImpliesCompatibility : Prop := BranchedDomainBasicProperties → CoverPullbackProperties

def LiouvilleOfCountingAndRemovability : Prop := HyperbolicInputs → HolomorphicZeroSetProperties → L2RiemannExtension → Liouville

def RegularPolynomialFactsFromLiouville : Prop := BranchedDomainBasicProperties → Liouville → RegularFunctionPolynomialFacts

def FamilyLowerBoundFromLiouville : Prop := BranchedDomainBasicProperties → Liouville → RegularFunctionPolynomialFacts → RegularFamilyLowerBound

def RegularFactsFromFamilyLowerBound : Prop := BranchedDomainBasicProperties → RegularFunctionPolynomialFacts → RegularFamilyLowerBound → RegularFunctionFacts

def RigidityFromZeroLocusAndCharts : Prop := HolomorphicZeroSetProperties → BranchedDomainBasicProperties → GenericSliceProperties

def ReductionFromFrameRigidity : Prop := GenericSliceProperties → GenericLineFacts

def SectionGrowthFromExteriorBound : Prop := BranchedDomainBasicProperties → ExteriorDiscGrowthBound → SectionGrowthBound

def OscillationFromFamilyLowerBound : Prop := HyperbolicInputs → BranchedDomainBasicProperties → PolynomialLocalVariationBound → RegularFamilyLowerBound → LocalWeightOscillation

def PointwiseOfCountingAndLocalBounds : Prop := HyperbolicInputs → BranchedDomainBasicProperties → PolynomialLocalVariationBound → LocalWeightOscillation → DiscriminantPowerBoundedness

def FilteredMultiplicityBoundOfCounting : Prop := HyperbolicInputs → BranchedDomainBasicProperties → JetVanishingFiniteCodim

def ReductionFromSectionAndPointBounds : Prop := BranchedDomainBasicProperties → MeasureAndSpanFacts → RegularFunctionFacts → SectionGrowthBound → DiscriminantPowerBoundedness → JetVanishingFiniteCodim → SectionDimensionBounds

def AlgebraicityFromRegularPolynomials : Prop := BranchedDomainBasicProperties → RegularFunctionPolynomialFacts → RatioDependenceAndSeparability

def RegularDerivativesFromDegreeBalance : Prop := HyperbolicInputs → BranchedDomainBasicProperties → PolynomialLocalVariationBound → RegularCoordinateDerivatives

def CoordinateTransferFromCoverFacts : Prop := HyperbolicInputs → HolomorphicZeroSetProperties → BranchedDomainBasicProperties → CoverPullbackProperties → RegularFunctionFacts → CoordinateChangeTransfer

def JacobianMassFromCoordinateTransfer : Prop := BranchedDomainBasicProperties → MeasureAndSpanFacts → CoordinateChangeTransfer → JacobianMassFormula

def ScaledAutoGroupoidOfPrerequisites : Prop := BranchedDomainBasicProperties → MeasureAndSpanFacts → CoverPullbackProperties → L2RiemannExtension → CoordinateChangeTransfer → JacobianMassFormula → ScaledAutoGroupoidProperties

def CoordinateChangeFromDerivatives : Prop := HyperbolicInputs → BranchedDomainBasicProperties → RegularFunctionFacts → RatioDependenceAndSeparability → RegularCoordinateDerivatives → CoordinateChangeExists

def ReductionFromCoordinateChange : Prop := BranchedDomainBasicProperties → RegularFunctionFacts → RatioDependenceAndSeparability → CoordinateChangeExists → NormComparableCoordinates

def CuspChartsFromPuncturedDiscCovers : Prop := PuncturedDiskCoverDecomposition → CuspChartsExist

def CuspMassFromMeasureFacts : Prop := BranchedDomainBasicProperties → MeasureAndSpanFacts → CuspMassCriterion

def CuspGrowthAndDegreeFromChartFacts : Prop := BranchedDomainBasicProperties → CuspGrowthAndDegree

def CuspFactsFromMassGrowthAndDegree : Prop := BranchedDomainBasicProperties → CuspMassCriterion → CuspGrowthAndDegree → CuspChartFacts

def ReductionFromCuspChartsAndRegularity : Prop := BranchedDomainBasicProperties → CoverPullbackProperties → RegularFunctionFacts → CuspChartsExist → CuspChartFacts → DegreeFacts

structure AnalyticChartSteps : Prop where
  localVariation : PolynomialLocalVariationBound
  initialBound4 : ExteriorDiscGrowthBound
  initialAux2 : PuncturedDiskCoverDecomposition
  stepInput4 : ZeroLocusFromCountingAndExtension
  stepBound4 : L2ExtensionFromCounting
  chartFacts2 : ChartFactsFromZeroLocus
  measureAndSpan : MeasureAndSpanFromChartFacts
  everywhereRegular : ChartDerivativeImpliesCompatibility
  liouville : LiouvilleOfCountingAndRemovability
  substBound : RegularPolynomialFactsFromLiouville
  substAux : FamilyLowerBoundFromLiouville
  derivBound2 : RegularFactsFromFamilyLowerBound
  restrictionFacts : RigidityFromZeroLocusAndCharts
  frameRigidity2 : ReductionFromFrameRigidity
  bernstein : SectionGrowthFromExteriorBound
  oscillation : OscillationFromFamilyLowerBound
  pointwise : PointwiseOfCountingAndLocalBounds
  chartBound4 : FilteredMultiplicityBoundOfCounting
  chartAux : ReductionFromSectionAndPointBounds
  cone_reduction_inputs : AlgebraicityFromRegularPolynomials
  globalInputs : RegularDerivativesFromDegreeBalance
  baseInput6 : CoordinateTransferFromCoverFacts
  basePrep : JacobianMassFromCoordinateTransfer
  base2 : ScaledAutoGroupoidOfPrerequisites
  extensionBound2 : CoordinateChangeFromDerivatives
  regularity5 : ReductionFromCoordinateChange
  weightBound5 : CuspChartsFromPuncturedDiscCovers
  weightAux2 : CuspMassFromMeasureFacts
  restrictBound : CuspGrowthAndDegreeFromChartFacts
  restrictAux : CuspFactsFromMassGrowthAndDegree
  finalBound4 : ReductionFromCuspChartsAndRegularity

theorem AnalyticChartSteps.additionLawsExistIff (s : AnalyticChartSteps) (k : HyperbolicInputs) : BoxEstimates := by
  have rem := s.stepBound4 k
  have hStep := s.stepInput4 k rem
  have sh := s.chartFacts2 hStep
  have hShAux := s.measureAndSpan sh
  have co := s.everywhereRegular sh
  have li := s.liouville k hStep rem
  have hLinInd := s.substBound sh li
  have fl := s.substAux sh li hLinInd
  have hRealMat := s.derivBound2 sh hLinInd fl
  have sl := s.restrictionFacts hStep sh
  have be := s.bernstein sh s.initialBound4
  have hPointwise := s.pointwise k sh s.localVariation (s.oscillation k sh s.localVariation fl)
  have hKStep := s.chartBound4 k sh
  have al := s.cone_reduction_inputs sh hLinInd
  have ch := s.baseInput6 k hStep sh co hRealMat
  have re := s.extensionBound2 k sh hRealMat al (s.globalInputs k sh s.localVariation)
  have en := s.weightBound5 s.initialAux2
  have el := s.restrictAux sh (s.weightAux2 sh hShAux) (s.restrictBound sh)
  exact ⟨k, sh, hShAux, co, sl, s.frameRigidity2 sl, rem, hRealMat, be, hPointwise, s.chartAux sh hShAux hRealMat be hPointwise hKStep,
    s.base2 sh hShAux co rem ch (s.basePrep sh hShAux ch), re, s.regularity5 sh hRealMat al re, en, el,
    s.finalBound4 sh co hRealMat en el, hKStep⟩

end ArithmeticCore.MilnorWood2.ChartCover2
