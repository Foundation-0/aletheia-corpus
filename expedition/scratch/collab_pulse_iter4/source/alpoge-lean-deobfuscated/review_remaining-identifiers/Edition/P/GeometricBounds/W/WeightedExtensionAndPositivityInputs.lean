/- Reading edition
Defines weighted extension and point interpolation estimates, a configuration cover tower
criterion, canonical weight conditions and the resulting positivity statement.
-/

import P.GeometricBounds.B.BranchedCoverAnalyticFacts

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2
open Hyperbolic2 (ComplexVec normSq2)

def L2ExtensionFromSlice : Prop := ∀ n : ℕ, ∃ C : ℝ≥0, ∀ (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1))
  (a : ComplexVec (n + 1)) (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ), U.IsFiniteCover → (U.slice a).Δ ≠ 0 →
  (∀ i, U.IsRegularAlong (g i)) → 0 ≤ c → 1 ≤ m → ∀ f ∈ (U.slice a).weightedBergmanSpace ((U.slice a).singularPolynomialWeight g c m),
    ∃ F ∈ U.weightedBergmanSpace (U.singularPolynomialWeight g c (m + 1)), EqOn F f (U.slice a).Ω ∧
      U.mass2 (fun x => ‖F x‖ₑ ^ 2 * U.singularPolynomialWeight g c (m + 1) x) ≤
        C * ENNReal.ofReal (1 + normSq2 a) * (U.slice a).mass2 fun x => ‖f x‖ₑ ^ 2 * (U.slice a).singularPolynomialWeight g c m x

def PointwiseL2Interpolation : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ (X : Type) [TopologicalSpace X] (U : BranchedDomain X n)
  (ι : Type) [Fintype ι] (g : ι → X → ℂ) (c : ℝ), U.IsFiniteCover → (∀ i, U.IsRegularAlong (g i)) → 0 ≤ c → ∀ x₀ ∈ U.Ω, 0 < exists_lattice_matrix_factorization g x₀ →
    ∃ F ∈ U.weightedBergmanSpace (U.singularPolynomialWeight g c (n + 1)), F x₀ = 1 ∧ (∀ x ∈ U.stableLead (U.p x₀), x ≠ x₀ → F x = 0) ∧
      U.mass2 (fun x => ‖F x‖ₑ ^ 2 * U.singularPolynomialWeight g c (n + 1) x) ≤
        ENNReal.ofReal (C * (1 + normSq2 (U.p x₀)) ^ n * exists_lattice_matrix_factorization g x₀ ^ (-c))

def IsRecursivelyGenerated {d : ℕ} (E : ℕ → ConfigurationCover (d + 2)) : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X]
  (U : BranchedDomain X (n + 1)) (y : X → ComplexVec (d + 2)) (L : X → ℝ) (c : ℝ), U.IsConnectedFiniteCover → U.IsNormalizedConfiguration y → U.IsDifferenceOfLogWeights L → 0 < c →
  (∃ᶠ j in atTop, c * (E j).deg ≤ dim ((U.pull ((E j).proj y)).boundedStepPoints (L ∘ (E j).proj y))) →
    ∃ᶠ l in genericFlagFilter n, (U.joinedRays l).degree3 (energy y) ≤ 2 * (U.joinedRays l).degree3 L

def ExistsRecursiveGeneration : Prop := ∀ d : ℕ, ∃ E : ℕ → ConfigurationCover (d + 2), IsRecursivelyGenerated E

variable {X : Type} [TopologicalSpace X] {n d : ℕ}

def BranchedDomain.integerWeightCombination (U : BranchedDomain X n) (y : X → ComplexVec d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) : X → ℝ :=
  (v.1 : ℝ) • U.α + (v.2.1 : ℝ) • energy y + (v.2.2 : ℝ) • κ

structure BranchedDomain.IsAdmissibleWeight2 (U : BranchedDomain X n) (y : X → ComplexVec d) (κ : X → ℝ) : Prop where
  free : ∃ c : ℕ, U.IsLogSumOfSquares (κ + (c : ℝ) • U.α)
  finite : ∀ ε > (0 : ℝ), U.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * logSeparationSum y x))) < ⊤
  bounded : ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.IsCoveringOfDegree π e → HasConfigurationCoverLift y π →
    (U.pull π).bergmanSpaceWithPotential (U.integerWeightCombination y κ v ∘ π) ⊆ (U.pull π).boundedStepPoints ((κ + U.integerWeightCombination y κ v) ∘ π)
  exact : ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (σ : Fin r → X → ℂ), 0 < k → (∀ i, σ i ∈ U.boundedStepPoints ((k : ℝ) • U.integerWeightCombination y κ v)) →
    ∃ C : ℝ, ∀ x₀ ∈ U.Ω, ∃ f, U.IsRegularAlong f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.integerWeightCombination y κ v x + c * U.α x)) ∧
      exists_lattice_matrix_factorization σ x₀ ^ (k : ℝ)⁻¹ * Real.exp (c * U.α x₀) ≤ ‖f x₀‖ ^ 2

def EnergyCorrectionEffective : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (y : X → ComplexVec (d + 2))
  (κ : X → ℝ) (b : Fin (n + 1) → Fin (d + 2)), U.IsConnectedFiniteCover → IsOpen U.Ω → U.IsNormalizedConfiguration y →
    U.Indep (fun i x => y x (b i)) 1 → U.IsAdmissibleWeight2 y κ → ∀ ε > (0 : ℝ), U.Vojta (κ - energy y + ε • U.α)

structure HyperbolicInputs : Prop where
  leviForm2 : Hyperbolic2.leviFormCalculus
  green : Hyperbolic2.diskGreenFormulas
  holomorphicDiscAlgebra : Hyperbolic2.holomorphicMeanValueAndMontel
  leviCondition : Hyperbolic2.viscosityPshEquivalence
  convolve : Hyperbolic2.mollifierRegularizesPsh
  basic : Hyperbolic2.hormanderBasicEstimate
  weak : Hyperbolic2.weakHormanderBasicEstimate
  main4 : Hyperbolic2.weylLemmaDbar

structure BoxEstimates : Prop where
  hyperbolic_inputs_hold : HyperbolicInputs
  hAddition3 : BranchedDomainBasicProperties
  mass : MeasureAndSpanFacts
  cover : CoverPullbackProperties
  slice : GenericSliceProperties
  line : GenericLineFacts
  stepBound4 : L2RiemannExtension
  hData27 : RegularFunctionFacts
  bernstein : SectionGrowthBound
  pointwise : DiscriminantPowerBoundedness
  chartAux : SectionDimensionBounds
  change : ScaledAutoGroupoidProperties
  extensionBound2 : CoordinateChangeExists
  regularity5 : NormComparableCoordinates
  top_and_neg_decomposition : CuspChartsExist
  restrictAux : CuspChartFacts
  degree : DegreeFacts
  lift23 : JetVanishingFiniteCodim

end ArithmeticCore.MilnorWood2
