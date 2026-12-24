/- Reading edition
Defines fiber-separating sections, vanishing orders and combination systems on covering
charts, states each analytic and algebraic step of a tower volume argument as a
proposition, and bundles their implications into a final assembly.
-/

import P.GeometricBounds.T.TowerWeightEffectivityCriterion
import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly
import P.GeometricBounds.S.SectionCountingStatements
import P.GeometricBounds.A.AnalyticAndAlgebraicEstimateDependencies
import P.GeometricBounds.A.AlgebraicAtlasAnalyticModels

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2
open Hyperbolic2 (ComplexVec normSq2)

section
variable {X Y : Type} [TopologicalSpace X] {n : ℕ}

def BranchedDomain.comp (U : BranchedDomain X n) (x : X) : BranchedDomain X n := ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def BranchedDomain.VanishesAt2 (U : BranchedDomain X n) (f : X → ℂ) (x : X) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ z in 𝓝[U.Ω] x, ‖f z‖ ≤ C * ‖U.p z - U.p x‖ ^ μ

def BranchedDomain.CombinationSystem (U : BranchedDomain X (n + 1)) (c : ℕ) (x : X) (μ : ℕ) : Prop := ∃ c' : ℕ, ∀ l : ℕ,
  ∃ F : Fin ((l * μ + n).choose (n + 1)) → X → ℂ, (∀ i, F i ∈ U.boundedStepPoints (((l * c + c' : ℕ) : ℝ) • U.α)) ∧
    ∀ a : Fin ((l * μ + n).choose (n + 1)) → ℂ, U.VanishesAt2 (∑ i, a i • F i) x (l * μ) → a = 0

def BranchedDomain.base_proof (U : BranchedDomain X n) (c : ℕ) (x : X) (μ : ℕ) : Set X :=
  {z ∈ U.Ω | ∀ f ∈ U.boundedStepPoints ((c : ℝ) • U.α), U.VanishesAt2 f x μ → f z = 0}

def BranchedDomain.SeparatesFibers (U : BranchedDomain X n) (c : ℕ) : Prop :=
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.boundedStepPoints ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.stableLead (U.p x₀), x ≠ x₀ → f x = 0

def fiberProductFst {W B : Type} (a : Y → B) (b : W → B) (z : {z : Y × W // a z.1 = b z.2}) : Y := z.1.1

end

namespace Core

structure FieldArithmeticInputs : Prop where
  ratio_input : Normalization2.BoundedWeightPerturbation
  lawExists : Normalization2.EffectiveTwistDimensionMonotonicity
  normBound3 : Normalization2.VolumeDimensionCriteria
  slopeLower : Normalization2.VolumeAndEffectivityProperties
  slopeUpper : Normalization2.VolumeAndEffectivityInvariance
  common : Normalization2.InvariantCancellingPair
  local_estimates : Normalization2.CoverVolumeUpperBound
  closing_estimate : Normalization2.DegreeLinearityAndAsymptotics
  slope_gap_input : Normalization2.AlphaVolumeAndSlopeBound
  slopeGap : Normalization2.ImportedVolumeSlopeBound
  evaluation : Normalization2.WedgeIndependenceAndEvaluation
  lower_estimate : Normalization2.ExistsNonvanishingSectionBound
  ratioBound : Normalization2.VolumeApproximationByCoverDegree
  derivEstimate : Normalization2.MonotonicityOfDirectionalDerivative
  finalBound2 : Normalization2.VolumeLipschitzAndMonotonicity
  dual : Normalization2.Dual
  lowerBound : Normalization2.LowerBoundCondition
  limit : Normalization2.NonvanishingLimitCriterion
  localVariation : ChartCover2.PolynomialLocalVariationBound
  levelGeometry : Count2.CuspL2Characterization
  riemann_roch_dimension_formula : Count2.CurveSectionDimension
  exists_derivation_adapted_chart : ArithmeticModel.GoodModelExistence
  specialize7 : ArithmeticModel.DerivationBasisFacts

def UniformFiberSeparation : Prop := ∀ (n : ℕ) (Δ : MvPolynomial (Fin n) ℂ), ∃ c : ℕ, ∀ (X : Type) [TopologicalSpace X]
  (U : BranchedDomain X n), U.IsFiniteCover → U.Δ = Δ → U.SeparatesFibers c

def HolomorphicJetApproximation : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n), U.IsFiniteCover → ∀ x ∈ U.Ω,
  (∀ f, U.IsRegularAlong f → ∃ q : MvPolynomial (Fin n) ℂ, U.VanishesAt2 (fun z => f z - MvPolynomial.eval (U.p z - U.p x) q) x μ) ∧
  (∀ q : MvPolynomial (Fin n) ℂ, U.VanishesAt2 (fun z => MvPolynomial.eval (U.p z - U.p x) q) x μ ↔
    q ∈ Ideal.span (range MvPolynomial.X) ^ μ) ∧
  ∀ A : Submodule ℂ (X → ℂ), (∀ f ∈ A, U.IsRegularAlong f) → ∃ l : A →ₗ[ℂ] (Fin ((μ + n - 1).choose n) → ℂ),
    ∀ f, l f = 0 → U.VanishesAt2 f.1 x μ

def VanishingLocusFiberBound : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n), U.IsFiniteCover → U.SeparatesFibers c →
  ∀ x ∈ U.Ω, (∀ ξ, (U.base_proof c x μ ∩ U.stableLead ξ).ncard ≤ (μ + n - 1).choose n) ∧ ∃ (r : ℕ) (g : Fin r → X → ℂ),
    (∀ i, g i ∈ U.boundedStepPoints ((c : ℝ) • U.α) ∧ U.VanishesAt2 (g i) x μ) ∧ U.base_proof c x μ = {z ∈ U.Ω | ∀ i, g i z = 0}

def ZeroSetImageAlgebraic : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (g : Fin r → X → ℂ), U.IsFiniteCover →
  (∀ i, U.IsRegularFunction (g i)) → ∃ I : Ideal (MvPolynomial (Fin n) ℂ),
    U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} ∧
    ∀ Q ∈ I, ∃ a : Fin r → X → ℂ, (∀ i, U.IsRegularAlong (a i)) ∧ ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z

def InfiniteLocusGivesCurve : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : ComplexVec n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (u : Fin n → K) (i : Fin n), IsTranscendenceBasis ℂ ![u i] ∧
      IntermediateField.adjoin ℂ (range u) = ⊤ ∧ MvPolynomial.aeval u Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.aeval u Q = 0

def InfiniteLocusContainsCurve : Prop := ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
  {ξ : ComplexVec n | MvPolynomial.eval ξ Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (C : BranchedDomain Y 1) (γ : Y → ComplexVec n) (i : Fin n), C.IsConnectedFiniteCover ∧ Continuous γ ∧
      (∀ l, C.IsRegularFunction fun y => γ y l) ∧ ∀ y, γ y i = C.p y 0 ∧ MvPolynomial.eval (γ y) Δ ≠ 0 ∧
        ∀ Q ∈ I, MvPolynomial.eval (γ y) Q = 0

def FiberProductCovering : Prop := ∀ (k d : ℕ) (Y W B : Type) [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace B]
  (C : BranchedDomain Y k) (a : Y → B) (b : W → B) (O : Set B), Continuous a → MapsTo a C.Ω O → IsCoveringMapOn b O →
    IsCoveringMapOn (fiberProductFst a b) C.Ω ∧ ((∀ t ∈ O, (b ⁻¹' {t}).encard = d) → C.IsCoveringOfDegree (fiberProductFst a b) d)

def CurvePullbackIndexGrows : Prop := ∀ (n N : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (A : TowerConstants2 X) (U : BranchedDomain X n)
  (C : BranchedDomain Y 1) (ι : Y → X), A.LiftedCurvesHaveConstantPeriod U → C.IsConnectedFiniteCover → Continuous ι → MapsTo ι C.Ω U.Ω →
  (∀ i, C.IsRegularFunction fun y => U.p (ι y) i) → (¬ ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ) → ∀ᶠ j in atTop,
    ∀ z ∈ (C.pull (fiberProductFst ι (A.proj j))).Ω, N < ((C.pull (fiberProductFst ι (A.proj j))).comp z).indexWeight

def TowerFiberAvoidance : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (U : BranchedDomain X n)
  (I : Ideal (MvPolynomial (Fin n) ℂ)), U.IsFiniteCover → A.LiftedCurvesHaveConstantPeriod U →
  {ξ : ComplexVec n | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0}.Infinite → ∀ᶠ j in atTop,
    ∀ (r : ℕ) (g : Fin r → A.recursiveStep j → ℂ), (∀ i, (U.pull (A.proj j)).IsRegularFunction (g i)) →
      (∀ ξ, {z ∈ (U.pull (A.proj j)).stableLead ξ | ∀ i, g i z = 0}.ncard ≤ N) → ∃ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 ∧
        (∀ Q ∈ I, MvPolynomial.eval ξ Q = 0) ∧ ∀ z ∈ (U.pull (A.proj j)).stableLead ξ, ∃ i, g i z ≠ 0

def TowerBaseLocusFinite : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (U : BranchedDomain X n) (z : A.Z),
  U.IsFiniteCover → A.LiftedCurvesHaveConstantPeriod U → (∀ j, (U.pull (A.proj j)).SeparatesFibers c) → A.π z ∈ U.Ω →
    ∃ j, ((U.pull (A.proj j)).base_proof c (Quotient.mk'' z) μ).Finite

def LocalNullstellensatzPower : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (g : Fin r → X → ℂ), U.IsFiniteCover →
  (∀ i, U.IsRegularFunction (g i)) → {z ∈ U.Ω | ∀ i, g i z = 0}.Finite → ∀ x ∈ U.Ω, ∃ (e : ℕ) (u : MvPolynomial (Fin n) ℂ),
    MvPolynomial.eval (U.p x) u ≠ 0 ∧ ∀ k, ∃ a : Fin r → X → ℂ, (∀ i, U.IsRegularAlong (a i)) ∧
      ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) u * (U.p z k - U.p x k) ^ e = ∑ i, a i z * g i z

def BoundedDegreeReduction : Prop := ∀ (n r e l T : ℕ) (g : Fin r → MvPolynomial (Fin n) ℂ) (J : Ideal (MvPolynomial (Fin n) ℂ)),
  Ideal.span (range g) ^ l ≤ J → (∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (range g) ⊔ J) → n * e ≤ T → ∀ q,
    ∃ q' ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin n) ℂ), ∑ i, β i ≤ l ∧ s.totalDegree ≤ T ∧
      h = s * ∏ i, g i ^ β i}, q - q' ∈ J

def FiniteBaseLocusGivesSystem : Prop := ∀ (n c μ : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)), U.IsFiniteCover →
  U.SeparatesFibers c → ∀ x ∈ U.Ω, (U.base_proof c x μ).Finite → U.CombinationSystem c x μ ∧ (U.comp x).CombinationSystem c x μ

def PositiveVolumeCombinationLocus : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (U : BranchedDomain X (n + 1)), U.IsConnectedFiniteCover →
  A.LiftedCurvesHaveConstantPeriod U → ∃ c : ℕ, ∀ μ : ℕ, ∃ (i : ℕ) (z : A.recursiveStep i), A.proj i z ∈ U.Ω ∧ volume ((U.p ∘ A.proj i) ''
    {w ∈ ((U.pull (A.proj i)).comp z).Ω | ((U.pull (A.proj i)).comp z).CombinationSystem c w μ}) ≠ 0

def PointsVolumeLowerBound : Prop := ∀ (n c μ t r : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (Λ : X → ℝ)
  (x : Fin r → X), U.IsConnectedFiniteCover → U.IsAdmissibleFunction Λ → 0 < t → (∀ i, x i ∈ U.Ω ∧ U.CombinationSystem c (x i) (t * μ) ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.boundedStepPoints ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.VanishesAt2 σ (x j) (k * μ)) →
    r * μ ^ (n + 1) ≤ U.volume3 (Λ + (c / t : ℝ) • U.α)

def ExistsPointsWithVolumeBound : Prop := ∀ (n c μ t : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (Λ : X → ℝ), U.IsConnectedFiniteCover →
  U.IsAdmissibleFunction Λ → 0 < μ → 0 < t → volume (U.p '' {w ∈ U.Ω | U.CombinationSystem c w (t * μ)}) ≠ 0 → ∃ (r : ℕ) (x : Fin r → X),
    Function.Injective x ∧ (∀ i, x i ∈ U.Ω) ∧ r * μ ^ (n + 1) ≤ U.volume3 (Λ + (c / t : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.boundedStepPoints ((k : ℝ) • Λ), (∀ i, U.VanishesAt2 σ (x i) (k * μ)) → σ = 0

def TwistAtPointsComparison : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (x : Fin r → X),
  U.IsConnectedFiniteCover → Function.Injective x → (∀ i, x i ∈ U.Ω) → ∃ (V : BranchedDomain X (n + 1)) (χ : X → ℝ),
    U.IsLeadingScaledAuto V 1 ∧ V.p = U.p ∧ V.IsDifferenceOfLogWeights χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.IsAdmissibleFunction Λ → ∀ f ∈ V.boundedStepPoints (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.boundedStepPoints Λ, EqOn g f V.Ω ∧ ∀ i, U.VanishesAt2 g (x i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.IsCoveringOfDegree π d → U.IsAdmissibleFunction L →
      dim ((U.pull π).boundedStepPoints (L ∘ π)) ≤ dim ((V.pull π).boundedStepPoints ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * (μ + n).choose (n + 1))

def InvolutionGroup : Prop := ∀ (n c μ t i : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (U : BranchedDomain X (n + 1)) (ψ : X → ℝ)
  (V : BranchedDomain (A.recursiveStep i) (n + 1)) (L : A.recursiveStep i → ℝ), A.UniformCoordinateBounds U ψ → V.IsConnectedFiniteCover → MapsTo (A.proj i) V.Ω U.Ω →
  V.p = U.p ∘ A.proj i → V.IsAdmissibleFunction (ψ ∘ A.proj i) → V.IsDifferenceOfLogWeights L → 0 < μ → 0 < t →
  volume (V.p '' {w ∈ V.Ω | V.CombinationSystem c w (t * μ)}) ≠ 0 → ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ h : i ≤ j,
    (dim ((V.pull (A.transitionMap h)).boundedStepPoints (L ∘ A.transitionMap h)) : ℝ) ≤ (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) /
      μ ^ (n + 1) * V.volume3 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • V.α) + η)

def TowerComponentVolumeAndDimensionBounds : Prop := ∀ (n i : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (U : BranchedDomain X (n + 1))
  (z : A.recursiveStep i), U.IsConnectedFiniteCover → A.proj i z ∈ U.Ω → ∃ r : ℕ, r ≤ (A.N i).index ∧ ∀ φ, U.IsAdmissibleFunction φ →
    r * ((U.pull (A.proj i)).comp z).volume3 (φ ∘ A.proj i) ≤ (U.pull (A.proj i)).volume3 (φ ∘ A.proj i) ∧ ∀ j (h : i ≤ j),
      dim ((U.pull (A.proj j)).boundedStepPoints (φ ∘ A.proj j)) ≤
        r * dim ((((U.pull (A.proj i)).comp z).pull (A.transitionMap h)).boundedStepPoints (φ ∘ A.proj j))

def AsymptoticDimensionBound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (U : BranchedDomain X (n + 1)) (ψ L : X → ℝ),
  U.IsConnectedFiniteCover → A.UniformCoordinateBounds U ψ → A.LiftedCurvesHaveConstantPeriod U → U.IsAdmissibleFunction ψ → U.IsDifferenceOfLogWeights L → ∀ η > (0 : ℝ), ∀ᶠ j in atTop,
    ((n + 1).factorial * dim ((U.pull (A.proj j)).boundedStepPoints (L ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.volume3 (L - (1 / 2 : ℝ) • ψ) + η)

def CurveDegreeGenusBound : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (κ θ : X → ℝ) (m : ℝ), C.IsFiniteCover →
  C.IsDifferenceOfLogWeights κ → C.IsAdmissibleFunction θ → 0 < m → (∀ σ a, C.IsMeromorphicPuncturedDisk σ → (∀ ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ s) ≠ ξ) →
    HasLogGrowth σ θ a → a = 0 ∨ a ≤ -m) → C.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - θ x / m))) < ⊤ →
    C.degree3 κ - 2 * C.degree3 θ / m ≤ 2 * C.genus2

def TowerGenusLowerBound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (U V : BranchedDomain X (n + 1)) (J : X → ℂ)
  (κ θ : X → ℝ), U.IsConnectedFiniteCover → U.IsDifferenceOfLogWeights κ → U.IsDifferenceOfLogWeights θ → A.HasGrowingSlopeGap U θ →
  (∀ ε > (0 : ℝ), U.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤) → U.IsLeadingScaledAuto V J → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, ∀ᶠ L in genericFlagFilter n,
      (A.N j).index * (n * V.indexWeight + (V.genericLineDegree κ - η)) ≤ 2 * ((V.pull (A.proj j)).joinedRays L).genus2

def TowerVolumeBounds : Prop := ∀ (n m M : ℕ) (X : Type) [TopologicalSpace X] (A : TowerConstants2 X) (U V : BranchedDomain X (n + 1))
  (ψ κ θ : X → ℝ) (v : ℤ × ℤ × ℤ), A.IsPositivitySetup U ψ κ θ m → U.ImportedBelow V (U.mixRows ((m : ℝ) • ψ) κ v) → ∀ η > (0 : ℝ),
  ∃ R : ℕ → ℝ, (∀ k : ℕ, 1 ≤ k → k * V.indexWeight + (n * V.indexWeight + (V.genericLineDegree κ - η)) / 2 ≤ (fwdDiff 1)^[n] R k) ∧
    (∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (n + 1) * V.indexWeight - (2 * n + 4) * k ^ n * ((n + 1) * V.genericLineDegree U.α) ≤ (n + 1).factorial * R k) ∧
    ∀ k ≤ M, (n + 1).factorial * R k ≤ U.volume3 (κ + (k : ℝ) • U.mixRows ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η

def ScaledImportIndexBound : Prop := ∀ (n c l : ℕ) (X : Type) [TopologicalSpace X] (U V' : BranchedDomain X (n + 1)) (Λ : X → ℝ),
  U.IsConnectedFiniteCover → U.IsAdmissibleFunction Λ → U.IsAdmissibleZeta Λ c → 0 < l → U.ImportedBelow V' ((l : ℝ) • Λ) →
    ∃ V, U.ImportedBelow V (Λ + (c + 1 : ℝ) • U.α) ∧ V'.indexWeight / l ^ (n + 1) + (c + 1) * ((n + 1) * V'.genericLineDegree U.α / l ^ n) ≤ V.indexWeight

def FiberSeparationStep : Prop := BoxEstimates → FieldArithmeticInputs → PointwiseL2Interpolation → UniformFiberSeparation

def TaylorExpansionStep : Prop := BoxEstimates → HolomorphicJetApproximation

def VanishingLocusStep : Prop := BoxEstimates → HolomorphicJetApproximation → VanishingLocusFiberBound

def ZeroSetImageStep : Prop := BoxEstimates → ZeroSetImageAlgebraic

def CurveExistenceStep : Prop := FieldArithmeticInputs → InfiniteLocusGivesCurve → InfiniteLocusContainsCurve

def CurveIndexGrowthStep : Prop := BoxEstimates → TowerCoverProperties → FiberProductCovering → CurvePullbackIndexGrows

def FiberAvoidanceStep : Prop := BoxEstimates → TowerCoverProperties → DiscAndPullbackCompatibility → InfiniteLocusContainsCurve → FiberProductCovering → CurvePullbackIndexGrows → TowerFiberAvoidance

def BaseLocusFiniteStep : Prop := BoxEstimates → TowerCoverProperties → VanishingLocusFiberBound → ZeroSetImageAlgebraic → TowerFiberAvoidance → TowerBaseLocusFinite

def LocalNullstellensatzStep : Prop := ZeroSetImageAlgebraic → LocalNullstellensatzPower

def CombinationSystemStep : Prop := BoxEstimates → HolomorphicJetApproximation → VanishingLocusFiberBound → LocalNullstellensatzPower → BoundedDegreeReduction → FiniteBaseLocusGivesSystem

def PositiveVolumeStep : Prop := BoxEstimates → TowerCoverProperties → UniformFiberSeparation → TowerBaseLocusFinite → FiniteBaseLocusGivesSystem → PositiveVolumeCombinationLocus

def PointsVolumeStep : Prop := BoxEstimates → FieldArithmeticInputs → PointsVolumeLowerBound

def ExistsPointsStep : Prop := BoxEstimates → FieldArithmeticInputs → PointsVolumeLowerBound → ExistsPointsWithVolumeBound

def TwistAtPointsStep : Prop := BoxEstimates → GeometricInputs2 → HolomorphicJetApproximation → TwistAtPointsComparison

def SquareStepImplication : Prop := BoxEstimates → FieldArithmeticInputs → TowerCoverProperties → ExistsPointsWithVolumeBound → TwistAtPointsComparison → InvolutionGroup

def GenericRealizationStep : Prop := BoxEstimates → FieldArithmeticInputs → TowerCoverProperties → TowerComponentVolumeAndDimensionBounds

def AdmissibleSpecializationStep : Prop := BoxEstimates → FieldArithmeticInputs → TowerCoverProperties → PositiveVolumeCombinationLocus → InvolutionGroup → TowerComponentVolumeAndDimensionBounds → AsymptoticDimensionBound

def CurveDegreeGenusStep : Prop := BoxEstimates → FieldArithmeticInputs → CurveDegreeGenusBound

def TowerGenusStep : Prop := BoxEstimates → GeometricInputs2 → FieldArithmeticInputs → TowerCoverProperties → DiscAndPullbackCompatibility → CurveDegreeGenusBound → TowerGenusLowerBound

def TowerVolumeBoundsOfArithmeticInputs : Prop := BoxEstimates → GeometricInputs2 → FieldArithmeticInputs → TowerCoverProperties → AsymptoticDimensionBound → TowerGenusLowerBound → TowerVolumeBounds

def ScaledImportStep : Prop := BoxEstimates → FieldArithmeticInputs → ScaledImportIndexBound

def FinalAssemblyStep : Prop := BoxEstimates → FieldArithmeticInputs → TowerVolumeBounds → ScaledImportIndexBound → TowerWeightPositivity

structure FiberAndVolumeSteps : Prop where
  secondComponent2 : InfiniteLocusGivesCurve
  firstComponent3 : FiberProductCovering
  secondComponent : BoundedDegreeReduction
  localEstimate2 : FiberSeparationStep
  taylor : TaylorExpansionStep
  taylorBound : VanishingLocusStep
  localBound4 : ZeroSetImageStep
  firstEstimate : CurveExistenceStep
  vertexBound : CurveIndexGrowthStep
  uncovered : FiberAvoidanceStep
  uncoveredBound : BaseLocusFiniteStep
  primary : LocalNullstellensatzStep
  secondary : CombinationSystemStep
  vertexEstimate : PositiveVolumeStep
  normEstimate : PointsVolumeStep
  taylor_estimate : ExistsPointsStep
  starBound : TwistAtPointsStep
  star : SquareStepImplication
  components : GenericRealizationStep
  deep : AdmissibleSpecializationStep
  edgeBound : CurveDegreeGenusStep
  deep_bound : TowerGenusStep
  between : TowerVolumeBoundsOfArithmeticInputs
  betweenEstimate : ScaledImportStep
  main_volume_theorem : FinalAssemblyStep

theorem FiberAndVolumeSteps.top (s : FiberAndVolumeSteps) (l : BoxEstimates) (c : GeometricInputs2) (p : PointwiseL2Interpolation) (e : FieldArithmeticInputs) (v : TowerCoverProperties) (a : DiscAndPullbackCompatibility) :
    TowerWeightPositivity := by
  have localEstimate2 := s.localEstimate2 l e p
  have taylor := s.taylor l
  have taylorBound := s.taylorBound l taylor
  have localBound4 := s.localBound4 l
  have firstEstimate := s.firstEstimate e s.secondComponent2
  have vertexBound := s.vertexBound l v s.firstComponent3
  have uncovered := s.uncovered l v a firstEstimate s.firstComponent3 vertexBound
  have uncoveredBound := s.uncoveredBound l v taylorBound localBound4 uncovered
  have primary := s.primary localBound4
  have secondary := s.secondary l taylor taylorBound primary s.secondComponent
  have vertexEstimate := s.vertexEstimate l v localEstimate2 uncoveredBound secondary
  have normEstimate := s.normEstimate l e
  have taylor_estimate := s.taylor_estimate l e normEstimate
  have starBound := s.starBound l c taylor
  have star := s.star l e v taylor_estimate starBound
  have components := s.components l e v
  have deep := s.deep l e v vertexEstimate star components
  have edgeBound := s.edgeBound l e
  have deep_bound := s.deep_bound l c e v a edgeBound
  have between := s.between l c e v deep deep_bound
  have betweenEstimate := s.betweenEstimate l e
  have main_volume_theorem := s.main_volume_theorem l e between betweenEstimate
  exact main_volume_theorem

end Core
end ArithmeticCore.MilnorWood2
