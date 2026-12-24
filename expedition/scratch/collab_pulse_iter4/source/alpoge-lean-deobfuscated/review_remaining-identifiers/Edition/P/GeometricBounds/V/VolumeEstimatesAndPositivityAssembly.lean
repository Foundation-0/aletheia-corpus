/- Reading edition
Defines generic line degrees and intermediate volume, dimension, covering and finite
difference estimates, then assembles their implications to derive positivity from the
supplied hypotheses.
-/

import P.GeometricBounds.W.WeightedSectionDimensionPrinciples

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2
open Hyperbolic2 (ComplexVec normSq2)

def BranchedDomain.genericLineDegree {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (φ : X → ℝ) : ℝ :=
  sSup {b | ∀ᶠ L in genericFlagFilter n, (U.joinedRays L).degree3 φ = b}

def BranchedDomain.VanishesToOrderAt {X : Type} {n : ℕ} (U : BranchedDomain X n) (f : X → ℂ) (ξ : ComplexVec n) (μ : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.stableLead ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def BranchedDomain.ImportedBelow {X : Type} [TopologicalSpace X] {n : ℕ} (U V : BranchedDomain X n) (φ : X → ℝ) : Prop :=
  (∃ J, U.IsLeadingScaledAuto V J) ∧ ∃ h ∈ V.boundedStepPoints (φ - V.α), h ≠ 0

namespace Normalization2

def BoundedWeightPerturbation : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (χ : X → ℝ), U.IsFiniteCover → U.IsAdmissibleFunction χ →
  ∃ c : ℕ, ∀ φ, U.IsAdmissibleFunction φ → ∀ t ∈ Icc (-1 : ℝ) 1, dim (U.bergmanSpaceWithPotential (φ + t • χ)) ≤ dim (U.bergmanSpaceWithPotential (φ + (c : ℝ) • U.α)) ∧
    dim (U.boundedStepPoints (φ + t • χ)) ≤ dim (U.boundedStepPoints (φ + (c : ℝ) • U.α))

def EffectiveTwistDimensionMonotonicity : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : BranchedDomain X n)
  (π : X' → X) (d : ℕ) (φ β : X → ℝ) (h : X → ℂ) (k : ℕ), U.IsConnectedFiniteCover → U.IsCoveringOfDegree π d → U.IsAdmissibleFunction φ → U.IsAdmissibleFunction β →
  h ∈ U.boundedStepPoints β → h ≠ 0 → dim (U.bergmanSpaceWithPotential φ) ≤ dim (U.bergmanSpaceWithPotential (φ + (k : ℝ) • β)) ∧
    dim ((U.pull π).bergmanSpaceWithPotential (φ ∘ π)) ≤ dim ((U.pull π).bergmanSpaceWithPotential ((φ + (k : ℝ) • β) ∘ π))

def VolumeDimensionCriteria : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (φ : X → ℝ) (c : ℝ), U.IsFiniteCover →
  U.IsAdmissibleFunction φ → (∀ χ, U.IsAdmissibleFunction χ → (∃ᶠ s : ℝ in atTop, c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.bergmanSpaceWithPotential (s • φ + χ))) →
    c ≤ U.volume3 φ) ∧
  (c < U.volume3 φ → ∀ ε > (0 : ℝ), ∃ᶠ k : ℕ in atTop,
    c * k ^ (n + 1) ≤ (n + 1).factorial * dim (U.boundedStepPoints ((k : ℝ) • (φ + ε • U.α))))

def VolumeAndEffectivityProperties : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (φ : X → ℝ), U.IsConnectedFiniteCover →
  U.IsAdmissibleFunction φ → 0 ≤ U.volume3 φ ∧ (∀ c > (0 : ℝ), U.volume3 (c • φ) = c ^ (n + 1) * U.volume3 φ) ∧
  Tendsto (fun ε : ℝ => U.volume3 (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.volume3 φ)) ∧
  (∀ β, U.IsAdmissibleFunction β → U.Vojta β → ∀ t ≥ (0 : ℝ), U.volume3 φ ≤ U.volume3 (φ + t • β)) ∧ (∀ B, U.IsLogSumOfSquares B → U.Vojta B) ∧
  (U.Le 0 φ → U.Vojta φ) ∧ (0 < U.volume3 φ → ∀ ε > (0 : ℝ), U.Vojta (φ + ε • U.α)) ∧
  (∀ c > (0 : ℝ), U.Vojta φ → ∀ ε > (0 : ℝ), U.Vojta (c • φ + ε • U.α)) ∧ ∃ c : ℕ, U.Vojta ((c : ℝ) • U.α - φ)

def VolumeAndEffectivityInvariance : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : BranchedDomain X (n + 1)) (J : X → ℂ) (φ : X → ℝ),
  U.IsConnectedFiniteCover → U.IsLeadingScaledAuto V J → U.IsAdmissibleFunction φ → V.volume3 φ = U.volume3 φ ∧ (V.Vojta φ ↔ U.Vojta φ)

def InvariantCancellingPair : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V V' : BranchedDomain X n) (J J' : X → ℂ), U.IsConnectedFiniteCover →
  U.IsLeadingScaledAuto V J → U.IsLeadingScaledAuto V' J' → ∃ (T : BranchedDomain X n) (I I' : X → ℂ), T.p = U.p ∧ V.IsLeadingScaledAuto T I ∧ V'.IsLeadingScaledAuto T I'

def CoverVolumeUpperBound : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : BranchedDomain X (n + 1))
  (π : X' → X) (e : ℕ) (φ : X → ℝ), U.IsConnectedFiniteCover → U.IsCoveringOfDegree π e → U.IsAdmissibleFunction φ → (U.pull π).volume3 (φ ∘ π) ≤ e * U.volume3 φ

def ForwardDifferenceEstimates : Prop := ∀ (n : ℕ) (R : ℕ → ℝ),
  (∀ a b : ℝ, (∀ m : ℕ, 1 ≤ m → (fwdDiff 1)^[n] R m = m * a + b) →
    Tendsto (fun m : ℕ => (n + 1).factorial * R m / m ^ (n + 1)) atTop (𝓝 a) ∧
      (a = 0 → Tendsto (fun m : ℕ => n.factorial * R m / m ^ n) atTop (𝓝 b))) ∧
  ∀ (h γ A : ℝ) (M : ℕ), (∀ m : ℕ, 1 ≤ m → m * h + (n * h + γ) / 2 ≤ (fwdDiff 1)^[n] R m) →
    (∀ m ∈ Icc 1 n, |R m - m ^ (n + 1) * h / (n + 1).factorial| ≤ A) →
      M.choose n * (γ / 2) - 2 ^ n * A * ∑ k ∈ Finset.range n, (M.choose k : ℝ) ≤
        R (M + 1) - (M + 1) ^ (n + 1) * h / (n + 1).factorial

def DegreeLinearityAndAsymptotics : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)), U.IsFiniteCover →
  (∀ φ, U.IsAdmissibleFunction φ → (∀ᶠ L in genericFlagFilter n, (U.joinedRays L).degree3 φ = U.genericLineDegree φ) ∧ (∀ c : ℝ, U.genericLineDegree (c • φ) = c * U.genericLineDegree φ) ∧
    ∀ ψ, U.IsAdmissibleFunction ψ → U.genericLineDegree (φ + ψ) = U.genericLineDegree φ + U.genericLineDegree ψ) ∧ ∀ B, U.IsLogSumOfSquares B → 0 ≤ U.genericLineDegree B ∧
  Tendsto (fun m : ℕ => ((n + 1).factorial * dim (U.bergmanSpaceWithPotential (B + (m : ℝ) • U.α)) : ℝ) / m ^ (n + 1)) atTop (𝓝 U.indexWeight) ∧
  Tendsto (fun m : ℕ => (n.factorial * (dim (U.bergmanSpaceWithPotential (B + (m : ℝ) • U.α)) - dim (U.bergmanSpaceWithPotential ((m : ℝ) • U.α))) : ℝ) / m ^ n)
    atTop (𝓝 (U.genericLineDegree B))

def AlphaVolumeAndSlopeBound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)), U.IsConnectedFiniteCover →
  0 < U.indexWeight ∧ U.volume3 U.α = U.indexWeight ∧ ∀ B, U.IsLogSumOfSquares B → ∀ t : ℝ, U.indexWeight + t * ((n + 1) * U.genericLineDegree B) ≤ U.volume3 (U.α + t • B)

def ImportedVolumeSlopeBound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : BranchedDomain X (n + 1)) (φ B : X → ℝ) (s t : ℝ),
  U.IsConnectedFiniteCover → U.IsAdmissibleFunction φ → U.IsLogSumOfSquares B → 0 < s → U.ImportedBelow V (s • φ) →
    V.indexWeight / s ^ (n + 1) + t * ((n + 1) * V.genericLineDegree B / s ^ n) ≤ U.volume3 (φ + t • B)

def WedgeIndependenceAndEvaluation : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (φ : X → ℝ), U.IsFiniteCover →
  U.IsAdmissibleFunction φ → (∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.bergmanSpaceWithPotential φ) ∧ ∀ f ∈ U.bergmanSpaceWithPotential φ, ∀ x ∈ U.Ω,
    ‖f x‖ ^ 2 ≤ (U.mass2 fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ z))).toReal * exists_lattice_matrix_factorization W x) ∧
  ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.boundedStepPoints φ) ∧ ∀ (f : X → ℂ) (C : ℝ), U.IsRegularAlong f →
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) → ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * exists_lattice_matrix_factorization W x

def ExistsNonvanishingSectionBound : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (φ : X → ℝ) (W : Fin r → X → ℂ),
  U.IsConnectedFiniteCover → U.IsAdmissibleFunction φ → (∀ i, W i ∈ U.boundedStepPoints φ) → W ≠ 0 → ∃ (V : BranchedDomain X n) (h : X → ℂ) (C : ℝ),
    U.ImportedBelow V (φ + U.α) ∧ U.IsRegularFunction h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      exists_lattice_matrix_factorization W x * (1 + normSq2 (U.p x)) ≤ C * (‖h x‖ ^ 2 * (1 + normSq2 (V.p x)))

def FiniteWeightedSectionDomination : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (φ : X → ℝ), U.IsFiniteCover →
  U.IsAdmissibleFunction φ → ∃ E c : ℕ, ∀ s : ℝ, ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, W i ∈ U.boundedStepPoints (s • φ + (c : ℝ) • U.α)) ∧
    ∀ k > (0 : ℝ), ∀ σ ∈ U.boundedStepPoints (k • s • φ), ∃ C : ℝ, ∀ x ∈ U.Ω,
      ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) ≤ C * exists_lattice_matrix_factorization W x

def VolumeApproximationByCoverDegree : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (φ : X → ℝ), U.IsConnectedFiniteCover →
  U.IsAdmissibleFunction φ → 0 < U.volume3 φ → ∀ ε > (0 : ℝ), ∃ (V : BranchedDomain X (n + 1)) (l : ℕ), 0 < l ∧
    U.ImportedBelow V ((l : ℝ) • (φ + ε • U.α)) ∧ l ^ (n + 1) * U.volume3 φ ≤ V.indexWeight

def LocalLipschitzAndGradientClosure : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι) (v : (ι → ℝ) → ℝ) (D : Set (ι → ℝ)),
  (∀ x, 0 ≤ v x) → Monotone v → (∀ x, Tendsto (fun ε : ℝ => v (x + Pi.single i₀ ε)) (𝓝[>] 0) (𝓝 (v x))) →
  (∀ x, 0 < v x → ∀ ε > (0 : ℝ), ∃ b ∈ D, ∀ i t, v x + t * b i ≤ v (x + Pi.single i₀ ε + Pi.single i t)) →
    LocallyLipschitz v ∧ ∀ x, 0 < v x → DifferentiableAt ℝ v x → (fun i => fderiv ℝ v x (Pi.single i 1)) ∈ closure D

def MonotonicityOfDirectionalDerivative : Prop := ∀ (ι : Type) [Fintype ι] (v : (ι → ℝ) → ℝ) (β : ι → ℝ), LocallyLipschitz v → (∀ x, 0 ≤ v x) →
  (∀ x, 0 < v x → DifferentiableAt ℝ v x → 0 ≤ fderiv ℝ v x β) → ∀ x, ∀ t ≥ (0 : ℝ), v x ≤ v (x + t • β)

def VolumeLipschitzAndMonotonicity : Prop := ∀ (n : ℕ) (X ι : Type) [TopologicalSpace X] [Fintype ι] (U : BranchedDomain X (n + 1))
  (B : ι → X → ℝ), U.IsConnectedFiniteCover → (∀ i, U.IsAdmissibleFunction (B i)) → LocallyLipschitz (fun x : ι → ℝ => U.volume3 (∑ i, x i • B i)) ∧
    ∀ φ β, U.IsAdmissibleFunction φ → U.IsAdmissibleFunction β → (∀ V J, U.IsLeadingScaledAuto V J → 0 ≤ V.genericLineDegree β) → U.volume3 φ ≤ U.volume3 (φ + β)

def Dual : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (β : X → ℝ), U.IsConnectedFiniteCover →
  U.IsAdmissibleFunction β → ((∀ t > (0 : ℝ), 0 < U.volume3 (U.α + t • β)) ∨ ∀ V J, U.IsLeadingScaledAuto V J → 0 ≤ V.genericLineDegree β) →
    ∀ ε > (0 : ℝ), U.Vojta (β + ε • U.α)

def IndependentWeightedSectionsOnCover : Prop := ∀ (n k r d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : BranchedDomain X n)
  (π : X' → X) (W : Fin r → X → ℂ), U.IsFiniteCover → U.IsCoveringOfDegree π d → 0 < k → (∀ i, U.IsRegularAlong (W i)) →
  LinearIndependent ℂ (fun i => U.Ω.indicator (W i)) → ∃ (s : ℕ) (F : Fin s → X' → ℂ), d * r ≤ k ^ n * s ∧
    LinearIndependent ℂ F ∧ ∀ j, F j ∈ (U.pull π).weightedBergmanSpace ((U.pull π).singularPolynomialWeight (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))

def LowerBoundCondition : Prop := ∀ (n d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : BranchedDomain X (n + 1))
  (π : X' → X) (φ : X → ℝ), U.IsFiniteCover → U.IsCoveringOfDegree π d → U.IsAdmissibleFunction φ →
    d * U.volume3 (φ - (2 * n + 4 : ℝ) • U.α) ≤ (n + 1).factorial * dim ((U.pull π).bergmanSpaceWithPotential (φ ∘ π))

def PointsVolumeLowerBound : Prop := ∀ (n μ r : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (Λ : X → ℝ)
  (ξ : Fin r → ComplexVec (n + 1)), U.IsConnectedFiniteCover → U.IsAdmissibleFunction Λ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧
    ∃ σ ∈ U.boundedStepPoints ((k : ℝ) • Λ), (∀ x ∈ U.stableLead (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.VanishesToOrderAt σ (ξ j) (k * μ)) →
    r * U.indexWeight * μ ^ (n + 1) ≤ U.volume3 (Λ + (μ : ℝ) • U.α)

def ExistsPointsWithVolumeBound : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (Λ : X → ℝ), U.IsConnectedFiniteCover →
  U.IsAdmissibleFunction Λ → 0 < μ → ∃ (r : ℕ) (ξ : Fin r → ComplexVec (n + 1)), Function.Injective ξ ∧
    (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) ∧ r * U.indexWeight * μ ^ (n + 1) ≤ U.volume3 (Λ + (μ : ℝ) • U.α) ∧
      ∀ k : ℕ, 0 < k → ∀ σ ∈ U.boundedStepPoints ((k : ℝ) • Λ), (∀ i, U.VanishesToOrderAt σ (ξ i) (k * μ)) → σ = 0

def TwistAtPointsComparison : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (ξ : Fin r → ComplexVec (n + 1)),
  U.IsConnectedFiniteCover → Function.Injective ξ → (∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0) → ∃ (V : BranchedDomain X (n + 1)) (χ : X → ℝ),
    U.IsLeadingScaledAuto V 1 ∧ V.p = U.p ∧ V.IsDifferenceOfLogWeights χ ∧
    (∀ (Λ : X → ℝ) (μ : ℕ), U.IsAdmissibleFunction Λ → ∀ f ∈ V.boundedStepPoints (Λ + (μ : ℝ) • χ),
      ∃ g ∈ U.boundedStepPoints Λ, EqOn g f V.Ω ∧ ∀ i, U.VanishesToOrderAt g (ξ i) μ) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d μ : ℕ) (L : X → ℝ), U.IsCoveringOfDegree π d → U.IsAdmissibleFunction L →
      dim ((U.pull π).boundedStepPoints (L ∘ π)) ≤
        dim ((V.pull π).boundedStepPoints ((L + (μ : ℝ) • χ) ∘ π)) + r * (d * U.indexWeight * (μ + n).choose (n + 1))

def ConfigurationWeightAndCoverFacts : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (y : X → ComplexVec (d + 2)),
  U.IsFiniteCover → U.IsNormalizedConfiguration y → U.IsLogSumOfSquares (energy y) ∧ U.IsDifferenceOfLogWeights (logSeparationSum y) ∧ U.Le 0 (logSeparationSum y) ∧
  (∀ V J, U.IsLeadingScaledAuto V J → V.IsNormalizedConfiguration y) ∧
  (∀ E : ConfigurationCover (d + 2), Continuous (E.proj y) ∧ U.IsCoveringOfDegree (E.proj y) E.deg) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.IsCoveringOfDegree π e → Continuous π → (U.pull π).IsNormalizedConfiguration (y ∘ π) ∧
    ∀ E : ConfigurationCover (d + 2), HasConfigurationCoverLift y π → HasConfigurationCoverLift y (π ∘ E.proj (y ∘ π))

def InvolutionGroup : Prop := ∀ (n d μ : ℕ) (E : ℕ → ConfigurationCover (d + 2)) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1))
  (y : X → ComplexVec (d + 2)) (L : X → ℝ), IsRecursivelyGenerated E → U.IsConnectedFiniteCover → U.IsNormalizedConfiguration y → U.IsDifferenceOfLogWeights L → 0 < μ → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).boundedStepPoints (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.volume3 (L - (1 / 2 : ℝ) • energy y + (μ + 1 : ℝ) • U.α) + η)

def HasRegularDifferenceRoots {X : Type} [TopologicalSpace X] {n d : ℕ} (U : BranchedDomain X n) (y : X → ComplexVec d) (m : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∃ r, U.IsRegularFunction r ∧ ∀ x ∈ U.Ω, r x ^ m = y x i - y x j

def ExistsRootCover : Prop := ∀ (n d m : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (y : X → ComplexVec (d + 2)),
  U.IsConnectedFiniteCover → IsOpen U.Ω → U.IsNormalizedConfiguration y → 0 < m → ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e : ℕ), 0 < e ∧
    U.IsCoveringOfDegree π e ∧ Continuous π ∧ (U.pull π).IsConnectedFiniteCover ∧ HasConfigurationCoverLift y π ∧ HasRegularDifferenceRoots (U.pull π) (y ∘ π) m

def TowerDimensionBoundWithRoots : Prop := ∀ (n d μ m : ℕ) (E : ℕ → ConfigurationCover (d + 2)) (X : Type) [TopologicalSpace X]
  (U : BranchedDomain X (n + 1)) (y : X → ComplexVec (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : X → ℝ), IsRecursivelyGenerated E → U.IsConnectedFiniteCover →
  U.IsNormalizedConfiguration y → U.Indep (fun i x => y x (b i)) 1 → U.IsDifferenceOfLogWeights L → 0 < μ → 0 < m → HasRegularDifferenceRoots U y m → ∀ η > (0 : ℝ),
    ∀ᶠ j in atTop, (dim ((U.pull ((E j).proj y)).boundedStepPoints (L ∘ (E j).proj y)) : ℝ) ≤ (E j).deg *
      ((μ + n).choose (n + 1) / μ ^ (n + 1) * U.volume3 (L - (1 / 2 - (μ + 1) / m : ℝ) • energy y) + η)

def AsymptoticDimensionBound : Prop := ∀ (n d m₀ : ℕ) (X ι : Type) [TopologicalSpace X] [Finite ι] (U : BranchedDomain X (n + 1))
  (y : X → ComplexVec (d + 2)) (b : Fin (n + 1) → Fin (d + 2)) (L : ι → X → ℝ), U.IsConnectedFiniteCover → IsOpen U.Ω → U.IsNormalizedConfiguration y →
  U.Indep (fun i x => y x (b i)) 1 → (∀ i, U.IsDifferenceOfLogWeights (L i)) → ∀ η > (0 : ℝ),
    ∃ (X' : Type) (_ : TopologicalSpace X') (π : X' → X) (e m : ℕ), 0 < e ∧ m₀ < m ∧ U.IsCoveringOfDegree π e ∧ HasConfigurationCoverLift y π ∧
      HasRegularDifferenceRoots (U.pull π) (y ∘ π) m ∧ ∀ i, ((n + 1).factorial * dim ((U.pull π).boundedStepPoints (L i ∘ π)) : ℝ) ≤
        e * (U.volume3 (L i - (1 / 2 : ℝ) • energy y) + η)

def TowerGenusLowerBound : Prop := ∀ (n d m e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X']
  (U V : BranchedDomain X (n + 1)) (J : X → ℂ) (y : X → ComplexVec (d + 2)) (κ : X → ℝ) (π : X' → X), U.IsConnectedFiniteCover → U.IsNormalizedConfiguration y →
  U.IsDifferenceOfLogWeights κ → (∀ ε > (0 : ℝ), U.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * logSeparationSum y x))) < ⊤) →
  U.IsLeadingScaledAuto V J → U.IsCoveringOfDegree π e → 0 < m → HasRegularDifferenceRoots (U.pull π) (y ∘ π) m → ∀ᶠ L in genericFlagFilter n,
    e * (n * V.indexWeight + (V.genericLineDegree κ - 2 * V.genericLineDegree (logSeparationSum y) / m)) ≤ 2 * ((V.pull π).joinedRays L).genus2

def IsPositivitySetup {X : Type} [TopologicalSpace X] {n d : ℕ} (U : BranchedDomain X (n + 1)) (y : X → ComplexVec (d + 2)) (κ : X → ℝ) : Prop :=
  U.IsConnectedFiniteCover ∧ IsOpen U.Ω ∧ U.IsNormalizedConfiguration y ∧ (∃ b : Fin (n + 1) → Fin (d + 2), U.Indep (fun i x => y x (b i)) 1) ∧
    U.IsAdmissibleWeight2 y κ

def Core : Prop := ∀ (n d M : ℕ) (X : Type) [TopologicalSpace X] (U V : BranchedDomain X (n + 1)) (y : X → ComplexVec (d + 2))
  (κ : X → ℝ) (v : ℤ × ℤ × ℤ), IsPositivitySetup U y κ → U.ImportedBelow V (U.integerWeightCombination y κ v) → ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
    (∀ m : ℕ, 1 ≤ m → m * V.indexWeight + (n * V.indexWeight + (V.genericLineDegree κ - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
    (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * V.indexWeight - (2 * n + 4) * m ^ n * ((n + 1) * V.genericLineDegree U.α) ≤ (n + 1).factorial * R m) ∧
    ∀ m ≤ M, (n + 1).factorial * R m ≤ U.volume3 (κ + (m : ℝ) • U.integerWeightCombination y κ v - (1 / 2 : ℝ) • energy y) + η

def ScaledImportIndexBound : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (y : X → ComplexVec (d + 2))
  (κ : X → ℝ), IsPositivitySetup U y κ → ∃ c : ℕ, ∀ (v : ℤ × ℤ × ℤ) (V' : BranchedDomain X (n + 1)) (l : ℕ), 0 < l →
    U.ImportedBelow V' ((l : ℝ) • U.integerWeightCombination y κ v) → ∃ V, U.ImportedBelow V (U.integerWeightCombination y κ (v + ((c : ℤ), 0, 0))) ∧
      V'.indexWeight / l ^ (n + 1) + c * ((n + 1) * V'.genericLineDegree U.α / l ^ n) ≤ V.indexWeight

def NonvanishingLimitCriterion : Prop := ∀ (n c : ℕ) (v : (Fin 3 → ℝ) → ℝ) (x k q : Fin 3 → ℝ) (A : ℝ), Continuous v → 0 < v x →
  DifferentiableAt ℝ v x → (∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z) →
  (∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) → ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
    v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
    h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
    ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
      ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) →
  0 ≤ fderiv ℝ v x (k - (2 : ℝ) • q)

def WeightPerturbationStep : Prop := BoxEstimates → BoundedWeightPerturbation

def EffectiveTwistDimensionStep : Prop := BoxEstimates → EffectiveTwistDimensionMonotonicity

def VolumeDimensionCriteriaStep : Prop := BoxEstimates → BoundedWeightPerturbation → VolumeDimensionCriteria

def VolumeAndEffectivityStep : Prop := BoxEstimates → BoundedWeightPerturbation → EffectiveTwistDimensionMonotonicity → VolumeDimensionCriteria → VolumeAndEffectivityProperties

def VolumeInvarianceStep : Prop := BoxEstimates → BoundedWeightPerturbation → EffectiveTwistDimensionMonotonicity → VolumeDimensionCriteria → VolumeAndEffectivityProperties → VolumeAndEffectivityInvariance

def CommonRefinementStep : Prop := BoxEstimates → InvariantCancellingPair

def CoverVolumeUpperBoundStep : Prop := BoxEstimates → GeometricInputs2 → VolumeDimensionCriteria → VolumeAndEffectivityProperties → CoverVolumeUpperBound

def GenericLineDegreeStep : Prop := BoxEstimates → GeometricInputs2 → ForwardDifferenceEstimates → DegreeLinearityAndAsymptotics

def AlphaVolumeSlopeStep : Prop := BoxEstimates → GeometricInputs2 → BoundedWeightPerturbation → VolumeDimensionCriteria → DegreeLinearityAndAsymptotics → AlphaVolumeAndSlopeBound

def ImportedVolumeSlopeStep : Prop := BoxEstimates → VolumeAndEffectivityProperties → VolumeAndEffectivityInvariance → AlphaVolumeAndSlopeBound → ImportedVolumeSlopeBound

def WeightedMassImplication : Prop := BoxEstimates → WedgeIndependenceAndEvaluation

def SectionFamilyDominationStep : Prop := BoxEstimates → ExistsNonvanishingSectionBound

def UniformSectionDominationStep : Prop := BoxEstimates → PointwiseL2Interpolation → WedgeIndependenceAndEvaluation → FiniteWeightedSectionDomination

def VolumeApproximationStep : Prop := BoxEstimates → BoundedWeightPerturbation → VolumeDimensionCriteria → VolumeAndEffectivityProperties → AlphaVolumeAndSlopeBound → ExistsNonvanishingSectionBound → FiniteWeightedSectionDomination → VolumeApproximationByCoverDegree

def VolumeLipschitzMonotonicityStep : Prop := BoxEstimates → VolumeAndEffectivityProperties → DegreeLinearityAndAsymptotics → ImportedVolumeSlopeBound → VolumeApproximationByCoverDegree → LocalLipschitzAndGradientClosure → MonotonicityOfDirectionalDerivative → VolumeLipschitzAndMonotonicity

def DualImplication : Prop := BoxEstimates → VolumeAndEffectivityProperties → DegreeLinearityAndAsymptotics → AlphaVolumeAndSlopeBound → VolumeLipschitzAndMonotonicity → Dual

def IndependentCoverSectionsStep : Prop := BoxEstimates → GeometricInputs2 → L2ExtensionFromSlice → IndependentWeightedSectionsOnCover

def LowerLengthBoundImplication : Prop := BoxEstimates → VolumeDimensionCriteria → IndependentWeightedSectionsOnCover → LowerBoundCondition

def PointsVolumeStep : Prop := BoxEstimates → GeometricInputs2 → VolumeDimensionCriteria → PointsVolumeLowerBound

def ExistsPointsStep : Prop := BoxEstimates → VolumeAndEffectivityProperties → PointsVolumeLowerBound → ExistsPointsWithVolumeBound

def TwistAtPointsStep : Prop := BoxEstimates → TwistAtPointsComparison

def ConfigurationFactsStep : Prop := BoxEstimates → ConfigurationWeightAndCoverFacts

def SquareStepImplication : Prop := BoxEstimates → DegreeLinearityAndAsymptotics → Dual → ExistsPointsWithVolumeBound → TwistAtPointsComparison → ConfigurationWeightAndCoverFacts → InvolutionGroup

def DifferenceRootCoverStep : Prop := BoxEstimates → ConfigurationWeightAndCoverFacts → ExistsRootCover

def TowerDimensionWithRootsStep : Prop := BoxEstimates → VolumeAndEffectivityProperties → VolumeAndEffectivityInvariance → ConfigurationWeightAndCoverFacts → InvolutionGroup → TowerDimensionBoundWithRoots

def AdmissibleSpecializationStep : Prop := BoxEstimates → ExistsRecursiveGeneration → VolumeAndEffectivityProperties → CoverVolumeUpperBound → VolumeLipschitzAndMonotonicity → ConfigurationWeightAndCoverFacts → ExistsRootCover → TowerDimensionBoundWithRoots → AsymptoticDimensionBound

def TowerGenusStep : Prop := BoxEstimates → GeometricInputs2 → DegreeLinearityAndAsymptotics → ConfigurationWeightAndCoverFacts → TowerGenusLowerBound

def CoreImplication : Prop := BoxEstimates → GeometricInputs2 → InvariantCancellingPair → EffectiveTwistDimensionMonotonicity → VolumeAndEffectivityProperties → VolumeAndEffectivityInvariance → AlphaVolumeAndSlopeBound → LowerBoundCondition → ConfigurationWeightAndCoverFacts
    → AsymptoticDimensionBound → TowerGenusLowerBound → Core

def ScaledImportStep : Prop := BoxEstimates → InvariantCancellingPair → VolumeAndEffectivityProperties → VolumeAndEffectivityInvariance → AlphaVolumeAndSlopeBound → ImportedVolumeSlopeBound → WedgeIndependenceAndEvaluation → ExistsNonvanishingSectionBound →
    ConfigurationWeightAndCoverFacts → ScaledImportIndexBound

def DirectionalDerivativeLimitStep : Prop := ForwardDifferenceEstimates → NonvanishingLimitCriterion

def PositivityImplication : Prop := BoxEstimates → VolumeAndEffectivityProperties → DegreeLinearityAndAsymptotics → AlphaVolumeAndSlopeBound → ImportedVolumeSlopeBound → VolumeApproximationByCoverDegree → MonotonicityOfDirectionalDerivative → VolumeLipschitzAndMonotonicity →
    Dual → ConfigurationWeightAndCoverFacts → Core → ScaledImportIndexBound → NonvanishingLimitCriterion → EnergyCorrectionEffective

structure VolumeEstimateSteps : Prop where
  ratioData : ForwardDifferenceEstimates
  base_estimate : LocalLipschitzAndGradientClosure
  derivEstimate : MonotonicityOfDirectionalDerivative
  ratio_input : WeightPerturbationStep
  lawExists : EffectiveTwistDimensionStep
  normBound3 : VolumeDimensionCriteriaStep
  slopeLower : VolumeAndEffectivityStep
  slopeUpper : VolumeInvarianceStep
  common : CommonRefinementStep
  local_estimates : CoverVolumeUpperBoundStep
  closing_estimate : GenericLineDegreeStep
  slope_gap_input : AlphaVolumeSlopeStep
  slopeGap : ImportedVolumeSlopeStep
  evaluation : WeightedMassImplication
  lower_estimate : SectionFamilyDominationStep
  evaluation_bound2 : UniformSectionDominationStep
  ratioBound : VolumeApproximationStep
  finalBound2 : VolumeLipschitzMonotonicityStep
  dual : DualImplication
  diamond : IndependentCoverSectionsStep
  lowerBound : LowerLengthBoundImplication
  normEstimate : PointsVolumeStep
  taylor_estimate : ExistsPointsStep
  starBound : TwistAtPointsStep
  auxiliary_exists : ConfigurationFactsStep
  star : SquareStepImplication
  star_input : DifferenceRootCoverStep
  star_consequence : TowerDimensionWithRootsStep
  deep : AdmissibleSpecializationStep
  deep_bound : TowerGenusStep
  core : CoreImplication
  betweenEstimate : ScaledImportStep
  limit : DirectionalDerivativeLimitStep
  positivity : PositivityImplication

theorem VolumeEstimateSteps.top (s : VolumeEstimateSteps) (l : BoxEstimates) (c : GeometricInputs2) (x : L2ExtensionFromSlice) (p : PointwiseL2Interpolation) (w : ExistsRecursiveGeneration) :
    EnergyCorrectionEffective := by
  have ratio_input := s.ratio_input l
  have lawExists := s.lawExists l
  have normBound3 := s.normBound3 l ratio_input
  have slopeLower := s.slopeLower l ratio_input lawExists normBound3
  have slopeUpper := s.slopeUpper l ratio_input lawExists normBound3 slopeLower
  have common := s.common l
  have local_estimates := s.local_estimates l c normBound3 slopeLower
  have closing_estimate := s.closing_estimate l c s.ratioData
  have slope_gap_input := s.slope_gap_input l c ratio_input normBound3 closing_estimate
  have slopeGap := s.slopeGap l slopeLower slopeUpper slope_gap_input
  have evaluation := s.evaluation l
  have lower_estimate := s.lower_estimate l
  have evaluation_bound2 := s.evaluation_bound2 l p evaluation
  have ratioBound := s.ratioBound l ratio_input normBound3 slopeLower slope_gap_input lower_estimate evaluation_bound2
  have finalBound2 := s.finalBound2 l slopeLower closing_estimate slopeGap ratioBound s.base_estimate s.derivEstimate
  have dual := s.dual l slopeLower closing_estimate slope_gap_input finalBound2
  have diamond := s.diamond l c x
  have lowerBound := s.lowerBound l normBound3 diamond
  have normEstimate := s.normEstimate l c normBound3
  have taylor_estimate := s.taylor_estimate l slopeLower normEstimate
  have starBound := s.starBound l
  have auxiliary_exists := s.auxiliary_exists l
  have star := s.star l closing_estimate dual taylor_estimate starBound auxiliary_exists
  have star_input := s.star_input l auxiliary_exists
  have star_consequence := s.star_consequence l slopeLower slopeUpper auxiliary_exists star
  have deep := s.deep l w slopeLower local_estimates finalBound2 auxiliary_exists star_input star_consequence
  have deep_bound := s.deep_bound l c closing_estimate auxiliary_exists
  have core := s.core l c common lawExists slopeLower slopeUpper slope_gap_input lowerBound auxiliary_exists deep deep_bound
  have betweenEstimate := s.betweenEstimate l common slopeLower slopeUpper slope_gap_input slopeGap evaluation lower_estimate auxiliary_exists
  have limit := s.limit s.ratioData
  have positivity := s.positivity l slopeLower closing_estimate slope_gap_input slopeGap ratioBound s.derivEstimate finalBound2 dual
    auxiliary_exists core betweenEstimate limit
  exact positivity

end Normalization2
end ArithmeticCore.MilnorWood2
