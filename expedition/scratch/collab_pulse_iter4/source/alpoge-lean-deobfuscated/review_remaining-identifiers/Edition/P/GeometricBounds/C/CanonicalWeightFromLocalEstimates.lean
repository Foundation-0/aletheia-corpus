/- Reading edition
Combines local mean inequalities, configuration lifts, monomial integrability, and bounds
for holomorphic sections to establish the canonical weight condition for adapted atlases.
-/

import P.GeometricBounds.W.WeightedExtensionAndPositivityInputs

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2 holomorphicMeanValueAndMontel)

variable {X : Type} {n d : ℕ}

def polydisc (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) : Set (ComplexVec n) := {ζ | ∀ i, ‖ζ i - basePoint32 i‖ < ρ i}

def supportProduct {R : Type} [CommMonoid R] (a : Fin n → ℕ) (z : Fin n → R) : R := ∏ i with 0 < a i, z i

def pairwiseDiffProduct {R : Type} [CommRing R] (y : Fin d → R) : R := ∏ i, ∏ j ∈ Finset.univ.erase i, (y i - y j)

structure LocalChart3 (X : Type) (n : ℕ) where
  V : BranchedDomain X n
  J : X → ℂ
  c : ComplexVec n
  r : ℝ
  ι : ComplexVec n → X

namespace LocalChart3
variable (T : LocalChart3 X n)

def regularLocus : Set (ComplexVec n) := {ζ ∈ ball T.c (2 * T.r) | MvPolynomial.eval ζ T.V.Δ ≠ 0}

def HasBoundedLogDifference (φ : X → ℝ) (l : ComplexVec n → ℂ) : Prop :=
  ∃ C, ∀ ζ ∈ T.regularLocus, l ζ ≠ 0 ∧ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| ≤ C

def ExistsRegularLift (φ : X → ℝ) : Prop := ∃ l, DifferentiableOn ℂ l T.regularLocus ∧ T.HasBoundedLogDifference φ l

def HasMonomialComparison (y : X → ComplexVec d) (a : Fin n → ℕ) : Prop := ∃ (l : Fin d) (Y : ComplexVec n → ComplexVec d) (C : ℝ),
  ContinuousOn Y (ball T.c (2 * T.r)) ∧ (∀ ζ ∈ T.regularLocus, y (T.ι ζ) = y (T.ι ζ) l • Y ζ) ∧ ∀ ζ ∈ ball T.c (2 * T.r),
    ‖Y ζ‖ ≤ C ∧ ‖∏ i, ζ i ^ a i‖ ≤ C * ‖pairwiseDiffProduct (Y ζ)‖ ∧ ‖pairwiseDiffProduct (Y ζ)‖ ≤ C * ‖∏ i, ζ i ^ a i‖

def Adapted2 [TopologicalSpace X] (U : BranchedDomain X n) : Prop := U.IsLeadingScaledAuto T.V T.J ∧ 0 < T.r ∧ T.V.IsLocalSection T.regularLocus T.ι

end LocalChart3

variable [TopologicalSpace X]

def IsAdaptedChartCover {N : ℕ} (U : BranchedDomain X n) (T : Fin N → LocalChart3 X n) : Prop := (∀ γ, (T γ).Adapted2 U) ∧
  ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → ∃ γ, (T γ).V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι ((T γ).V.p x) = x

structure WeightedChartCover {N : ℕ} (U : BranchedDomain X n) (y : X → ComplexVec d) (κ : X → ℝ) (T : Fin N → LocalChart3 X n) (σ : Fin N → X → ℂ)
    (a : Fin N → Fin n → ℕ) (c : ℕ) : Prop where
  covers : IsAdaptedChartCover U T
  free : U.IsLogSumOfSquares (κ + (c : ℝ) • U.α)
  hSections9 : ∀ γ, U.IsRegularAlong (σ γ)
  hTransport17 : ∀ γ, (T γ).HasBoundedLogDifference U.α (σ γ ∘ (T γ).ι)
  monomial : ∀ γ, (T γ).HasMonomialComparison y (a γ)
  canonical : ∀ γ, (T γ).HasBoundedLogDifference κ fun ζ => (T γ).J ((T γ).ι ζ) / supportProduct (a γ) ζ
  admissible6 : ∀ γ, ∃ C, ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + normSq2 ((T γ).V.p x)) ≤ C * Real.exp (c * U.α x)
  jacobian : ∀ γ γ', ∃ C, ∀ ζ ∈ (T γ').regularLocus, ∀ x ∈ (T γ).V.Ω, x = (T γ').ι ζ →
    ‖σ γ x‖ ^ (2 * c) * ‖(T γ').J x‖ ^ 2 ≤ C * Real.exp (c * U.α x) * ‖(T γ).J x‖ ^ 2

def PolynomialComplementFacts : Prop := ∀ (n : ℕ) (O : Set (ComplexVec n)) (Δ : MvPolynomial (Fin n) ℂ), IsOpen O → Δ ≠ 0 →
  O ⊆ closure {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0} ∧ volume {ζ : ComplexVec n | MvPolynomial.eval ζ Δ = 0} = 0 ∧
    (Convex ℝ O → IsPreconnected {ζ ∈ O | MvPolynomial.eval ζ Δ ≠ 0})

def PolydiscMeanInequality : Prop := ∀ (n : ℕ) (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) (Δ : MvPolynomial (Fin n) ℂ) (F : ComplexVec n → ℂ),
  (∀ i, 0 < ρ i) → MvPolynomial.eval basePoint32 Δ ≠ 0 → DifferentiableOn ℂ F {ζ ∈ polydisc basePoint32 ρ | MvPolynomial.eval ζ Δ ≠ 0} →
    ENNReal.ofReal (‖F basePoint32‖ ^ 2 * ∏ i, ρ i ^ 2) ≤ ∫⁻ ζ in {ζ ∈ polydisc basePoint32 ρ | MvPolynomial.eval ζ Δ ≠ 0}, ‖F ζ‖ₑ ^ 2

def CommonChartDomainFacts : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (V : Fin N → BranchedDomain X n)
  (J : Fin N → X → ℂ), U.IsConnectedFiniteCover → (∀ γ, U.IsLeadingScaledAuto (V γ) (J γ)) →
  volume (U.p '' {x ∈ U.Ω | ∃ γ, x ∉ (V γ).Ω}) = 0 ∧ (∀ γ, ∀ x ∈ (V γ).Ω, (V γ).Ω ∈ 𝓝[U.Ω] x) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ), U.IsCoveringOfDegree π e →
      π ⁻¹' U.Ω ⊆ closure (π ⁻¹' {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω})

def ConfigurationSectionLifting : Prop := ∀ (n d e : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (V : BranchedDomain X n)
  (y : X → ComplexVec d) (π : X' → X) (O : Set (ComplexVec n)) (ι : ComplexVec n → X) (Y : ComplexVec n → ComplexVec d) (basePoint32 : ComplexVec n) (z₀ : X'),
  V.IsCoveringOfDegree π e → HasConfigurationCoverLift y π → IsOpen O → Convex ℝ O → V.IsLocalSection {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} ι →
  ContinuousOn Y O → (∀ ζ ∈ O, Function.Injective (Y ζ) ∧ (MvPolynomial.eval ζ V.Δ ≠ 0 → Y ζ = y (ι ζ))) →
  basePoint32 ∈ O → MvPolynomial.eval basePoint32 V.Δ ≠ 0 → π z₀ = ι basePoint32 →
    ∃ τ, (V.pull π).IsLocalSection {ζ ∈ O | MvPolynomial.eval ζ V.Δ ≠ 0} τ ∧ τ basePoint32 = z₀ ∧
      ∀ ζ ∈ O, MvPolynomial.eval ζ V.Δ ≠ 0 → π (τ ζ) = ι ζ

def WeightedLocalPointwiseBound : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (T : LocalChart3 X n) (φ : X → ℝ),
  U.IsConnectedFiniteCover → T.Adapted2 U → ContinuousOn φ U.Ω → T.ExistsRegularLift φ → ∃ C ≥ (0 : ℝ), ∀ (X' : Type) [TopologicalSpace X']
    (π : X' → X) (e : ℕ) (f : X' → ℂ) (M : ℝ≥0) (basePoint32 : ComplexVec n) (ρ : Fin n → ℝ) (τ : ComplexVec n → X'), U.IsCoveringOfDegree π e →
    (U.pull π).IsRegularAlong f → (U.pull π).mass2 (fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ (π z)))) ≤ M →
    (∀ i, 0 < ρ i) → basePoint32 ∈ T.regularLocus → polydisc basePoint32 ρ ⊆ ball T.c (2 * T.r) → (T.V.pull π).IsLocalSection (polydisc basePoint32 ρ ∩ T.regularLocus) τ →
    (∀ ζ ∈ polydisc basePoint32 ρ ∩ T.regularLocus, π (τ ζ) = T.ι ζ) →
      ‖f (τ basePoint32)‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ C * M * Real.exp (φ (T.ι basePoint32)) * ‖T.J (T.ι basePoint32)‖ ^ 2

def ForAllAdaptedAtlases (P : ∀ {n d N : ℕ} {X : Type} [TopologicalSpace X], BranchedDomain X n → (X → ComplexVec (d + 2)) → (X → ℝ) →
    (Fin N → LocalChart3 X n) → ℕ → Prop) : Prop :=
  ∀ (n d N c : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (y : X → ComplexVec (d + 2)) (κ : X → ℝ)
    (T : Fin N → LocalChart3 X n) (σ : Fin N → X → ℂ) (a : Fin N → Fin n → ℕ), U.IsConnectedFiniteCover → U.IsNormalizedConfiguration y →
      WeightedChartCover U y κ T σ a c → P U y κ T c

def CombinedWeightProperties : Prop := ForAllAdaptedAtlases fun U y κ T _ => ∀ v,
  U.IsAdmissibleFunction (U.integerWeightCombination y κ v) ∧ ContinuousOn (U.integerWeightCombination y κ v) U.Ω ∧ ∀ γ, (T γ).ExistsRegularLift (U.integerWeightCombination y κ v)

def FiniteMassFromChartIntegrals : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (T : Fin N → LocalChart3 X n) (G : X → ℝ),
  U.IsConnectedFiniteCover → IsAdaptedChartCover U T → ContinuousOn G U.Ω →
  (∀ γ, ∫⁻ ζ in (T γ).regularLocus, ENNReal.ofReal (G ((T γ).ι ζ) / ‖(T γ).J ((T γ).ι ζ)‖ ^ 2) < ⊤) →
    U.mass2 (fun x => ENNReal.ofReal (G x)) < ⊤

def MonomialRatioIntegrability : Prop := ∀ (n : ℕ) (a : Fin n → ℕ) (c : ComplexVec n) (R : ℝ), ∀ ε > (0 : ℝ),
  ∫⁻ ζ in ball c R, ENNReal.ofReal ((‖∏ i, ζ i ^ a i‖ ^ 2) ^ ε / ‖supportProduct a ζ‖ ^ 2) < ⊤

def PerturbedCanonicalMassFinite : Prop := ForAllAdaptedAtlases fun U y κ _ _ =>
  ∀ ε > (0 : ℝ), U.mass2 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * logSeparationSum y x))) < ⊤

def SectionsAbsorbedByShift : Prop := ForAllAdaptedAtlases fun {_ _ _ X} _ U y κ _ _ => ∀ (v : ℤ × ℤ × ℤ) (X' : Type) [TopologicalSpace X']
  (π : X' → X) (e : ℕ), U.IsCoveringOfDegree π e → HasConfigurationCoverLift y π →
    (U.pull π).bergmanSpaceWithPotential (U.integerWeightCombination y κ v ∘ π) ⊆ (U.pull π).boundedStepPoints ((κ + U.integerWeightCombination y κ v) ∘ π)

def HolomorphicSectionLowerBound : Prop := ForAllAdaptedAtlases fun {n _ _ X} _ U y κ T c => ∀ (v : ℤ × ℤ × ℤ) (k r : ℕ) (s : Fin r → X → ℂ), 0 < k →
  (∀ i, s i ∈ U.boundedStepPoints ((k : ℝ) • U.integerWeightCombination y κ v)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω, (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.IsRegularAlong f ∧
    (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (U.integerWeightCombination y κ v x + (c * (n + 2) : ℕ) * U.α x)) ∧
      exists_lattice_matrix_factorization s x₀ ^ (k : ℝ)⁻¹ * Real.exp ((c * (n + 2) : ℕ) * U.α x₀) ≤ ‖f x₀‖ ^ 2

def SectionBoundClosureExtension : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (φ G : X → ℝ) (A : Set X) (C : ℝ),
  U.IsFiniteCover → U.IsAdmissibleFunction φ → ContinuousOn G U.Ω → A ⊆ U.Ω →
  (∀ x₀ ∈ A, ∃ f, U.IsRegularAlong f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2) →
    ∀ x₀ ∈ U.Ω ∩ closure A, ∃ f, U.IsRegularAlong f ∧ (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)) ∧ G x₀ ≤ ‖f x₀‖ ^ 2

def CanonicalityCondition : Prop := ForAllAdaptedAtlases fun U y κ _ _ => U.IsAdmissibleWeight2 y κ

def PolydiscMeanReduction : Prop := holomorphicMeanValueAndMontel → L2RiemannExtension → PolynomialComplementFacts → PolydiscMeanInequality
def CommonChartDomainReduction : Prop := BoxEstimates → CommonChartDomainFacts
def ConfigurationLiftingReduction : Prop := PolynomialComplementFacts → ConfigurationSectionLifting
def WeightedPointwiseBoundReduction : Prop := BoxEstimates → PolydiscMeanInequality → WeightedLocalPointwiseBound
def CombinedWeightReduction : Prop := BoxEstimates → CombinedWeightProperties
def ChartIntegralCoverReduction : Prop := BoxEstimates → CommonChartDomainFacts → FiniteMassFromChartIntegrals
def CanonicalMassReduction : Prop := BoxEstimates → CombinedWeightProperties → FiniteMassFromChartIntegrals → MonomialRatioIntegrability → PerturbedCanonicalMassFinite
def SectionAbsorptionReduction : Prop := BoxEstimates → CommonChartDomainFacts → ConfigurationSectionLifting → WeightedLocalPointwiseBound → CombinedWeightProperties → SectionsAbsorbedByShift
def SectionLowerBoundReduction : Prop := BoxEstimates → PointwiseL2Interpolation → CommonChartDomainFacts → WeightedLocalPointwiseBound → CombinedWeightProperties → HolomorphicSectionLowerBound
def SectionClosureReduction : Prop := BoxEstimates → SectionBoundClosureExtension
def CanonicalWeightReduction : Prop := BoxEstimates → CommonChartDomainFacts → CombinedWeightProperties → PerturbedCanonicalMassFinite → SectionsAbsorbedByShift → HolomorphicSectionLowerBound → SectionBoundClosureExtension → CanonicalityCondition

theorem conclusion_of_auxiliary_bounds (hSections9 : holomorphicMeanValueAndMontel) (connected : PolynomialComplementFacts) (mean : PolydiscMeanReduction) (common : CommonChartDomainReduction)
    (lift : ConfigurationLiftingReduction) (bound : WeightedPointwiseBoundReduction) (comb : CombinedWeightReduction) (cover : ChartIntegralCoverReduction)
    (integral : MonomialRatioIntegrability) (finite : CanonicalMassReduction) (admissible6 : SectionAbsorptionReduction) (estimate2 : SectionLowerBoundReduction) (limit : SectionClosureReduction)
    (canonical : CanonicalWeightReduction) (additionLawsExistIff : BoxEstimates) (point : PointwiseL2Interpolation) : CanonicalityCondition :=
  have hc := common additionLawsExistIff
  have hb := bound additionLawsExistIff (mean hSections9 additionLawsExistIff.stepBound4 connected)
  canonical additionLawsExistIff hc (comb additionLawsExistIff) (finite additionLawsExistIff (comb additionLawsExistIff) (cover additionLawsExistIff hc) integral)
    (admissible6 additionLawsExistIff hc (lift connected) hb (comb additionLawsExistIff)) (estimate2 additionLawsExistIff point hc hb (comb additionLawsExistIff)) (limit additionLawsExistIff)

end ArithmeticCore.MilnorWood2.ArithmeticModel
