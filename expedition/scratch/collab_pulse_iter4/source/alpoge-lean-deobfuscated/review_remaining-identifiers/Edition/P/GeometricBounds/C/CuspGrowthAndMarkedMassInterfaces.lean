/- Reading edition
Defines weighted cusp growth budgets and combines conditional estimates for marked points,
Gram determinants, effectivity and constancy to derive the marked mass theorem.
-/

import P.GeometricBounds.M.MarkedFiltrationHeightBoundFramework
import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs

noncomputable section

open Set Filter Topology Metric

namespace ArithmeticCore.MilnorWood2.StepBounds.Size2
open Genus2 (small PowerConditionProperties)
open FiltrationDifferentials (columnMinor nthGap IsDifferentialGramMatrix)

def HasWeightedCuspGrowthBudget {X ι : Type} [TopologicalSpace X] (U : BranchedDomain X 1) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (E : ℕ) :
    Prop := ∀ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), U.HasCuspCharts β e σ r →
  ∃ b v : Fin k → ℝ, ∑ i, v i ≤ E * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧ HasLogGrowth (σ i) ψ (-b i) ∧
    ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ i s)‖ * ‖s‖ ^ (wt p * (b i + v i)) ≤ M

def IntegerPointBound : Prop := ∀ (g n : ℕ) (M M' : ℂ → PointedFiltration ℂ g n) (μ : ℂ → ℂˣ) (r : ℝ) (i : Fin n) (j : ℕ), 0 < g → 0 < r →
  (∀ p, DifferentiableOn ℂ (fun s => (M' s).coordinate9 p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M' s).order_nonpos_and_gap_encard_eq = (M' 0).order_nonpos_and_gap_encard_eq ∧ (M' s).IsStandard) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).IsForm2 (M 0).order_nonpos_and_gap_encard_eq ∧ ∃ Φ, (M s).EquivariantBasisChanges (M' s) (μ s) Φ) →
    ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(μ s * columnMinor (M' s).toSaturatedFiltration (M 0).toSaturatedFiltration) ^ j * (M s).val i j‖ ≤ B

def LocalCoordinateAndGramGrowth : Prop := ∀ (g n N : ℕ) (e : ℤ) (M M' : ℂ → PointedFiltration ℂ g n), 0 < g → importedIsModel M N e M' →
  (∀ s, (M s).IsForm2 (M 0).order_nonpos_and_gap_encard_eq ∧ IsIntegrallyClosed (M s).ring) → ∃ v ≥ (0 : ℝ),
    (∀ p : PointedFiltrationCoord n, ∃ B, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(M s).coordinate9 p‖ * ‖s‖ ^ (p.lossWeight.toNat * (e / N + v)) ≤ B) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, IsDifferentialGramMatrix (M s).toSaturatedFiltration H →
      c * ‖s‖ ^ (2 * ((∑ a, nthGap (M 0).toSaturatedFiltration a : ℕ) * (e / N) - v)) ≤ H.det.re

def CuspCoefficientGrowthBudget : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X 1)
  (M : X → PointedFiltration ℂ g n) (ψ : X → ℝ), 0 < g → U.IsFiniteCover → (∀ p, U.IsRegularFunction fun x => (M x).coordinate9 p) →
  (∀ x, (M x).IsForm2 S₀ ∧ IsIntegrallyClosed (M x).ring) →
  (∀ σ, U.IsMeromorphicPuncturedDisk σ → ∃ N e M', importedIsModel (M ∘ σ) N e M' ∧ HasLogGrowth σ ψ (-e / N)) →
    HasWeightedCuspGrowthBudget U ψ (fun p x => (M x).coordinate9 p) (fun p => p.lossWeight.toNat) (∑ i ∈ S₀, i)

def UniformWeightedBound : Prop := ∀ (k W E : ℕ) (X ι : Type) [TopologicalSpace X] (U : BranchedDomain X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ) (P : Finset ι), U.IsConnectedFiniteCover → U.IsAdmissibleFunction ψ → (∀ p, U.IsRegularFunction (c p)) → 0 < W → (∀ p ∈ P, wt p ∣ W) →
  (∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) → (∀ C : BranchedDomain X 1, C.IsFiniteCover → (∀ f, U.IsRegularFunction f → C.IsRegularFunction f) →
    (∀ σ, C.IsMeromorphicPuncturedDisk σ → U.IsMeromorphicPuncturedDisk σ) → HasWeightedCuspGrowthBudget C ψ c wt E) → ∀ ε > (0 : ℝ),
      U.Vojta ((W * (1 + E)) • ψ - (fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))) + ε • U.α)

def ConstancyFromCuspGrowthBudget : Prop := ∀ (E : ℕ) (X ι : Type) [TopologicalSpace X] (U : BranchedDomain X 1) (ψ : X → ℝ) (c : ι → X → ℂ)
  (wt : ι → ℕ), U.IsConnectedFiniteCover → (∀ p, U.IsRegularFunction (c p)) → HasWeightedCuspGrowthBudget U ψ c wt E → U.Le ψ 0 →
    ∀ p, ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, c p x = c p x'

structure FieldArithmeticInputs : Prop where
  blocks : FiltrationDifferentials.FieldArithmeticInputs
  formNormalization2 : FiltrationDifferentials.FormRepresentationInput
  jointEstimate : FiltrationDifferentials.GramExistenceAndDeterminantChange
  dualEstimates : FiltrationDifferentials.LocalGramDeterminantLowerBound
  heightInput6 : FiltrationDifferentials.AnalyticScaledCoefficientBound
  localEstimate : FiltrationDifferentials.WeightedDeterminantExtension
  positive : FiltrationDifferentials.ExponentSumNonnegOfWeightedSections
  towerInput4 : FiltrationDifferentials.AnalyticFamilyFiberRealization
  hBoxAux4 : PowerConditionProperties
  points : PointEvaluationProperties2

def DetScaledPointBoundFromInputs : Prop := FieldArithmeticInputs → IntegerPointBound

def LocalGrowthOfGramAndCoordinates : Prop := FieldArithmeticInputs → IntegerPointBound → LocalCoordinateAndGramGrowth

def CuspGrowthOfDeterminantEstimates : Prop := BoxEstimates → FieldArithmeticInputs → LocalCoordinateAndGramGrowth → CuspCoefficientGrowthBudget

def WeightedEffectivityFromInputs : Prop := BoxEstimates → FieldArithmeticInputs → UniformWeightedBound

def CuspConstancyFromBoxEstimates : Prop := BoxEstimates → ConstancyFromCuspGrowthBudget

def MarkedMassConclusionFromCuspBounds : Prop := BoxEstimates → FieldArithmeticInputs → CuspCoefficientGrowthBudget → UniformWeightedBound → ConstancyFromCuspGrowthBudget → MarkedMassEffectivityAndRigidity

structure MarkedMassReductionSteps : Prop where
  base21 : DetScaledPointBoundFromInputs
  transition4 : LocalGrowthOfGramAndCoordinates
  lowerBound9 : CuspGrowthOfDeterminantEstimates
  hundred_le_lam : WeightedEffectivityFromInputs
  constant : CuspConstancyFromBoxEstimates
  genus_bound_theorem : MarkedMassConclusionFromCuspBounds

theorem MarkedMassReductionSteps.top (s : MarkedMassReductionSteps) (l : BoxEstimates) (e : FieldArithmeticInputs) :
    MarkedMassEffectivityAndRigidity := by
  have base21 := s.base21 e
  have transition4 := s.transition4 e base21
  have lowerBound9 := s.lowerBound9 l e transition4
  have hundred_le_lam := s.hundred_le_lam l e
  have constant := s.constant l
  have genus_bound_theorem := s.genus_bound_theorem l e lowerBound9 hundred_le_lam constant
  exact genus_bound_theorem

end ArithmeticCore.MilnorWood2.StepBounds.Size2
