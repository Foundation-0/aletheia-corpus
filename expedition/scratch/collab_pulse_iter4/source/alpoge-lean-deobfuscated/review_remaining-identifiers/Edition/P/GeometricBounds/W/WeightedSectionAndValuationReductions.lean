/- Reading edition
Defines existence conditions for nonzero weighted sections and reduction principles
connecting analytic estimates, atlas data, and valuation inequalities to a logarithmic
Wronskian bound.
-/

import P.GeometricBounds.U.UniformExplicitBoundStatements
import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open ArithmeticModel
open Hyperbolic2 (ComplexVec)

def NonzeroSectionOfEffectiveWeight : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (y : X → ComplexVec (d + 2))
  (b : Fin n → Fin (d + 2)) (Λ : X → ℝ), U.IsConnectedFiniteCover → U.IsNormalizedConfiguration y → U.Indep (fun i x => y x (b i)) 1 →
    ContinuousOn Λ U.Ω → U.Vojta Λ → ∃ g ∈ U.bergmanSpaceWithPotential (Λ + (n + 1 : ℝ) • energy y), g ≠ 0

def CanonicalWeightedSectionExistence : Prop := ∀ (n d e : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (y : X → ComplexVec (d + 2))
  (κ : X → ℝ) (b : Fin n → Fin (d + 2)), U.IsConnectedFiniteCover → U.IsNormalizedConfiguration y → U.Indep (fun i x => y x (b i)) 1 →
  U.IsAdmissibleWeight2 y κ → (∀ ε > (0 : ℝ), U.Vojta (κ - energy y + ε • U.α)) → U.Vojta ((e : ℝ) • energy y - U.α) →
    ∀ j : ℕ, ∃ h ∈ U.boundedStepPoints ((j + n + 3 : ℝ) • κ - (j : ℝ) • energy y), h ≠ 0

def AtlasSectionToValuationBound : Prop := ForAllAtlasData fun {_ K} _ _ _ _ {_ _ y _} A U c => ∀ m j : ℕ,
  (∃ h ∈ U.boundedStepPoints ((m : ℝ) • A.lossWeight U c - (j : ℝ) • energy (ComplexPoint.evalFamily y)), h ≠ 0) → ∃ f : K, f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ a,
      O.valuation (y a ^ j * f) ≤ O.valuation (A.monomialVolumeRatio b) ^ m

def ChartInputsToFiberDifferential : Prop := BoxEstimates → PointwiseL2Interpolation → CommonChartDomainFacts → NonzeroSectionOfEffectiveWeight
def FiberDifferentialToWeightedSections : Prop := BoxEstimates → NonzeroSectionOfEffectiveWeight → CanonicalWeightedSectionExistence
def AtlasInputsToSectionValuationBound : Prop := BoxEstimates → CombinedWeightProperties → AtlasPatchesExist → AtlasEtaleNormalized → AtlasSectionToValuationBound
def CombinedInputsToLogWronskianBound : Prop := DerivationBasisFacts → MonomialChartModelExistence → CompatibleSectionExistence → UniformWeightedBound → MonomialJacobianValuation → GoodModelExistence → JacobianChartChange → AtlasPatchesExist →
  AtlasEtaleNormalized → AtlasSectionToValuationBound → CanonicalWeightedSectionExistence → CanonicalityCondition → EnergyCorrectionEffective → LogWronskianValuationBound

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
