/- Reading edition
Defines a constant-tracked version of the statement that points are covered by centers
with multiplicities whose inverse sum is polynomially bounded, and coerces it to the
untracked form.
-/

import P.PureShimura.A.ArithmeticGroupRigidityInputs
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.U.UniformAuxiliaryStatementsLevelFour
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open MeasureTheory Filter Topology RealInnerProductSpace
section
variable (D : Datum2) {r : ℕ} [Fact r.Prime]
end
def fundamentalCoverCountBound : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 32)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∃ (p : ℕ → Vec2 D.n ℝ) (m : ℕ → ℕ), (∀ y ∈ D.X, ∃ γ ∈ D.level2 3, ∃ i, 0 < m i ∧ approxClosure D 1 (act2 γ y) (p i)) ∧
  (∀ i, p i ∈ D.X ∧ ∀ y, approxClosure D 1 y (p i) → m i ≤ {γ ∈ D.level2 3 | approxClosure D c (act2 γ y) (p i)}.encard) ∧
    ∀ s : Finset ℕ, ∑ i ∈ s, (m i : ℝ)⁻¹ ≤ (X + 2) ^ c
theorem fundamentalCoverCountBound.to_combined_input : fundamentalCoverCountBound  → OrbitCountingBound  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance fundamentalCoverCountBound.coe : Coe (fundamentalCoverCountBound ) (OrbitCountingBound ) := ⟨fundamentalCoverCountBound.to_combined_input⟩
end PureShimura2.SubdataAndModularForms
