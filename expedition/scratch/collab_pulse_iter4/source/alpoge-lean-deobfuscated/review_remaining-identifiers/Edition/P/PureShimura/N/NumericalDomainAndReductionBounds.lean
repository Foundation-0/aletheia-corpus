/- Reading edition
Defines a uniform-in-dimension statement template and states numerical bounds on the
period domain, local chart existence, separated kernel sums, reduction-theory bounds and a
bounded generator field condition.
-/

import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.U.UniformAuxiliaryStatementsLevelFour
import P.PureShimura.E.ExplicitLipschitzWeightedNorm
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
open MeasureTheory Metric
section
variable (D : Datum2)
end
def uniformInDimension (degree19 : ℕ) (Sₜ : PureShimuraBounds2.WeightedTensor.KernelTestBounds) (P : ℕ → Datum2 → Prop) : Prop := ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector ((PureShimuraBounds2.WeightedTensor.Condition n).conj2 (Sₜ)) degree19 PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => 0 < c ∧ ∀ D : Datum2, D.n ≤ n → P c D
def NumericalDomainBounds : Prop := uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D => ∀ x ∈ D.X, ∀ y ∈ D.X, 0 < rho2 D x y ∧ rho2 D x y * (1 + domainSeparation D y x / c) ≤ 1 ∧
  1 ≤ rho2 D x y * (1 + domainSeparation D y x) ^ c ∧ (∀ v, hPolar D x v ≤ (1 + √(domainSeparation D y x)) ^ c * hPolar D y v) ∧
  (∀ T : ℝ, (∀ v, hPolar D x v ≤ T * hPolar D y v) → 0 ≤ T → domainSeparation D y x ≤ c * (1 + T)) ∧
  ‖star (D.co y x) ⬝ᵥ (D.twistedKillingForm y).map ofReal *ᵥ D.co y x‖ ≤ c * min 1 (domainSeparation D y x) ∧ hPolar D y y ≤ c ∧
  ∀ v w, hPolar D y (ad D.L ℝ v *ᵥ w) ≤ hPolar D y v * hPolar D y w ∧ (v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ w) ^ 2 ≤ hPolar D y v * hPolar D y w
theorem NumericalDomainBounds.to_combined_input : NumericalDomainBounds  → NumericalBounds  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance NumericalDomainBounds.coe : Coe (NumericalDomainBounds ) (NumericalBounds ) := ⟨NumericalDomainBounds.to_combined_input⟩
def LocalChartExistence : Prop := uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D => ∀ t y, IsAdmissible14 D t y → ∃ d ≤ domainComplexDimension D, (t = 1 → d = domainComplexDimension D) ∧ ∃ β χ, LocalAlgebraicChart c D t y (d := d) β χ
theorem LocalChartExistence.to_combined_input : LocalChartExistence  → RankStatement  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance LocalChartExistence.coe : Coe (LocalChartExistence ) (RankStatement ) := ⟨LocalChartExistence.to_combined_input⟩
def LipschitzNormReduction : Prop := ModelDimensionFormula → NumericalDomainBounds → LocalChartExistence → explicitLipschitzWeightedNorm
def SeparatedKernelSumBound : Prop := uniformInDimension (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 16)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D => ∀ (δ R : ℝ) (k : ℕ) (s : Finset (Vec2 D.n ℝ)), ∀ x ∈ D.X, 0 < δ → δ ≤ 1 → 0 ≤ R → c ≤ k →
  (∀ y ∈ s, y ∈ D.X ∧ R ≤ domainSeparation D x y ∧ ∀ y' ∈ s, y ≠ y' → δ ≤ domainSeparation D y y') →
    ∑ y ∈ s, √(rho2 D x y ^ k) ≤ c * (1 + 1 / (k * δ)) ^ c / (1 + R / c) ^ (k / 4)
theorem SeparatedKernelSumBound.to_combined_input : SeparatedKernelSumBound  → uniformAuxiliaryChartBounds  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance SeparatedKernelSumBound.coe : Coe (SeparatedKernelSumBound ) (uniformAuxiliaryChartBounds ) := ⟨SeparatedKernelSumBound.to_combined_input⟩
def KernelSumReduction : Prop := ModelDimensionFormula → NumericalDomainBounds → latticePointPackingBound → SeparatedKernelSumBound
def ReductionTheoryBounds : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ (M Z : ℕ) y, IsReduced2 D Z y → (∃ P : IntGL D.n, ∀ i, hPolar D y (countable_algebraicClosure_rat (matrixCentralizer (P.1ᵀ i))) ≤ (X + Z + 2) ^ c) ∧
  ∀ γ ∈ D.level2 M, γ ≠ 1 → 3 ∣ M → 1 ≤ (X + Z + 2) ^ c * domainSeparation D y (act2 γ y) ∧ M ≤ (X + Z + 2) ^ c * (1 + domainSeparation D y (act2 γ y)) ^ c
theorem ReductionTheoryBounds.to_combined_input : ReductionTheoryBounds  → boundedBasisAndDisplacement  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance ReductionTheoryBounds.coe : Coe (ReductionTheoryBounds ) (boundedBasisAndDisplacement ) := ⟨ReductionTheoryBounds.to_combined_input⟩
def PeakSectionReduction : Prop := ModelDimensionFormula → NumericalDomainBounds → SeparatedKernelSumBound → ReductionTheoryBounds → PeakSectionApprox
def BoundedGeneratorAlgebraField : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 8)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => IsField (Algebra.adjoin ℚ (boundedIntegralGeneratorData D)) ∧ ∃ S : Set (SquareMatrix D.n ℤ),
  (Submodule.span ℚ (Transfer4.queryKey '' S) : Set (SquareMatrix D.n ℚ)) = boundedIntegralGeneratorData D ∧ ∀ ω ∈ S, ∀ y ∈ D.X, ∀ v,
    hPolar D y (ω.map Int.cast *ᵥ v) ≤ (X + 2) ^ c * hPolar D y v
theorem BoundedGeneratorAlgebraField.to_combined_input : BoundedGeneratorAlgebraField  → boundedUnitGenerators  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance BoundedGeneratorAlgebraField.coe : Coe (BoundedGeneratorAlgebraField ) (boundedUnitGenerators ) := ⟨BoundedGeneratorAlgebraField.to_combined_input⟩
end PureShimura2.SubdataAndModularForms
