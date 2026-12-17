/- Reading edition
Defines propositions on chart inversion, glued Riemann–Roch counts, node equations, pole
sum functions, branch centres, genus bounds and cofinite good reduction, each with an
implication listing its inputs.
-/

import P.Arithmetic.V.ValuedFunctionFieldStatementCatalog

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def ComponentGermUniqueness : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.ComponentPlace), EnumeratesGaussValuations b V.v f → (∀ β ∈ B, V.IsRegular3 f β) →
  ∃ g ∈ V.A Ω f, ∀ β ∈ B, ∀ β' ∈ B, V.ev β g = V.ev β' g → V.Auxiliary3 Ω f β β'

def ComponentGermUniquenessReduction : Prop := RegularityOfEnumeration → ComponentGermUniqueness

def FiniteHyperplaneAvoidance2 : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (φ : F → L), EnumeratesGaussValuations b V.v f →
  (∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, φ (a + a') = φ a + φ a' ∧ φ (a * a') = φ a * φ a') →
  (∀ (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → φ (algebraMap Ω F c) = l) →
    ∃ β, V.IsRegular3 f β ∧ ∀ a ∈ V.A Ω f, V.ev β a = φ a

def DiagonalFunctionalStep : Prop := FunctionFieldInputs → GaussNormProperties2 → GaussPointPolynomialNorm → ClosureToolkitHolds → RegularityOfEnumeration → ResidueDiskOrderSum → ResidueDiskRootCount → FiniteHyperplaneAvoidance2

def orthogonalCore : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, EnumeratesGaussValuations b V.v f →
  (∀ x : Place5 Ω F, x.OrderAtLeast3 0 f → b (x.val f) ≤ 1 → ∃ β, V.Compatibility2 b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 → (∃ i, V.v i = w) ∨
    ∃ β, V.IsRegular3 f β ∧ ∀ a ∈ V.A Ω f, w (a - mapConstant Ω (V.ev β a)) < 1

def BranchCentreReduction : Prop := FunctionFieldInputs → GaussPointCriterion → RegularityOfEnumeration → FiniteHyperplaneAvoidance2 → orthogonalCore

def InverseConstantShiftProperties : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (l : L), EnumeratesGaussValuations b V.v f → EnumeratesGaussValuations b V.v (f - mapConstant Ω l)⁻¹ ∧
  (∀ β, (V.IsRegular3 (f - mapConstant Ω l)⁻¹ β ↔ ¬(V.IsRegular3 f β ∧ V.ev β f = l)) ∧
    (¬V.IsRegular3 f β ↔ V.IsRegular3 (f - mapConstant Ω l)⁻¹ β ∧ V.ev β (f - mapConstant Ω l)⁻¹ = 0)) ∧
  ∀ β β', V.Auxiliary3 Ω f β β' → V.ev β f ≠ l → V.Auxiliary3 Ω (f - mapConstant Ω l)⁻¹ β β'

def InversionPreservesChartStep : Prop := FunctionFieldInputs → GaussPointCriterion → ClosureToolkitHolds → RegularityOfEnumeration → InverseConstantShiftProperties

def PowerPerturbationPreservesRegularity : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, EnumeratesGaussValuations b V.v f → ∀ g ∈ V.A Ω f, ∃ n : ℕ, ∀ ν : L,
  EnumeratesGaussValuations b V.v (f ^ n + mapConstant Ω ν * g) ∧ (∀ x : Place5 Ω F, x.OrderAtLeast3 0 (f ^ n + mapConstant Ω ν * g) ↔ x.OrderAtLeast3 0 f) ∧
    ∀ β, V.IsRegular3 (f ^ n + mapConstant Ω ν * g) β ↔ V.IsRegular3 f β

def PowerPerturbationReduction : Prop := FunctionFieldInputs → GaussPointCriterion → ClosureToolkitHolds → RegularityOfEnumeration → PowerPerturbationPreservesRegularity

def OrderSumBound : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, EnumeratesGaussValuations b V.v f → V.IsRegular3 f β → ∀ a ∈ V.A Ω f, (∀ i, V.v i a = 1) →
  ∑ᶠ (x) (_ : V.Compatibility2 b f β x), x.order3 a = ∑ᶠ (β') (_ : V.Auxiliary3 Ω f β β'), β'.2.order3 (V.red β'.1 a)

def AuxiliaryConclusionReduction : Prop := FunctionFieldInputs → ClosureToolkitHolds → RegularityOfEnumeration → ResidueDiskOrderSum → ComponentGermUniqueness → orthogonalCore → PowerPerturbationPreservesRegularity → OrderSumBound

def LocalOrderComparison : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β a, EnumeratesGaussValuations b V.v f → V.IsRegular3 f β → a ≠ 0 →
  ∑ᶠ (x) (_ : V.Compatibility2 b f β x), x.order3 a = ∑ᶠ (β') (_ : V.Auxiliary3 Ω f β β'), V.normalizedReductionOrder Ω β' a

def TangentSolutionStep : Prop := FunctionFieldInputs → GaussNormProperties2 → GaussPointPolynomialNorm → SimultaneousValuationApproximation → ClosureToolkitHolds → RegularityOfEnumeration → OrderSumBound → LocalOrderComparison

def ReductionDimensionBound : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ (W : Submodule Ω F) (U : Submodule L (∀ i, S.K i)), HasOrthogonalBasis b (supValuation3 V.v) W →
  Module.Finite L U → (∀ a ∈ W, (∀ i, V.v i a ≤ 1) → (fun i => V.red i a) ∈ U) → finrank Ω W ≤ finrank L U ∧
    (finrank L U ≤ finrank Ω W → ∀ y ∈ U, ∃ a ∈ W, ∀ i, V.v i a ≤ 1 ∧ V.red i a = y i)

def ReductionDimensionStep : Prop := ClosureToolkitHolds → ReductionDimensionBound

def GluedRiemannRochCount : Prop :=
  ∀ (L : Type) [Field L] (S : NodalConfiguration L) (y : ∀ i, S.K i) (B : Finset S.ComponentPlace) (π : S.ComponentPlace → S.ComponentPlace),
  (∀ i (l : L), y i ≠ algebraMap L _ l) → (∀ β ∈ B, β.2.OrderAtLeast3 0 (y β.1) ∧ (π β).2.OrderAtLeast3 0 (y (π β).1) ∧ π β ∉ B) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ U : Submodule L (∀ i, S.K i), Module.Finite L U ∧
      (∀ q, q ∈ U ↔ (∀ β : S.ComponentPlace, β.2.OrderAtLeast3 (n * min 0 (β.2.order3 (y β.1))) (q β.1)) ∧
        ∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) ∧
      (finrank L U + B.card + ∑ i, genus2 L (S.K i) : ℤ) = n * ∑ i, (principalDivisor L (y i)).poleDegree + S.n

def GluedRiemannRochStep : Prop := FunctionFieldInputs → GluedRiemannRochCount

def GenusBoundAndCompatibleLifting : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (B : Finset S.ComponentPlace) (π : S.ComponentPlace → S.ComponentPlace), EnumeratesGaussValuations b V.v f →
  (∀ β ∈ B, V.Auxiliary3 Ω f β (π β) ∧ π β ∉ B) → ∑ i, genus2 L (S.K i) + B.card + 1 ≤ genus2 Ω F + S.n ∧
    (genus2 Ω F + S.n ≤ ∑ i, genus2 L (S.K i) + B.card + 1 → ∀ q : ∀ i, S.K i,
      (∀ β, V.IsRegular3 f β → β.2.OrderAtLeast3 0 (q β.1)) → (∀ β ∈ B, β.2.val (q β.1) = (π β).2.val (q (π β).1)) →
        ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i)

def GenusBoundAndLiftingReduction : Prop := FunctionFieldInputs → GaussPointCriterion → FiniteSubspaceOrthonormal → ClosureToolkitHolds → RegularityOfEnumeration → PoleDegreeAdditive → ReductionDimensionBound → GluedRiemannRochCount → GenusBoundAndCompatibleLifting

def NodalReductionConsequences : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.GluingAndGenusBound b f →
  2 * (genus2 Ω F + S.n) = 2 * ∑ i, genus2 L (S.K i) + S.nodeSupport2.card + 2 ∧
  (∀ q : ∀ i, S.K i, (∀ β, V.IsRegular3 f β → β.2.OrderAtLeast3 0 (q β.1)) →
    (∀ β ∈ S.nodeSupport2, β.2.val (q β.1) = (S.other4 β).2.val (q (S.other4 β).1)) → ∃ a ∈ V.A Ω f, ∀ i, V.red i a = q i) ∧
  ∀ β β', V.IsRegular3 f β → (V.Auxiliary3 Ω f β β' ↔ β' = β ∨ β' = S.other4 β)

def NodalReductionConsequencesStep : Prop := FunctionFieldInputs → ClosureToolkitHolds → RegularityOfEnumeration → GenusBoundAndCompatibleLifting → NodalReductionConsequences

def LocalBumpFunctions : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (β : S.ComponentPlace) (y : S.K β.1), V.GluingAndGenusBound b f → V.IsRegular3 f β → β.2.OrderAtLeast3 0 y →
  ∃ s ∈ V.A Ω f, ∃ a ∈ V.A Ω f, V.ev β s = 1 ∧ (∀ i, i ≠ β.1 → i ≠ (S.other4 β).1 → V.v i s < 1) ∧
    V.red β.1 a = y * V.red β.1 s ∧ (β ∈ S.nodeSupport2 → V.red (S.other4 β).1 a = β.2.val y • V.red (S.other4 β).1 s)

def LocalBumpFunctionsStep : Prop := FunctionFieldInputs → ClosureToolkitHolds → RegularityOfEnumeration → NodalReductionConsequences → LocalBumpFunctions

def LocalModelAtPrime : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.GluingAndGenusBound b f → V.IsRegular3 f β → ∀ a ∈ V.Loc β (V.Compatibility2 b f β),
  ∃ s ∈ V.A Ω f, V.ev β s = 1 ∧ s * a ∈ V.A Ω f

def LocalModelFromCharts : Prop := FunctionFieldInputs → ClosureToolkitHolds → RegularityOfEnumeration → LocalBumpFunctions → LocalModelAtPrime

def ApproxClosureIsGerm : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f β, V.GluingAndGenusBound b f → V.IsRegular3 f β → V.Germ b β (V.Compatibility2 b f β)

def ApproxClosureGermReduction : Prop := FunctionFieldInputs → ClosureToolkitHolds → RegularityOfEnumeration → LocalOrderComparison → NodalReductionConsequences → LocalBumpFunctions → LocalModelAtPrime → ApproxClosureIsGerm

def MonomialDependenceOfManyValues : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (C : Place5 k F → Prop) (u : F)
  (n : ℕ) (r : Fin (n + 1) → F), u ≠ 0 → (∀ x, C x → x.OrderAtLeast3 0 u ∧ ∀ j, x.OrderAtLeast3 0 (r j)) →
  ∑ᶠ (x) (_ : C x), x.order3 u = n → ∃ c : Fin (n + 1) → k, c ≠ 0 ∧ ∀ x, C x → x.OrderAtLeast3 0 ((∑ j, c j • r j) / u)

def MonomialDependenceOfInputs : Prop := FunctionFieldInputs → MonomialDependenceOfManyValues

def NodeLocalRingGeneration : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.nodeSupport2, ∀ C, V.Germ b β C → V.Germ b (S.other4 β) C →
  ∀ a ∈ V.Loc β C, ∀ a' ∈ V.Loc β C, β.2.order3 (V.red β.1 a) = 1 → V.v (S.other4 β).1 a < 1 →
  (S.other4 β).2.order3 (V.red (S.other4 β).1 a') = 1 → V.v β.1 a' < 1 → ∀ r ∈ V.Loc β C,
    ∃ e : Ω, b e ≤ 1 ∧ ∃ r₁ ∈ V.Loc β C, ∃ r₂ ∈ V.Loc β C, r = algebraMap Ω F e + a * r₁ + a' * r₂

def NodeLocalRingStep : Prop := FunctionFieldInputs → ClosureToolkitHolds → MonomialDependenceOfManyValues → NodeLocalRingGeneration

def PartnerValuationLowerBound : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.nodeSupport2, ∀ C t, V.Germ b β C → V.Germ b (S.other4 β) C →
  V.ValuationSeparation2 β (S.other4 β) C t → ∃ s : ℝ≥0, 0 < s ∧ ∀ a ∈ V.Loc β C, β.2.order3 (V.red β.1 a) = 1 → s ≤ V.v (S.other4 β).1 a

def PartnerValuationStep : Prop := FunctionFieldInputs → ClosureToolkitHolds → PartnerValuationLowerBound

def NodeProductEquation : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ β ∈ S.nodeSupport2, ∀ C t, V.Germ b β C → V.Germ b (S.other4 β) C →
  V.ValuationSeparation2 β (S.other4 β) C t → ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.order3 (V.red β.1 x) = 1 ∧
    (S.other4 β).2.order3 (V.red (S.other4 β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c

def NodeProductEquationStep : Prop := FunctionFieldInputs → ClosureToolkitHolds → NodeLocalRingGeneration → PartnerValuationLowerBound → NodeProductEquation

def NodalShiftInverse : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.GluingAndGenusBound b f → ∃ l : L, V.GluingAndGenusBound b (f - mapConstant Ω l)⁻¹

def NodalShiftInverseStep : Prop := InverseConstantShiftProperties → NodalShiftInverse

def ValuationCentreInChart : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (w : Valuation F ℝ≥0), V.GluingAndGenusBound b f → (∀ c, w (algebraMap Ω F c) = b c) →
  w f ≤ 1 → ∃ β, V.IsRegular3 f β ∧ (w f < 1 → V.ev β f = 0) ∧ ∀ a ∈ V.Loc β (V.Compatibility2 b f β), w a ≤ 1

def ValuationCentreStep : Prop := GaussPointCriterion → RegularityOfEnumeration → orthogonalCore → LocalModelAtPrime → ValuationCentreInChart

def ExistenceOfCompatibleCover : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, V.GluingAndGenusBound b f → ∃ sp : Place5 Ω F → S.ComponentPlace,
  (∀ β, V.Germ b β fun x => sp x = β ∨ sp x = S.other4 β) ∧
  (∀ β ∈ S.nodeSupport2, ∀ x, sp x = β ∨ sp x = S.other4 β ↔ V.Compatibility2 b f β x) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) →
    ∃ β, ∀ a ∈ V.Loc β fun x => sp x = β ∨ sp x = S.other4 β, w a ≤ 1

def AtlasFinitenessInput : Prop := FunctionFieldInputs → RegularityOfEnumeration → orthogonalCore → InverseConstantShiftProperties → NodalReductionConsequences → ApproxClosureIsGerm → NodalShiftInverse → ValuationCentreInChart → ExistenceOfCompatibleCover

def ModelExistenceOfUniformSpreadGain : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (X : Frame Ω F), V.GluingAndGenusBound b f →
  (∀ β ∈ S.nodeSupport2, ∃ t, V.ValuationSeparation2 β (S.other4 β) (V.Compatibility2 b f β) t) → ∃ sp par, IsAdaptedModel X b ⟨V, sp, par⟩

def NodalReductionStatementStep : Prop := FunctionFieldInputs → GaussPointCriterion → LocalDerivationBound → ClosureToolkitHolds → TwistedSupOrthonormal → NodalReductionConsequences → NodeProductEquation → ExistenceOfCompatibleCover → ModelExistenceOfUniformSpreadGain

def SeparatedPoleChoiceExists : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), IsResidueSetting L b →
  ∀ B : Finset Ω, ∃ p, SeparatedPoleChoice b B p

def SeparatedPoleChoiceStep : Prop := SeparatedPoleChoiceExists

def PoleSumGaussPoint : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), SeparatedPoleChoice b B p → ∀ π₀ ∈ B.offDiag,
  IsGaussValuation2 b w (normalizedCoordinate2 x π₀.1 π₀.2) → (∀ π ∈ B.offDiag, w (poleFunction x p π) ≤ 1) ∧ IsGaussValuation2 b w (∑ π ∈ B.offDiag, poleFunction x p π)

def PoleSumGaussStep : Prop := GaussNormProperties2 → GaussPointCriterion → GaussPointPolynomialNorm → PoleSumGaussPoint

def PoleSumGaussConverse : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (w : Valuation F ℝ≥0), SeparatedPoleChoice b B p →
  (∀ c, x ≠ algebraMap Ω F c) → IsGaussValuation2 b w (∑ π ∈ B.offDiag, poleFunction x p π) →
    ∃ π ∈ B.offDiag, IsGaussValuation2 b w (normalizedCoordinate2 x π.1 π.2)

def PoleSumConverseStep : Prop := GaussPointCriterion → PoleSumGaussConverse

def PoleSumRegularity : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (y : Place5 Ω F), SeparatedPoleChoice b B p →
  (∀ c, x ≠ algebraMap Ω F c) → (y.OrderAtLeast3 0 (∑ π ∈ B.offDiag, poleFunction x p π) → ∀ π ∈ B.offDiag, y.OrderAtLeast3 0 (poleFunction x p π)) ∧
    ((y.OrderAtLeast3 0 x → y.val x ∈ B) → y.OrderAtLeast3 0 (∑ π ∈ B.offDiag, poleFunction x p π) ∧ b (y.val (∑ π ∈ B.offDiag, poleFunction x p π)) ≤ 1)

def PoleSumRegularityStep : Prop := FunctionFieldInputs → PoleSumRegularity

def PoleFunctionChartMembership : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ (x : F) (B : Finset Ω) (p : Ω × Ω → Ω) (β : S.ComponentPlace), SeparatedPoleChoice b B p → ∀ π₀ ∈ B.offDiag,
  V.z β.1 = normalizedCoordinate2 x π₀.1 π₀.2 → ¬β.2.OrderAtLeast3 0 (S.X β.1).x → ∀ π ∈ B.offDiag, V.IsRegular3 (poleFunction x p π) β

def PoleFunctionChartStep : Prop := FunctionFieldInputs → ClosureToolkitHolds → PoleFunctionChartMembership

def FilteredChartTreeExists : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : Place5 Ω F, y.OrderAtLeast3 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) →
    ∃ (S : NodalConfiguration L) (V : ReductionData5 F S) (f : F), IsReductionModel b V ∧ V.AdaptedReductionData b X B f ∧
      ∀ w, (∃ i, V.v i = w) ↔ ∃ π ∈ B.offDiag, IsGaussValuation2 b w (normalizedCoordinate2 X.x π.1 π.2)

def FilteredChartTreeStep : Prop := FunctionFieldInputs → GaussPointCriterion → GaussPointPolynomialNorm → GaussPointsFinite → Reduction2 → ClosureToolkitHolds → SeparatedPoleChoiceExists →
  PoleSumGaussPoint → PoleSumGaussConverse → PoleSumRegularity → PoleFunctionChartMembership → FilteredChartTreeExists

def LowerBoundOfNonnegativeFirstMoment : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.AdaptedReductionData b X B f → ∀ π ∈ B.offDiag, ∀ β,
  (∀ β', V.Auxiliary3 Ω f β β' → (V.Vanishes β (normalizedCoordinate2 X.x π.1 π.2)⁻¹ → V.Vanishes β' (normalizedCoordinate2 X.x π.1 π.2)⁻¹) ∧
    ∀ e, b (e - π.1) ≤ b (π.2 - π.1) → V.Vanishes β (normalizedCoordinate2 X.x e (e + π.2 - π.1)) → V.Vanishes β' (normalizedCoordinate2 X.x e (e + π.2 - π.1))) ∧
  ∀ y e, V.Compatibility2 b f β y → y.OrderAtLeast3 0 X.x → y.val X.x = e → e ∈ B → b (e - π.1) ≤ b (π.2 - π.1) →
    V.Vanishes β (normalizedCoordinate2 X.x e (e + π.2 - π.1))

def FirstMomentLowerBoundReduction : Prop := FunctionFieldInputs → ClosureToolkitHolds → RegularityOfEnumeration → LowerBoundOfNonnegativeFirstMoment

def BranchCentreExists : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.AdaptedReductionData b X B f → V.IsRegular3 f β → ∃ a : Ω,
  (∀ β', V.Auxiliary3 Ω f β β' → V.normalizedReductionOrder Ω β' (X.x - algebraMap Ω F a) ≠ 0) ∧
    ∀ y, V.Compatibility2 b f β y → y.OrderAtLeast3 0 X.x → y.val X.x ∈ B → y.val X.x = a

def BranchCentreStep : Prop := FunctionFieldInputs → GaussPointCriterion → ClosureToolkitHolds → RegularityOfEnumeration → LowerBoundOfNonnegativeFirstMoment → BranchCentreExists

def FrameDifferentOrder : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) (P : Place5 k F),
  (∀ c : k, X.x ≠ algebraMap k F c) ∧ (P.OrderAtLeast3 0 X.x → 0 ≤ X.K P) ∧ ∀ u c : k, u ≠ 0 →
    P.order3 (u • X.x + algebraMap k F c) ≠ 0 → X.K P = P.order3 (u • X.x + algebraMap k F c) - 1

def FrameDifferentOrderStep : Prop := FunctionFieldInputs → FrameDifferentOrder

def LocalUpCountIdentity : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β (a : Ω), V.AdaptedReductionData b X B f → V.IsRegular3 f β →
  (∀ β', V.Auxiliary3 Ω f β β' → V.normalizedReductionOrder Ω β' (X.x - algebraMap Ω F a) ≠ 0) →
  (∀ y, V.Compatibility2 b f β y → y.OrderAtLeast3 0 X.x → y.val X.x ∈ B → y.val X.x = a) →
    (∀ β', V.Auxiliary3 Ω f β β' → S.branchCanonicalOrder β' = V.normalizedReductionOrder Ω β' (X.x - algebraMap Ω F a) - 1) ∧
    V.up b X f β - V.descentMultiplicity Ω f β =
      V.identifiedPlaceCount Ω f β - {y | V.Compatibility2 b f β y ∧ y.order3 (X.x - algebraMap Ω F a) ≠ 0}.ncard

def LocalUpCountStep : Prop := FunctionFieldInputs → ClosureToolkitHolds → RegularityOfEnumeration → LocalOrderComparison → FrameDifferentOrder → LocalUpCountIdentity

def LocalOrderDifferenceBoundAndEquality : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β, V.AdaptedReductionData b X B f → V.IsRegular3 f β →
  V.up b X f β - V.descentMultiplicity Ω f β ≤ 2 * ((V.identifiedPlaceCount Ω f β : ℤ) - 1) ∧
    (2 * ((V.identifiedPlaceCount Ω f β : ℤ) - 1) ≤ V.up b X f β - V.descentMultiplicity Ω f β → V.ShiftChainCondition b X f β)

def LocalOrderDifferenceBoundReduction : Prop := FunctionFieldInputs → ClosureToolkitHolds → RegularityOfEnumeration → LocalOrderComparison → BranchCentreExists → FrameDifferentOrder → LocalUpCountIdentity → LocalOrderDifferenceBoundAndEquality

def ExistsRepresentativesWithGenusBounds : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f β₀, V.AdaptedReductionData b X B f → V.IsRegular3 f β₀ →
  ∃ R : Finset S.ComponentPlace, β₀ ∈ R ∧ V.DisjointSupport Ω f R ∧ ∑ β ∈ R, V.up b X f β = 2 * (genus2 Ω F : ℤ) - 2 ∧
    ∑ β ∈ R, V.descentMultiplicity Ω f β ≤ ∑ i, (2 * (genus2 L (S.K i) : ℤ) - 2)

def BranchPartitionStep : Prop := FunctionFieldInputs → RegularityOfEnumeration → orthogonalCore → FrameDifferentOrder → ExistsRepresentativesWithGenusBounds

def DisjointBranchGenusBound : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f (R : Finset S.ComponentPlace), EnumeratesGaussValuations b V.v f → V.DisjointSupport Ω f R →
  ∑ i, (genus2 L (S.K i) : ℤ) + ∑ β ∈ R, ((V.identifiedPlaceCount Ω f β : ℤ) - 1) + 1 ≤ genus2 Ω F + S.n

def DisjointBranchGenusStep : Prop := RegularityOfEnumeration → GenusBoundAndCompatibleLifting → DisjointBranchGenusBound

def ShiftChainAndGenusBound : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.AdaptedReductionData b X B f → (∀ β, V.IsRegular3 f β → V.ShiftChainCondition b X f β) ∧
  ∃ R : Finset S.ComponentPlace, V.DisjointSupport Ω f R ∧
    (genus2 Ω F + S.n : ℤ) ≤ ∑ i, (genus2 L (S.K i) : ℤ) + ∑ β ∈ R, ((V.identifiedPlaceCount Ω f β : ℤ) - 1) + 1

def ShiftChainGenusStep : Prop := RegularityOfEnumeration → LocalOrderDifferenceBoundAndEquality → ExistsRepresentativesWithGenusBounds → DisjointBranchGenusBound → ShiftChainAndGenusBound

def RefinedNodalModelExists : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ (X : Frame Ω F) B f, V.AdaptedReductionData b X B f →
  ∃ (S' : NodalConfiguration L) (V' : ReductionData5 F S'), IsReductionModel b V' ∧ V'.GluingAndGenusBound b f ∧ Set.range V'.v = Set.range V.v ∧
    ∀ β ∈ S'.nodeSupport2, ∃ a : Ω, V'.ValuationSeparation2 β (S'.other4 β) (V'.Compatibility2 b f β) (X.x - algebraMap Ω F a)

def RefinedNodalModelStep : Prop := RegularityOfEnumeration → ShiftChainAndGenusBound → RefinedNodalModelExists

def GaussianRayModelExists : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (X : Frame Ω F) (B : Finset Ω), B.offDiag.Nonempty →
  (∀ y : Place5 Ω F, y.OrderAtLeast3 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B) → ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel X b M ∧
    (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, IsGaussValuation2 b w (normalizedCoordinate2 X.x π.1 π.2)) ∧
    ∀ β ∈ S.nodeSupport2, ∃ a : Ω, M.v β.1 (X.x - algebraMap Ω F a) ≠ M.v (S.other4 β).1 (X.x - algebraMap Ω F a)

def GaussianRayModelStep : Prop := ModelExistenceOfUniformSpreadGain → FilteredChartTreeExists → RefinedNodalModelExists → GaussianRayModelExists

def GaussianModelTransitive : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (X : Frame Ω F) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel X b M → S.IsConnected2

def GaussianModelTransitiveStep : Prop := FunctionFieldInputs → ClosureToolkitHolds → GaussianModelTransitive

def StableBranchSetExists : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t =>
  ∀ C : WeightedCopyFamily L F t, ∃ B : Finset Ω, B.offDiag.Nonempty ∧
  (∀ y : Place5 Ω F, y.OrderAtLeast3 0 C.X.x → C.X.K y ≠ 0 → y.val C.X.x ∈ B) ∧ ∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B

def StableBranchSetStep : Prop := FunctionFieldInputs → FrameDifferentOrder → StableBranchSetExists

def DerivationCompatibility : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t =>
  ∀ (C : WeightedCopyFamily L F t) (b : NormalizedPlace L t) (B : Finset Ω) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S),
  (∀ γ : Ω ≃ₐ[C.N.1] Ω, ∀ a ∈ B, γ a ∈ B) →
  (∀ w, (∃ i, M.v i = w) ↔ ∃ π ∈ B.offDiag, IsGaussValuation2 b.1 w (normalizedCoordinate2 C.X.x π.1 π.2)) → C.HasInvariantValuations b M

def SetupStep : Prop := DerivationCompatibility

def CofinitePairGaussAgreement : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t =>
  ∀ (x : F) (B : Finset Ω),
  AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ π ∈ B.offDiag, ∀ w, IsGaussValuation2 b.1 w (normalizedCoordinate2 x π.1 π.2) ↔ IsGaussValuation2 b.1 w x

def CofinitePairGaussStep : Prop := NormMeanDegreeAxioms → GaussPointCriterion → ScaledPointsAreResidueSettings → CofinitePairGaussAgreement

def CofiniteGaussIntegrality : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t =>
  ∀ x a : F, (∀ c, x ≠ algebraMap Ω F c) →
  AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ w, IsGaussValuation2 b.1 w x → w a ≤ 1

def CofiniteGaussIntegralityStep : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → GaussNormProperties2 → GaussPointPolynomialNorm → ScaledPointsAreResidueSettings → CofiniteGaussIntegrality

def CofiniteStabilizerFixes : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ N N' : FiniteIntermediateField L t,
  AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ γ : Ω ≃ₐ[N.1] Ω, b.IsPullbackBy γ b → ∀ a ∈ N'.1, γ a = a

def CofiniteStabilizerStep : Prop := NormMeanDegreeAxioms → ScaledPointsAreResidueSettings → CofiniteStabilizerFixes

def CofiniteResidueTriviality : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t =>
  ∀ C : WeightedCopyFamily L F t, AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.IsPullbackBy γ b →
  ∀ f, (∀ w, IsGaussValuation2 b.1 w C.X.x → w f ≤ 1) → ∀ w, IsGaussValuation2 b.1 w C.X.x → w (C.ρ γ f - f) < 1

def CofiniteResidueStep : Prop := FunctionFieldInputs → NormMeanDegreeAxioms → GaussNormProperties2 → GaussPointPolynomialNorm → GaussPointsFinite → TraceCharpolyIntegral → ScaledPointsAreResidueSettings →
  FrameDifferentOrder → CofiniteGaussIntegrality → CofiniteStabilizerFixes → CofiniteResidueTriviality

def CofiniteGoodReduction : Prop := holdsForParameterSettings fun L Ω F _ _ _ _ _ t =>
  ∀ C : WeightedCopyFamily L F t, AlmostEverywhereOnPlaces C.Good ∧
  AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel C.X b.1 M ∧ ∀ i, IsGaussValuation2 b.1 (M.v i) C.X.x

def CofiniteGoodReductionStep : Prop := NormMeanDegreeAxioms → ScaledPointsAreResidueSettings → GaussianRayModelExists → GaussianModelTransitive → StableBranchSetExists → CofinitePairGaussAgreement → CofiniteResidueTriviality →
  CofiniteGoodReduction

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
