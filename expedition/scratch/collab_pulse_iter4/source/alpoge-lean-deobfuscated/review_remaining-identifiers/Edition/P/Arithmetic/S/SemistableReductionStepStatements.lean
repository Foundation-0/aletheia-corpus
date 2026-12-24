/- Reading edition
States the individual propositions of the semistable reduction argument, including germ
uniqueness, mid valuations, split data, insertion and contraction of nodes, and the
implications linking each step
-/

import P.Arithmetic.I.InsertingRationalLinesAtNodes

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

def ComponentGermUniqueness : Prop := holdsForAllPreModels fun _ _ F _ _ _ _ _ _ _ _ S M => ∀ (β γ : S.ComponentPlace) (Z : Finset S.ComponentPlace), γ ≠ β →
  γ ≠ S.other4 β → ∃ a : F, (∀ i, M.v i a ≤ 1) ∧ (∀ δ, δ ∈ S.nodeSupport2 ∨ δ ∈ Z ∨ δ = β ∨ δ = γ → a ∈ M.CoordPolynomial δ) ∧
    β.2.val (M.red β.1 a) = 0 ∧ γ.2.val (M.red γ.1 a) = 1

def ComponentMatchingExists : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b M' →
  ∀ π : S.ι ≃ S'.ι, (∀ i, M'.v (π i) = M.v i) → ∃ I : S.ComponentEquiv S', I.π = π ∧
    (∀ i f, M.v i f ≤ 1 → M'.red (I.π i) f = I.φ i (M.red i f)) ∧ ∃ e : S.ComponentPlace ≃ S'.ComponentPlace, ⇑e = I.mapBranch ∧ M.PreservesReductionData M' e

def Assembly : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b _ M => ∀ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b M' →
  ∀ e, M.PreservesReductionData M' e → ∀ x, ∃ γ, M.Over x γ ∧ M'.Over x (e γ)

def DirectionalRigidity : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b M' →
  ∀ e, M.PreservesReductionData M' e → ∀ β, (∀ x, M'.Over x (e β) ↔ M.Over x β) ∧ e (S.other4 β) = S'.other4 (e β) ∧ M'.branchLength (e β) = M.branchLength β

def ExistsParameterWitness : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K] (T : K),
  IntermediateField.adjoin L {T} = ⊤ → ∃ pt : Option L → Place5 L K, IsProjectiveLineParametrization T pt

def MidValuationCharacterization : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β c m, c ≠ 0 → M.IsAdmissibleScale b β c → M.IsMidValuation b β c m →
  (∀ a ∈ M.CoordPolynomial β, m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1) ∧ (∀ i, m ≠ M.v i) ∧
  (∀ γ c', c' ≠ 0 → M.IsAdmissibleScale b γ c' → M.IsMidValuation b γ c' m → γ = β ∨ γ = S.other4 β) ∧
  (β ∈ S.nodeSupport2 → size2 (m (M.par (S.other4 β))) = M.branchLength β - size2 (b c))

def SplitDataExists : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.nodeSupport2, ∀ c, M.IsAdmissibleScale b β c →
  ∃ C : ReductionChart L Ω F, IsCompatibleReductionChart b M β c C

def SplitSlopeFormula : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.nodeSupport2, ∀ c (C : ReductionChart L Ω F),
  IsCompatibleReductionChart b M β c C → ∀ l a (e e₁ e₂ : Ω), C.m (e • a) = 1 → M.v β.1 (e₁ • a) = 1 → M.v (S.other4 β).1 (e₂ • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β ∧ C.τ x = l), x.order3 a = (C.pt l).order3 (C.red (e • a)) +
      (if l = none then β.2.order3 (M.red β.1 (e₁ • a)) else 0) +
      if l = some 0 then (S.other4 β).2.order3 (M.red (S.other4 β).1 (e₂ • a)) else 0

def SplitIntegralityCriterion : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.nodeSupport2, ∀ c (C : ReductionChart L Ω F),
  IsCompatibleReductionChart b M β c C → ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.CoordPolynomial β, w a ≤ 1) →
    ∃ l, ∀ a, (∀ x, M.Over x β → C.τ x = l → x.OrderAtLeast3 0 a) → C.m a ≤ 1 → (l = none → M.v β.1 a ≤ 1) →
      (l = some 0 → M.v (S.other4 β).1 a ≤ 1) → w a ≤ 1

def MidIntegralityCriterion : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.nodeSupport2, ∀ c m, M.IsAdmissibleScale b β c → M.IsMidValuation b β c m →
  ∀ w : Valuation F ℝ≥0, (∀ e, w (algebraMap Ω F e) = b e) → (∀ a ∈ M.CoordPolynomial β, w a ≤ 1) → b c < w (M.par β) →
    ∀ a, (∀ x, M.Over x β → b c < b (x.val (M.par β)) → x.OrderAtLeast3 0 a) → m a ≤ 1 → M.v β.1 a ≤ 1 → w a ≤ 1

def InsertionSkeletonExists : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : NodalConfiguration L)
  (E : Finset S.ComponentPlace) (C : E → ReductionChart L Ω F), S.IsOneSidedNodeSet E → Nonempty (S.ExtendedPlaceInvolution C)

def InsertedModelExists : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (S : NodalConfiguration L)
  (E : Finset S.ComponentPlace) (C : E → ReductionChart L Ω F), S.IsOneSidedNodeSet E → ∀ (I : S.ExtendedPlaceInvolution C) (M : GaussianRayAgreement Ω F S), ∃ sp p, IsInsertedModel M I sp p

def InsertionPreserves (r : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : NodalConfiguration L), GaussianRayAgreement Ω F S → Prop) : Prop :=
  holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.ComponentPlace) (c : S.ComponentPlace → Ω) (C : E → ReductionChart L Ω F) (I : S.ExtendedPlaceInvolution C) sp p,
    S.IsOneSidedNodeSet E → (∀ e : E, IsCompatibleReductionChart b M e.1 (c e.1) (C e)) → IsInsertedModel M I sp p → r L Ω F b I.toSkeleton (M.modelWithSpecializationAndParameters I sp p)

def InsertionPreservesReduction : Prop := InsertionPreserves fun _ _ _ _ _ _ _ _ b _ M => IsReductionModel b M.toReductionData5 ∧ M.orthogonalCore b
def InsertionPreservesWittWeight : Prop := InsertionPreserves fun _ _ _ _ _ _ _ _ _ _ M => M.WittWeightAtLeast
def InsertionPreservesOrthogonal : Prop := InsertionPreserves fun _ _ _ _ _ _ _ _ b _ M => M.HasNodalParameters b

def MidpointInsertionExists : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ (E : Finset S.ComponentPlace) (c : S.ComponentPlace → Ω), S.IsOneSidedNodeSet E →
  (∀ β ∈ E, M.IsAdmissibleScale b β (c β)) → ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S') (e : M.ModelEmbedding M') (new : S.ComponentPlace → S'.ι),
    IsPreModel b M' ∧ IsInsertionRefinement e E new ∧ ∀ β ∈ E, M.IsMidValuation b β (c β) (M'.v (new β))

def InsertionDegreeBookkeeping : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : NodalConfiguration L)
  (M : GaussianRayAgreement Ω F S) (M' : GaussianRayAgreement Ω F S') (e : M.ModelEmbedding M') E new, S.IsOneSidedNodeSet E → IsInsertionRefinement e E new →
    (∀ i, S'.d (e.ι i) = S.d i) ∧ S'.n = S.n + E.card ∧ ∀ β ∈ E, S'.d (new β) = 0 ∧
      ∀ γ ∈ S'.nodeSupport2, γ.1 = new β ↔ γ = S'.other4 (e.up β) ∨ γ = S'.other4 (e.up (S.other4 β))

def ShortChainSlopeFormula : Prop := holdsForAllPreModels fun _ Ω _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.nodeSupport2, S.val (S.other4 β).1 ≤ 2 →
  ∀ a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.proximity2 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.SpecializesToComponent (S.other4 β).1 x), x.order3 a = β.2.order3 (M.red β.1 (c • a)) +
      if S.proximity2 β ≠ β then (S.proximity2 β).2.order3 (M.red (S.proximity2 β).1 (c' • a)) else 0

def ShortChainIntegrality : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ _ _ S M => ∀ β ∈ S.nodeSupport2, S.val (S.other4 β).1 ≤ 2 → ∀ a,
  (∀ x, M.SpecializesToComponent (S.other4 β).1 x → x.OrderAtLeast3 0 a) → M.v β.1 a ≤ 1 → M.v (S.proximity2 β).1 a ≤ 1 →
    ∀ γ : S.ComponentPlace, γ.1 = (S.other4 β).1 → a ∈ M.CoordPolynomial γ

def NodeUnitsAndExpansions : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.nodeSupport2,
  (genus2 L (S.K (S.other4 β).1) = 0 → ∃ p, M.IsRegularLocalData β p) ∧
    ∀ s s' : Ω, s ≠ 0 → s' ≠ 0 → ∃ G : F, M.v β.1 G = b s ∧ M.v (S.other4 β).1 G = b s'

def DegreeTwoTwistData : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.nodeSupport2, S.val (S.other4 β).1 = 2 →
  (S.proximity2 β).1 ≠ β.1 → ∃ (s : S.ι → Ω) (G : S.ComponentPlace → F), (∀ i, s i ≠ 0) ∧ s β.1 = 1 ∧
    size2 (b (s (S.proximity2 β).1)) = -M.branchLengthPairSum β ∧ (∀ γ ∈ S.nodeSupport2, G (S.other4 γ) = G γ ∧ M.v γ.1 (G γ) = b (s γ.1)) ∧
    (∀ x, (M.Over x β → x.order3 (G β) = 0) ∧ (M.Over x (S.proximity2 β) → x.order3 (G (S.proximity2 β)) = 0)) ∧
    β.2.order3 (M.reduceScaledValue s G β) = -1 ∧ (S.other4 β).2.order3 (M.reduceScaledValue s G (S.other4 β)) = 1 ∧
    (S.other4 (S.proximity2 β)).2.order3 (M.reduceScaledValue s G (S.other4 (S.proximity2 β))) = -1 ∧ (S.proximity2 β).2.order3 (M.reduceScaledValue s G (S.proximity2 β)) = 1

def DegreeTwoExpansionProduct : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ β ∈ S.nodeSupport2, S.val (S.other4 β).1 = 2 →
  genus2 L (S.K (S.other4 β).1) = 0 → (S.proximity2 β).1 ≠ β.1 → ∃ (p p' : F) (c : Ω), M.IsRegularLocalData β p ∧ M.IsRegularLocalData (S.proximity2 β) p' ∧
    c ≠ 0 ∧ size2 (b c) = M.branchLengthPairSum β ∧ p * p' = algebraMap Ω F c

def ChainExpansionsExist : Prop := holdsForAllPreModels fun _ Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.ContractibleComponents T → ∃ p : S.ComponentPlace → F,
  ∀ β ∈ S.nodeSupport2, (S.other4 β).1 ∈ T → M.IsRegularLocalData β (p β) ∧ (S.proximity2 β ≠ β → ∃ c, c ≠ 0 ∧ b c < 1 ∧ size2 (b c) = M.branchLengthPairSum β ∧
    p β * p (S.proximity2 β) = algebraMap Ω F c)

def ContractionSkeletonExists : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S : NodalConfiguration L) (T : Set S.ι),
  S.ContractibleComponents T → ∃ D : S.ComplementPlaceInvolution T, (∀ i ∈ T, ∃ β, (S.other4 (S.includeComplementPlace T β)).1 = i) ∧ ∀ M : GaussianRayAgreement Ω F S, ∃ sp, ∀ p β x,
    (M.exists_conjugating D sp p).Over x β ↔
      if (S.other4 (S.includeComplementPlace T β)).1 ∈ T then M.SpecializesToComponent (S.other4 (S.includeComplementPlace T β)).1 x else M.Over x (S.includeComplementPlace T β)

def ContractedModelInvariants : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ T (D : S.ComplementPlaceInvolution T) sp p, S.ContractibleComponents T →
  (∀ i ∈ T, ∃ β, (S.other4 (S.includeComplementPlace T β)).1 = i) → (∀ β x, (M.exists_conjugating D sp p).Over x β ↔
    if (S.other4 (S.includeComplementPlace T β)).1 ∈ T then M.SpecializesToComponent (S.other4 (S.includeComplementPlace T β)).1 x else M.Over x (S.includeComplementPlace T β)) →
      (M.exists_conjugating D sp p).WittWeightAtLeast ∧ (M.exists_conjugating D sp p).orthogonalCore b

def ExistsContractedModel : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ T, S.ContractibleComponents T →
  ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S') (e : M'.ModelEmbedding M), IsPreModel b M' ∧ (∀ i, i ∉ T ↔ ∃ i', e.ι i' = i) ∧
    S'.n + T.ncard = S.n ∧ (∀ β, e.up (S'.other4 β) = S.next T (e.up β)) ∧
    ∀ β ∈ S'.nodeSupport2, M'.branchLength β = if (S.other4 (e.up β)).1 ∈ T then M.branchLengthPairSum (e.up β) else M.branchLength (e.up β)

def BranchPairingCondition : Prop := holdsForAllPreModels fun _ _ _ _ _ _ _ _ _ _ b S M => ∀ β ∈ S.nodeSupport2,
  (∃ c, c ≠ 0 ∧ 2 * size2 (b c) = M.branchLength β) ∧ (∀ c, c ≠ 0 → 2 * size2 (b c) = M.branchLength β → M.IsAdmissibleScale b β c) ∧
  (∀ m m', M.IsMidpointValuation b β m → M.IsMidpointValuation b β m' → m = m') ∧ ∀ m, M.IsMidpointValuation b β m → M.IsMidpointValuation b (S.other4 β) m

def AdmissibleAction : Prop := holdsForAllPreModels fun L _ _ _ _ _ _ _ _ _ b S M => ∀ j, PreservesConstantsAndValuation L b j → M.PreservesComponentValuations j →
  ∃ (π : Equiv.Perm S.ι) (ρ : Equiv.Perm S.ComponentPlace), (∀ i, S.d (π i) = S.d i ∧ ∀ f, M.v (π i) (j.σ f) = M.v i f) ∧
    ∀ β, (ρ β).1 = π β.1 ∧ ρ (S.other4 β) = S.other4 (ρ β) ∧
      (β ∈ S.nodeSupport2 → ∀ m m', M.IsMidpointValuation b β m → M.IsMidpointValuation b (ρ β) m' → ∀ f, m' (j.σ f) = m f)

def SymmetricInsertionExists : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => ∀ q : ℤ → Prop,
  ∃ (E : Finset S.ComponentPlace) (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S') (e : M.ModelEmbedding M') (new : S.ComponentPlace → S'.ι), S.IsOneSidedNodeSet E ∧
    (∀ β ∈ S.nodeSupport2, β ∈ E ∨ S.other4 β ∈ E ↔ q (S.d β.1) ∧ q (S.d (S.other4 β).1)) ∧ IsPreModel b M' ∧ IsInsertionRefinement e E new ∧
      ∀ j, PreservesConstantsAndValuation L b j → M.PreservesComponentValuations j → M'.PreservesComponentValuations j

def Count2 : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L) (E : Finset S.ComponentPlace), S.IsConnected2 → S.HasNonnegDegrees → 0 < ∑ i, S.d i →
  S.IsOneSidedNodeSet E → E.Nonempty → (∀ β ∈ E, S.d β.1 = 0 ∧ S.d (S.other4 β).1 = 0) →
    E.card < {i | ∃ β : S.ComponentPlace, β.1 = i ∧ (β ∈ E ∨ S.other4 β ∈ E)}.ncard

def ContractibleVerticesOfEmbedding : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : NodalConfiguration L)
  (M : GaussianRayAgreement Ω F S) (M' : GaussianRayAgreement Ω F S') (e : M.ModelEmbedding M') E new, S.IsOneSidedNodeSet E → IsInsertionRefinement e E new → S.HasNonnegDegrees →
    (∀ β ∈ S.nodeSupport2, β ∈ E ∨ S.other4 β ∈ E ↔ S.d β.1 = 0 ∧ S.d (S.other4 β).1 = 0) →
      S'.ContractibleComponents (e.ι '' {i | ∃ β : S.ComponentPlace, β.1 = i ∧ (β ∈ E ∨ S.other4 β ∈ E)})

def NegativeDegreeReduction : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ _ b S M => ¬S.HasNonnegDegrees →
  ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b M' ∧ S'.n < S.n ∧ ∀ j, PreservesConstantsAndValuation L b j → M.PreservesComponentValuations j → M'.PreservesComponentValuations j

def ZeroDegreeNodeReduction : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ _ b S M => S.HasNonnegDegrees →
  (∃ β ∈ S.nodeSupport2, S.d β.1 = 0 ∧ S.d (S.other4 β).1 = 0) →
  ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b M' ∧ S'.n < S.n ∧ ∀ j, PreservesConstantsAndValuation L b j → M.PreservesComponentValuations j → M'.PreservesComponentValuations j

def StableNodeApproximation : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ _ b S M => S.IsStableDegreeData → ∀ β ∈ S.positiveDegreeBranches, ∀ η > 0,
  ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S'), IsPreModel b M' ∧ ∃ β' ∈ S'.nodeSupport2, M'.v β'.1 = M.v β.1 ∧
    (∀ a, β'.2.order3 (M'.red β'.1 a) = β.2.order3 (M.red β.1 a)) ∧ M.branchLengthPairSum β - η ≤ M'.branchLength β' ∧ M'.branchLength β' ≤ M.branchLengthPairSum β

def ComponentGermUniquenessReduction : Prop := GlobalGeometryInputs → LocalModelInputs → MainInputs2 → ComponentGermUniqueness
def ComponentMatchingStep : Prop := GlobalGeometryInputs → LocalModelInputs → ComponentMatchingExists
def GermEqualityOfInputs : Prop := GlobalGeometryInputs → LocalModelInputs → MainInputs2 → Assembly
def MainImplication2 : Prop := GlobalGeometryInputs → LocalModelInputs → ComponentGermUniqueness → Assembly → DirectionalRigidity
def ModelTransportStep : Prop := GlobalGeometryInputs → LocalModelInputs → ComponentMatchingExists → DirectionalRigidity → ModelTransportUnique
def ParameterWitnessOfInputs : Prop := FunctionFieldInputs → ExistsParameterWitness
def MidValuationStep : Prop := GlobalGeometryInputs → LocalModelInputs → ComponentGermUniqueness → MidValuationCharacterization
def SplitDataStep : Prop := GlobalGeometryInputs → LocalModelInputs → ExistsParameterWitness → MidValuationCharacterization → SplitDataExists
def SplitSlopeStep : Prop := GlobalGeometryInputs → LocalModelInputs → MidValuationCharacterization → SplitSlopeFormula
def MidIntegralityStep : Prop := GlobalGeometryInputs → LocalModelInputs → MidIntegralityCriterion
def SplitIntegralityStep : Prop := GlobalGeometryInputs → LocalModelInputs → MidIntegralityCriterion → SplitIntegralityCriterion
def InsertionSkeletonStep : Prop := InsertionSkeletonExists
def InsertedModelStep : Prop := InsertedModelExists
def InsertionReductionStep : Prop := GlobalGeometryInputs → LocalModelInputs → MidValuationCharacterization → SplitIntegralityCriterion → InsertionPreservesReduction
def InsertionWeightStep : Prop := GlobalGeometryInputs → LocalModelInputs → SplitSlopeFormula → InsertionPreservesWittWeight
def InsertionOrthogonalStep : Prop := GlobalGeometryInputs → LocalModelInputs → InsertionPreservesOrthogonal
def MidpointInsertionStep : Prop := SplitDataExists → InsertionSkeletonExists → InsertedModelExists → InsertionPreservesReduction → InsertionPreservesWittWeight → InsertionPreservesOrthogonal → MidpointInsertionExists
def InsertionDegreeStep : Prop := SkeletonAxioms → InsertionDegreeBookkeeping
def ShortChainSlopeStep : Prop := GlobalGeometryInputs → LocalModelInputs → ShortChainSlopeFormula
def ShortChainIntegralityStep : Prop := GlobalGeometryInputs → LocalModelInputs → ShortChainIntegrality
def NodeExpansionStep : Prop := GlobalGeometryInputs → LocalModelInputs → MainInputs2 → NodeUnitsAndExpansions
def DegreeTwoTwistStep : Prop := GlobalGeometryInputs → LocalModelInputs → NodeUnitsAndExpansions → DegreeTwoTwistData
def DegreeTwoProductStep : Prop := GlobalGeometryInputs → LocalModelInputs → MainInputs2 → ShortChainSlopeFormula → DegreeTwoTwistData → DegreeTwoExpansionProduct
def ChainExpansionStep : Prop := GlobalGeometryInputs → LocalModelInputs → NodeUnitsAndExpansions → DegreeTwoExpansionProduct → ChainExpansionsExist
def ContractionSkeletonStep : Prop := SkeletonAxioms → ContractionSkeletonExists
def ContractedModelStep : Prop := GlobalGeometryInputs → LocalModelInputs → ShortChainSlopeFormula → ShortChainIntegrality → ContractedModelInvariants
def ContractedModelExistsStep : Prop := GlobalGeometryInputs → LocalModelInputs → ChainExpansionsExist → ContractionSkeletonExists → ContractedModelInvariants → ExistsContractedModel
def BalancedValuationStep : Prop := GlobalGeometryInputs → LocalModelInputs → BranchPairingCondition
def EquivariantSymmetryStep : Prop := GlobalGeometryInputs → LocalModelInputs → ModelTransportUnique → MidValuationCharacterization → BranchPairingCondition → AdmissibleAction
def SymmetricInsertionStep : Prop := MidpointInsertionExists → BranchPairingCondition → AdmissibleAction → SymmetricInsertionExists
def CountingPrinciple : Prop := SkeletonAxioms → Count2
def ContractibleImageStep : Prop := SkeletonAxioms → ContractibleVerticesOfEmbedding
def NegativeDegreeStep : Prop := LocalModelInputs → TransitivityStatement → ExistsContractedModel → AdmissibleAction → NegativeDegreeReduction
def ZeroDegreeNodeStep : Prop := LocalModelInputs → TransitivityStatement → InsertionDegreeBookkeeping → ExistsContractedModel → AdmissibleAction → SymmetricInsertionExists → Count2 → ContractibleVerticesOfEmbedding → ZeroDegreeNodeReduction
def ModelReductionOfInputs : Prop := LocalModelInputs → ImportedModelsCofinite → InsertionDegreeBookkeeping → SymmetricInsertionExists → NegativeDegreeReduction → ZeroDegreeNodeReduction → SplitModelsExist
def StableApproximationStep : Prop := GlobalGeometryInputs → LocalModelInputs → MidValuationCharacterization → MidpointInsertionExists → InsertionDegreeBookkeeping → ExistsContractedModel → StableNodeApproximation
def RootStripsStep : Prop := GlobalGeometryInputs → LocalModelInputs → MainInputs2 → StableNodeApproximation → BooleanVertexApprox

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
