/- Reading edition
Defines the propositions used in the local estimate, including determinant minor bounds,
branch ideal properties, order control, interpolation, gadget constructions, congruence
subspaces, and the implications linking them.
-/

import P.SurfaceInequalities.B.BranchIdealsAndIntegralSpans

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

set_option linter.unusedVariables false

def ProductMinorDominates : Prop := ∀ (k ι J : Type) [Field k] [Fintype ι] [DecidableEq ι] [Fintype J] (β : Valuation k ℝ≥0)
  (A : Matrix ι J k) (B : Matrix J ι k), (∀ i j, β (A i j) ≤ 1) → (A * B).det ≠ 0 →
    ∃ σ : ι → J, Function.Injective σ ∧ β (A * B).det ≤ β (B.submatrix σ id).det

def DividedDifferenceMinorBound : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (s r n : ℕ) (b : Fin s → k) (u : Fin r → Fin s → k)
  (Λ : Fin n → Fin s × Fin s → k) (θ : ℝ), 0 ≤ θ → (∀ j π, β (Λ j π) ≤ 1) →
  (∀ a j, β (∑ π, dividedDifference4 b (u a) π * Λ j π) ≤ Real.exp θ) → ∀ (q : ℕ) (σ : Fin q → Fin r) (τ : Fin q → Fin n),
    β (Matrix.of fun i j => ∑ π, dividedDifference4 b (u (σ i)) π * Λ (τ j) π).det ≤
      Real.exp (θ + logSupDividedDifferenceDet (valuationReal β) b u r - logSupDividedDifferenceDet (valuationReal β) b u 1)

def UnitSubobjectSupFamily : Prop := ∀ (Ω V ι : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [Fintype ι] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W : Submodule Ω V) (ξ : ι → V →ₗ[Ω] Ω), HasOrthogonalBasis b ν W →
    HasOrthogonalBasis b (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W

def UnitMinorFromResidueIndependence : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (q r : ℕ) (m : Fin r → Fin q → k),
  (∀ a j, β (m a j) ≤ 1) → (∀ c : Fin q → k, (∀ j, β (c j) ≤ 1) → (∀ a, β (∑ j, c j * m a j) < 1) → ∀ j, β (c j) < 1) →
    ∃ σ : Fin q → Fin r, β (Matrix.of fun i j => m (σ i) j).det = 1

def DropBoundFromMinors : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0)
  (W : Submodule Ω V) (r : ℕ) (ξ : Fin r → V →ₗ[Ω] Ω) (y : ℝ), HasOrthogonalBasis b ν W → (∀ (q : ℕ) (σ : Fin q → Fin r)
    (e : Fin q → V), (∀ j, e j ∈ W ∧ ν (e j) ≤ 1) → b (Matrix.of fun i j => ξ (σ i) (e j)).det ≤ Real.exp y) →
      drop ν (ν ⊔ fun v => Finset.univ.sup fun a => b (ξ a v)) W ≤ y

def FiniteHyperplaneAvoidance2 : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (m : ι → ι → L), (∀ i, m i i ≠ 0) →
  ∃ l : ι → L, ∀ j, ∑ i, l i * m i j ≠ 0

def IntegralSectionProperties : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ n : ℕ,
  (∀ q, q ∈ gaussSupNormUnitBall X b n ↔ ∀ β, q * M.gen X β ^ n ∈ M.CoordPolynomial β) ∧ HasOrthogonalBasis b (gaussSupNorm X n b) (X.R n 0) ∧
  linearCombinations (valuationReal b) (gaussSupNormUnitBall X b n) ⊆ gaussSupNormUnitBall X b n ∧ ∀ n', setProduct (gaussSupNormUnitBall X b n) (gaussSupNormUnitBall X b n') ⊆ gaussSupNormUnitBall X b (n + n')

def BranchIdealProperties : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, (∀ a, inBranchIdeal M (S.other4 β) a ↔ inBranchIdeal M β a) ∧ inBranchIdeal M β 0 ∧
  (∀ a a', inBranchIdeal M β a → inBranchIdeal M β a' → inBranchIdeal M β (a + a')) ∧ (∀ a ∈ M.CoordPolynomial β, ∀ a', inBranchIdeal M β a' → inBranchIdeal M β (a * a')) ∧
  (∀ a, inBranchIdeal M β a → a ∈ M.CoordPolynomial β ∧ M.ev β a = 0) ∧ (∀ c : Ω, b c ≤ 1 → ∀ a ∈ M.CoordPolynomial β, c • a ∈ M.CoordPolynomial β) ∧
  (∀ a ∈ M.CoordPolynomial β, ∀ a' ∈ M.CoordPolynomial β, M.ev β (a + a') = M.ev β a + M.ev β a' ∧ M.ev β (a * a') = M.ev β a * M.ev β a') ∧
  (β ∈ S.nodeSupport2 → ∀ a ∈ M.CoordPolynomial β, ∀ a' ∈ M.CoordPolynomial β, M.red β.1 (M.par β * a + M.par (S.other4 β) * a') =
    M.red β.1 (M.par β) * M.red β.1 a)

def ExistsBranchEvaluationLift : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.nodeSupport2, ∃ l : F →ₗ[Ω] Ω, l 1 = 1 ∧ ∀ a ∈ M.CoordPolynomial β,
  b (l a - algebraMap L Ω (M.ev β a)) < 1 ∧ (inBranchIdeal M β a ↔ b (l a) ≤ M.v (S.other4 β).1 (M.par β))

def LocalScalarParameterDecomposition : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ β ∈ S.nodeSupport2, ∀ h ∈ M.CoordPolynomial β, ∀ μ : Ω,
  M.v (S.other4 β).1 h ≤ b μ → ∃ g ∈ M.CoordPolynomial β, ∃ a ∈ M.CoordPolynomial β, h = μ • g + M.par β * a

def LocalDerivationBound : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.CoordPolynomial β, M.gen X β * X.D a ∈ M.CoordPolynomial β ∧
  (β ∈ S.nodeSupport2 → inBranchIdeal M β (M.gen X β * X.D a))

def DerivativeOrderControl : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ β, ∀ a ∈ M.CoordPolynomial β,
  (β.2.order3 (M.red β.1 a) = 1 → HasPrescribedBranchOrder β (M.red β.1 (M.gen X β * X.D a))) ∧
  (β ∈ S.nodeSupport2 → β.2.OrderAtLeast3 2 (M.red β.1 a) → β.2.OrderAtLeast3 2 (M.red β.1 (M.gen X β * X.D a)))

def WronskianOrderControl : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ φ ∈ linearCombinations (valuationReal b) (wronskianSet X b), φ ∈ gaussSupNormUnitBall X b 15 ∧ ∀ β ∈ S.nodeSupport2, inBranchIdeal M β (φ * M.gen X β ^ 15)) ∧
  ∀ a ∈ gaussSupNormUnitBall X b 7, ∀ a' ∈ gaussSupNormUnitBall X b 7, ∀ β, (β.2.val (sectionReduction X M 7 β a) ≠ 0 → β.2.order3 (sectionReduction X M 7 β a') = 1 →
    HasPrescribedBranchOrder β (sectionReduction X M 15 β (a * X.D a' - a' * X.D a))) ∧
    (β ∈ S.nodeSupport2 → β.2.OrderAtLeast3 2 (sectionReduction X M 7 β a') → β.2.OrderAtLeast3 2 (sectionReduction X M 15 β (a * X.D a' - a' * X.D a)))

def BooleanVertexInterpolation : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L) (E : Finset S.ComponentPlace) (n : ℤ) (l : S.ComponentPlace → L), S.IsStableDegreeData →
  E ⊆ S.positiveDegreeBranches → (∀ β ∈ E, S.proximity2 β ∉ E) → 2 ≤ n → ∃ y ∈ S.gluedDifferentials n 0, ∀ β ∈ E, β.2.val (y β.1 * S.gen β ^ n) = l β

def SingleVertexSectionExists : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L) (γ : S.ComponentPlace) (n : ℤ), 0 < S.d γ.1 →
  (3 ≤ n → γ ∉ S.nodeSupport2 → ∃ y ∈ S.gluedDifferentials n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0) ∧
  (7 ≤ n → ∃ y ∈ S.gluedDifferentials n 0, γ.2.order3 (y γ.1 * S.gen γ ^ n) = 1 ∧ ∀ β ∈ S.nodeSupport2, β ≠ γ → β.2.OrderAtLeast3 2 (y β.1 * S.gen β ^ n))

def NonvanishingSectionAtVertex : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L) (γ : S.ComponentPlace) (n : ℤ), S.IsStableDegreeData → 3 ≤ n →
  ∃ y ∈ S.gluedDifferentials n 0, γ.2.val (y γ.1 * S.gen γ ^ n) ≠ 0

def SectionInterpolationProperties : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ n : ℕ,
  (3 ≤ n → ∀ γ : S.ComponentPlace, ∃ s ∈ gaussSupNormUnitBall X b n, γ.2.val (sectionReduction X M n γ s) ≠ 0) ∧
  (2 ≤ n → ∀ E ⊆ S.positiveDegreeBranches, (∀ β ∈ E, S.proximity2 β ∉ E) → ∀ l : S.ComponentPlace → L, ∃ s ∈ gaussSupNormUnitBall X b n,
    ∀ β ∈ E, β.2.val (sectionReduction X M n β s) = l β) ∧
  (7 ≤ n → ∀ γ : S.ComponentPlace, 0 < S.d γ.1 → ∃ s ∈ gaussSupNormUnitBall X b n, γ.2.order3 (sectionReduction X M n γ s) = 1 ∧
    ∀ β ∈ S.nodeSupport2, β ≠ γ → β.2.OrderAtLeast3 2 (sectionReduction X M n β s))

def IsAdmissibleZeta : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ n ≥ 2, ∀ E, BranchPairingCondition S E → ∀ β ∈ E,
  ∃ g ∈ gaussSupNormUnitBall X b n, ∀ β' ∈ E, inBranchIdeal M β' (g * M.gen X β' ^ n - if β' = β then 1 else 0)

def SplitGadgetExists : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ μ : Ω, μ ≠ 0 → b μ < 1 →
  (∀ β ∈ S.nodeSupport2, size2 (b μ) < M.branchLength β) → ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S') (T : Set S'.ι),
    IsPreModel b M' ∧ TripleMinorIndex M' T (size2 (b μ))

def NextRefinementBranchTransfer : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra Ω F] (S S' : NodalConfiguration L) (M : GaussianRayAgreement Ω F S)
  (M' : GaussianRayAgreement Ω F S') (e : M'.ModelEmbedding M) (T : Set S.ι), (∀ i ∈ T, S.val i = 2) →
  (∀ β, e.up (S'.other4 β) = S.next T (e.up β)) → (∀ i', e.ι i' ∉ T) →
    (∀ β, β ∈ S'.nodeSupport2 ↔ e.up β ∈ S.nodeSupport2) ∧ ∀ i, S'.d i = S.d (e.ι i)

def BoundedTangentFromGadget : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ T (μ : Ω), μ ≠ 0 → b μ < 1 → TripleMinorIndex M T (size2 (b μ)) →
  ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S') (E : Finset S'.ComponentPlace), IsPreModel b M' ∧ BranchLengthData b M' E μ

def IsShortOffDiagonal : Prop := holdsForAllPlaces fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genus2 Ω F → ∀ η > (0 : ℝ),
  ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S) (E : Finset S.ComponentPlace) (μ : Ω), IsAdaptedModel X b M ∧ BranchLengthData b M E μ ∧ size2 (b μ) ≤ η

def GluedModelIdealTransfer : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.ComponentPlace) (c : S.ComponentPlace → Ω) (C : E → ReductionChart L Ω F)
  (I : S.ExtendedPlaceInvolution C) sp p, S.IsOneSidedNodeSet E → (∀ e : E, IsCompatibleReductionChart b M e.1 (c e.1) (C e)) → IsInsertedModel M I sp p → IsPreModel b (M.modelWithSpecializationAndParameters I sp p) →
    (∀ β, (M.modelWithSpecializationAndParameters I sp p).gen X (S.includeDirections C β) = M.gen X β) ∧ ∀ e : E, ∀ a ∈ M.CoordPolynomial e.1,
      inBranchIdeal (M.modelWithSpecializationAndParameters I sp p) (S.includeDirections C e.1) a ↔ ∃ e₀, b e₀ ≤ b (c e.1) ∧ inBranchIdeal M e.1 (a - algebraMap Ω F e₀)

def GluedModelNonvanishing : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ (E : Finset S.ComponentPlace) (c : S.ComponentPlace → Ω) (C : E → ReductionChart L Ω F)
  (I : S.ExtendedPlaceInvolution C) sp p, S.IsOneSidedNodeSet E → (∀ e : E, IsCompatibleReductionChart b M e.1 (c e.1) (C e)) → IsInsertedModel M I sp p → ∀ (e : E) l (n : ℕ),
    ∀ s, s * M.gen X e.1 ^ n ∈ M.CoordPolynomial e.1 → e.1.2.val (sectionReduction X M n e.1 s) ≠ 0 →
      (S.insertedLinePlace C e l).2.val (sectionReduction X (M.modelWithSpecializationAndParameters I sp p) n (S.insertedLinePlace C e l) s) ≠ 0

def CongruenceSubspaceRealization : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ (P : Finset S.ComponentPlace) (c : S.ComponentPlace → Ω), FreeSplitConfiguration X b M P →
  S.IsOneSidedNodeSet P → (∀ β ∈ P, M.IsAdmissibleScale b β (c β)) → ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S') (P' : Finset S'.ComponentPlace),
    FreeSplitConfiguration X b M' P' ∧ ∀ φ, φ ∈ splitQuadraticSections X b M' P' ↔ φ ∈ gaussSupNormUnitBall X b 2 ∧
      ∀ β ∈ P, ∃ e, b e ≤ b (c β) ∧ inBranchIdeal M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)

def CertificateCoordinates : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ β ∈ S.positiveDegreeBranches, M.branchLength (S.proximity2 β) < M.branchLength β →
  ∀ k, ∀ t ∈ gaussSupNormUnitBall X b k, inBranchIdeal M β (t * M.gen X β ^ k) → (S.proximity2 β).2.order3 (sectionReduction X M k (S.proximity2 β) t) = 1 →
    ∀ γ : S.ComponentPlace, γ.1 = (S.other4 β).1 →
      M.normalizedReductionOrder Ω γ (t * M.gen X γ ^ k) = if γ = S.other4 β then 1 else if γ = S.other4 (S.proximity2 β) then -1 else 0

def BranchParameterDecomposition : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ β ∈ S.positiveDegreeBranches, M.branchLength (S.proximity2 β) < M.branchLength β →
  ∀ k, ∀ t ∈ gaussSupNormUnitBall X b k, inBranchIdeal M β (t * M.gen X β ^ k) → (S.proximity2 β).2.order3 (sectionReduction X M k (S.proximity2 β) t) = 1 →
    ∀ μ : Ω, M.branchLength (S.proximity2 β) = size2 (b μ) →
      (∀ γ : S.ComponentPlace, γ.1 = (S.other4 β).1 → γ ≠ S.other4 β → ∃ u ∈ M.CoordPolynomial γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u) ∧
      ∃ a ∈ M.CoordPolynomial β, ∃ g ∈ M.CoordPolynomial β, M.ev β g ≠ 0 ∧ t * M.gen X β ^ k = M.par β * a + M.par (S.other4 β) * μ • g

def AuxiliaryResults : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ Z : Finset S.ComponentPlace, (∀ γ ∈ Z, 0 < S.d γ.1) →
  ∃ s ∈ linearCombinations (valuationReal b) (wronskianSet X b), (∀ γ ∈ Z, HasPrescribedBranchOrder γ (sectionReduction X M 15 γ s)) ∧ ∀ β ∈ S.nodeSupport2, β ∉ Z → β.2.OrderAtLeast3 2 (sectionReduction X M 15 β s)

def ExistsDegreeFifteenSectionPair : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ E ⊆ S.positiveDegreeBranches,
  ∃ s ∈ linearCombinations (valuationReal b) (wronskianSet X b), ∃ t ∈ linearCombinations (valuationReal b) (wronskianSet X b), SectionPairData X b M E 15 s t

def ScaledLocalSpan : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ k s t, BranchLengthData b M E μ → SectionPairData X b M E k s t →
  ∀ γ, ∀ a ∈ M.CoordPolynomial γ, (γ ∈ E ∨ S.other4 γ ∈ E → inBranchIdeal M γ a) → MemLocalSectionSpan X M γ k s t (μ • a)

def SectionPairSpan : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ k n, k + 2 ≤ n → ∀ s ∈ gaussSupNormUnitBall X b k,
  ∀ t ∈ gaussSupNormUnitBall X b k, s ≠ 0 → ∀ μ : Ω, b μ ≤ 1 → (∀ γ ∉ S.nodeSupport2, MemLocalSectionSpan X M γ k s t (algebraMap Ω F μ)) →
    ∀ f, (∀ γ, MemLocalSectionSpan X M γ k s t (f * M.gen X γ ^ (k + n))) →
      ∃ u ∈ gaussSupNormUnitBall X b n, ∃ v ∈ gaussSupNormUnitBall X b n, μ • f = s * u + t * v

def Span : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, BranchLengthData b M E μ → ∀ f ∈ gaussSupNormUnitBall X b 32,
  (∀ β ∈ E, inBranchIdeal M β (f * M.gen X β ^ 32)) → μ ^ 2 • f ∈ linearCombinations (valuationReal b) (setProduct (wronskianSet X b) (gaussSupNormUnitBall X b 17))

def CongruenceLiftToHigherWeight : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ E, BranchPairingCondition S E → ∀ A ⊆ gaussSupNormUnitBall X b 2,
  ∀ φ ∈ gaussSupNormUnitBall X b 2, (∀ β ∈ E, ∃ a ∈ linearCombinations (valuationReal b) A, inBranchIdeal M β ((φ - a) * M.gen X β ^ 2)) → ∀ g ∈ gaussSupNormUnitBall X b 30,
    ∃ f ∈ gaussSupNormUnitBall X b 32, (∀ β ∈ E, inBranchIdeal M β (f * M.gen X β ^ 32)) ∧ φ * g - f ∈ linearCombinations (valuationReal b) (setProduct A (gaussSupNormUnitBall X b 30))

def ApproximateSubspaceRealization : Prop := forAllImportedModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ E μ, BranchLengthData b M E μ → ∀ A ⊆ gaussSupNormUnitBall X b 2, A.Finite →
  ∃ (S' : NodalConfiguration L) (M' : GaussianRayAgreement Ω F S') (P : Finset S'.ComponentPlace), FreeSplitConfiguration X b M' P ∧ A ⊆ splitQuadraticSections X b M' P ∧
    ∀ φ ∈ splitQuadraticSections X b M' P, ∀ β ∈ E, ∃ a ∈ linearCombinations (valuationReal b) A, inBranchIdeal M β ((μ • φ - a) * M.gen X β ^ 2)

def ApproximateQuadraticProductSpan : Prop := holdsForAllPlaces fun L Ω F _ _ _ _ _ _ X b => 2 ≤ genus2 Ω F → ∀ A ⊆ gaussSupNormUnitBall X b 2, A.Finite → ∀ η > (0 : ℝ),
  ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace) (μ : Ω), FreeSplitConfiguration X b M P ∧ μ ≠ 0 ∧ b μ ≤ 1 ∧ size2 (b μ) ≤ η ∧
    A ⊆ splitQuadraticSections X b M P ∧ ∀ φ ∈ splitQuadraticSections X b M P, ∀ g ∈ gaussSupNormUnitBall X b 30,
      μ • (φ * g) ∈ linearCombinations (valuationReal b) (setProduct (wronskianSet X b) (gaussSupNormUnitBall X b 17) ∪ setProduct A (gaussSupNormUnitBall X b 30))

def WeightedTensorUnitBall : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ P ⊆ S.nodeSupport2,
  HasOrthogonalBasis b (spanGauge b (splitQuadraticSections X b M P)) (X.R 2 0) ∧
    ∀ q ∈ X.R 2 0, spanGauge b (splitQuadraticSections X b M P) q ≤ 1 ↔ q ∈ splitQuadraticSections X b M P

def LengthSumBound : Prop := holdsForAllPreModels fun L Ω F _ _ _ _ _ _ X b S M => ∀ P, FreeSplitConfiguration X b M P → ∀ (n : ℕ) (G : Fin n → F)
  (c : Fin n → Ω) (κ : Ω), κ ≠ 0 → b κ ≤ 1 → (∀ j, c j ≠ 0 ∧ b (c j) ≤ 1 ∧ c j • G j ∈ splitQuadraticSections X b M P) →
    (∀ q ∈ gaussSupNormUnitBall X b 2, κ • q ∈ linearCombinations (valuationReal b) (.range G)) → ∑ β ∈ P, M.branchLength β ≤ n * size2 (b κ) + ∑ j, size2 (b (c j))

def DropBoundFromBranchNorms : Prop := ForAllBranchFrames fun L Ω F _ _ _ _ _ X β s b => ∀ (r : ℕ) (u : Fin r → Fin s → Ω)
  (ξ : Fin r → F →ₗ[Ω] Ω) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace) (θ : ℝ), 0 ≤ θ → FreeSplitConfiguration X β M P →
  (∀ a, ∀ η ∈ X.R 2 0, ξ a η = pair2 X b (u a) η) → (∀ η ∈ splitQuadraticSections X β M P, ∀ a, β (ξ a η) ≤ Real.exp θ) →
    drop (spanGauge β (splitQuadraticSections X β M P)) (spanGauge β (splitQuadraticSections X β M P) ⊔ fun η => Finset.univ.sup fun a => β (ξ a η))
      (X.R 2 0) ≤ θ + logSupDividedDifferenceDet (valuationReal β) b u r - logSupDividedDifferenceDet (valuationReal β) b u 1

def InfiniteDepthScaling : Prop := ForAllBranchFrames fun L Ω F _ _ _ _ _ X β s b => ∀ (w n : ℕ) (e : Fin n → F) (δ : ℝ) (κ : Ω), 0 < w →
  β κ * Real.exp δ ≤ 1 → LocalCondition2 (valuationReal β) X b w e δ →
    (∀ j, κ • e j ∈ gaussSupNormUnitBall X β w) ∧ ∀ q ∈ gaussSupNormUnitBall X β w, κ • q ∈ linearCombinations (valuationReal β) (.range e)

def ScaledQuadraticMultiplierMembership : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (g ν : ℕ)
  (G : ∀ w, Fin (dim g w) → F) (q q' κ μ : Ω) (φ : F), b κ ≤ 1 → b μ ≤ 1 → b q' ≤ b q →
  (∀ w ∈ ({2, 7, 17, 30, 32} : Finset ℕ), (∀ j, κ • G w j ∈ gaussSupNormUnitBall X b w) ∧
    ∀ f ∈ gaussSupNormUnitBall X b w, κ • f ∈ linearCombinations (valuationReal b) (.range (G w))) → setProduct (gaussSupNormUnitBall X b 2) (gaussSupNormUnitBall X b 30) ⊆ gaussSupNormUnitBall X b 32 →
  φ ∈ gaussSupNormUnitBall X b 2 → (∀ f ∈ gaussSupNormUnitBall X b 30, μ • (φ * f) ∈ linearCombinations (valuationReal b) (setProduct (wronskianSet X b) (gaussSupNormUnitBall X b 17) ∪
    setProduct (.range fun j : Fin (dim g 2) => (if ν ≤ j then κ else q' * κ) • G 2 j) (gaussSupNormUnitBall X b 30))) →
      (μ * κ ^ 4) • φ ∈ quadraticMultiplierSet (valuationReal b) X 7 17 G q ν

def ProductMinorStep : Prop := ProductMinorDominates
def BlockRowDetStep : Prop := DeterminantSupCharacterization → ProductMinorDominates → DividedDifferenceMinorBound
def UnitSubobjectSupStep : Prop := NormMeanDegreeAxioms → UnitSubobjectSupFamily
def ResidueMinorStep : Prop := UnitMinorFromResidueIndependence
def DropBoundStep : Prop := NormMeanDegreeAxioms → UnitSubobjectSupFamily → UnitMinorFromResidueIndependence → DropBoundFromMinors
def DiagonalFunctionalStep : Prop := FiniteHyperplaneAvoidance2
def RationalLogTangentStep : Prop := AuxiliaryInputs → IntegralSectionProperties
def BranchIdealStep : Prop := AuxiliaryInputs → BranchIdealProperties
def PreliminariesStep : Prop := AuxiliaryInputs → BranchIdealProperties → ExistsBranchEvaluationLift
def LocalDecompositionOfInputs : Prop := AuxiliaryInputs → BranchIdealProperties → LocalScalarParameterDecomposition
def DerivativeIdealStep : Prop := AuxiliaryInputs → BranchIdealProperties → LocalDerivationBound
def DerivativeOrderStep : Prop := AuxiliaryInputs → DerivativeOrderControl
def WronskianOrderStep : Prop := AuxiliaryInputs → IntegralSectionProperties → BranchIdealProperties → LocalDerivationBound → DerivativeOrderControl → WronskianOrderControl
def BooleanInterpolationStep : Prop := AuxiliaryInputs → BooleanVertexInterpolation
def SingleVertexStep : Prop := AuxiliaryInputs → SingleVertexSectionExists
def NonvanishingVertexStep : Prop := AuxiliaryInputs → BooleanVertexInterpolation → SingleVertexSectionExists → NonvanishingSectionAtVertex
def SectionExistenceStep : Prop := AuxiliaryInputs → BooleanVertexInterpolation → SingleVertexSectionExists → NonvanishingSectionAtVertex → SectionInterpolationProperties
def AdmissibleZetaStep : Prop := AuxiliaryInputs → IntegralSectionProperties → BranchIdealProperties → ExistsBranchEvaluationLift → SectionInterpolationProperties → IsAdmissibleZeta
def SplitGadgetStep : Prop := AuxiliaryInputs → SplitGadgetExists
def RefinementTransferStep : Prop := SkeletonAxioms → NextRefinementBranchTransfer
def BoundedTangentStep : Prop := AuxiliaryInputs → NextRefinementBranchTransfer → BoundedTangentFromGadget
def ShortOffDiagonalStep : Prop := AuxiliaryInputs → SplitGadgetExists → BoundedTangentFromGadget → IsShortOffDiagonal
def GluedIdealStep : Prop := AuxiliaryInputs → BranchIdealProperties → ExistsBranchEvaluationLift → GluedModelIdealTransfer
def GluedNonvanishingStep : Prop := AuxiliaryInputs → GluedModelNonvanishing
def CongruenceSubspaceStep : Prop := AuxiliaryInputs → IntegralSectionProperties → GluedModelIdealTransfer → GluedModelNonvanishing → CongruenceSubspaceRealization
def CertificateStep : Prop := AuxiliaryInputs → IntegralSectionProperties → BranchIdealProperties → CertificateCoordinates
def CurveNeighborhoodStep : Prop := AuxiliaryInputs → IntegralSectionProperties → BranchIdealProperties → LocalScalarParameterDecomposition → CertificateCoordinates → BranchParameterDecomposition
def PrescribedOrderStep : Prop := AuxiliaryInputs → FiniteHyperplaneAvoidance2 → IntegralSectionProperties → BranchIdealProperties → WronskianOrderControl → SectionInterpolationProperties → AuxiliaryResults
def SectionPairExistenceOfInputs : Prop := AuxiliaryInputs → IntegralSectionProperties → WronskianOrderControl → AuxiliaryResults → ExistsDegreeFifteenSectionPair
def ScaledLocalSpanOfInputs : Prop := AuxiliaryInputs → IntegralSectionProperties → BranchIdealProperties → BranchParameterDecomposition → ScaledLocalSpan
def SectionPairSpanStep : Prop := AuxiliaryInputs → IntegralSectionProperties → BranchIdealProperties → SectionPairSpan
def SpanOfInputs : Prop := AuxiliaryInputs → IntegralSectionProperties → BranchIdealProperties → ExistsDegreeFifteenSectionPair → ScaledLocalSpan → SectionPairSpan → Span
def CongruenceLiftStep : Prop := AuxiliaryInputs → IntegralSectionProperties → BranchIdealProperties → ExistsBranchEvaluationLift → IsAdmissibleZeta → CongruenceLiftToHigherWeight
def ApproximateSubspaceStep : Prop := AuxiliaryInputs → IntegralSectionProperties → BranchIdealProperties → ExistsBranchEvaluationLift → SectionInterpolationProperties → CongruenceSubspaceRealization → ApproximateSubspaceRealization
def CombinedApproxStep : Prop := AuxiliaryInputs → IntegralSectionProperties → IsShortOffDiagonal → Span → CongruenceLiftToHigherWeight → ApproximateSubspaceRealization → ApproximateQuadraticProductSpan
def WeightedTensorStep : Prop := AuxiliaryInputs → UnitSubobjectSupFamily → IntegralSectionProperties → ExistsBranchEvaluationLift → WeightedTensorUnitBall
def LengthSumStep : Prop := AuxiliaryInputs → ProductMinorDominates → IntegralSectionProperties → ExistsBranchEvaluationLift → LengthSumBound
def BranchNormStep : Prop := AuxiliaryInputs → BranchNormAgreement
def BranchDropStep : Prop := AuxiliaryInputs → DividedDifferenceMinorBound → DropBoundFromMinors → WeightedTensorUnitBall → BranchNormAgreement → DropBoundFromBranchNorms
def InfiniteDepthScalingReduction : Prop := AuxiliaryInputs → BranchNormAgreement → InfiniteDepthScaling
def LeadingSpaceStep : Prop := ScaledQuadraticMultiplierMembership
def LocalMinorStep : Prop := AuxiliaryInputs → SectionInterpolationProperties → BranchNormAgreement → DropBoundFromBranchNorms → LocalMinorBound
def RefinedMinorStep : Prop := AuxiliaryInputs → IntegralSectionProperties → ApproximateQuadraticProductSpan → LengthSumBound → DropBoundFromBranchNorms → InfiniteDepthScaling → ScaledQuadraticMultiplierMembership → RefinedLocalMinorBound

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
