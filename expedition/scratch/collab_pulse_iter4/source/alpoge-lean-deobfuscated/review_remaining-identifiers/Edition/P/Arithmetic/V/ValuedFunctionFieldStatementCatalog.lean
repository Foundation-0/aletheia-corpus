/- Reading edition
Defines the catalog of propositions about Gauss points, valuation extensions, orthonormal
bases, norms, root counts and pole degrees, each paired with an implication recording the
inputs used to prove it.
-/

import P.Arithmetic.V.ValuedFunctionFieldReductionFramework

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def GaussNormProperties2 : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), IsResidueSetting L b → GaussNormAxioms L b

def GaussNormStep : Prop := GaussNormProperties2

def GaussPointCriterion : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F),
  ((∀ c, w (algebraMap Ω F c) = b c) → (IsGaussValuation2 b w z ↔ w z ≤ 1 ∧ ∀ l : L, ¬w (z - mapConstant Ω l) < 1)) ∧
  (IsGaussValuation2 b w z → w z = 1 ∧ IsGaussValuation2 b w z⁻¹ ∧ (∀ c : Ω, z ≠ algebraMap Ω F c) ∧
    ∀ u e : Ω, b u = 1 → b e ≤ 1 → IsGaussValuation2 b w (algebraMap Ω F u * z + algebraMap Ω F e))

def GaussPointCriterionStep : Prop := GaussPointCriterion

def GaussPointPolynomialNorm : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), IsGaussValuation2 b w z →
  (∀ p, w (aeval z p) = gaussNorm2 b p) ∧ Transcendental Ω z ∧
  ∀ (J : Type) [Finite J] (r : J → Ω⟮z⟯), ∃ (p : J → Polynomial Ω) (q : Polynomial Ω), gaussNorm2 b q = 1 ∧
    ∀ j, w (r j) = gaussNorm2 b (p j) ∧ (r j : F) * aeval z q = aeval z (p j)

def GaussPolynomialNormStep : Prop := GaussNormProperties2 → GaussPointPolynomialNorm

def GaussValuationExists : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z →
  ∃ w : Valuation Ω⟮z⟯ ℝ≥0, IsGaussValuation2 b w (AdjoinSimple.gen Ω z)

def GaussValuationExistsStep : Prop := GaussNormProperties2 → GaussValuationExists

def AlgebraicValuationExtension : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
  (v : Valuation K ℝ≥0), ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def AlgebraicExtensionStep : Prop := AlgebraicValuationExtension

def ValueGroupPreservedAlgebraic : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [Algebra.IsAlgebraic K F]
  (w₀ : Valuation K ℝ≥0) (w : Valuation F ℝ≥0), IsValueGroupPreservingExtension b w₀ → (∀ r, w (algebraMap K F r) = w₀ r) → IsValueGroupPreservingExtension b w

def ValueGroupAlgebraicStep : Prop := ValueGroupPreservedAlgebraic

def GaussPointRestriction : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), IsGaussValuation2 b w z → IsValueGroupPreservingExtension b (w.comap (algebraMap Ω⟮z⟯ F)) ∧
  (∀ w', IsGaussValuation2 b w' z ↔ ∀ r : Ω⟮z⟯, w' r = w r) ∧ (Algebra.IsAlgebraic Ω⟮z⟯ F → IsValueGroupPreservingExtension b w)

def GaussPointRestrictionStep : Prop := GaussNormProperties2 → GaussPointPolynomialNorm → ValueGroupPreservedAlgebraic → GaussPointRestriction

def SimultaneousValuationApproximation : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, IsValueGroupPreservingExtension b (v i)) → ∀ (a : ι → F) (s : ℝ≥0), 0 < s → ∃ f, ∀ i, v i (f - a i) < s

def ApproximationFromSmallBasis : Prop := GaussNormProperties2 → SimultaneousValuationApproximation

def FiniteExtensionsOfValuation : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (w₀ : Valuation K ℝ≥0), IsValueGroupPreservingExtension b w₀ → ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧
    ∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w

def FiniteExtensionsStep : Prop := AlgebraicValuationExtension → ValueGroupPreservedAlgebraic → SimultaneousValuationApproximation → FiniteExtensionsOfValuation

def GaussPointsFinite : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z → FiniteDimensional Ω⟮z⟯ F →
  ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ EnumeratesGaussValuations b v z

def GaussPointsFiniteStep : Prop := GaussValuationExists → AlgebraicValuationExtension → GaussPointRestriction → FiniteExtensionsOfValuation → GaussPointsFinite

def Reduction2 : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0)
  (z : ι → F), Function.Injective v → (∀ i, IsGaussValuation2 b (v i) (z i)) →
    ∃ (S : NodalConfiguration L) (V : ReductionData5 F S) (e : S.ι ≃ ι), IsReductionModel b V ∧ ∀ i, V.v i = v (e i) ∧ V.z i = z (e i)

def ReductionOfStandardCharts : Prop := FunctionFieldInputs → GaussNormProperties2 → GaussPointCriterion → GaussPointPolynomialNorm → Reduction2

def AutomorphismMovesIntegral : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, IsValueGroupPreservingExtension b (v i)) → ∀ σ : F ≃ₐ[Ω] F, IsOfFinOrder σ → σ ≠ 1 → ∀ i, (∃ j, ∀ a, v j a = v i (σ a)) →
    ∃ a, (∀ j, v j a ≤ 1) ∧ v i (σ a - a) = 1

def AutomorphismMovesStep : Prop := SimultaneousValuationApproximation → AutomorphismMovesIntegral

def GaloisOrthonormalBasis : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F] [IsGalois K F]
  (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), Function.Injective v →
  (∀ i, IsValueGroupPreservingExtension b (v i)) → (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) →
    HasOrthogonalBasis w₀ (supValuation3 v) (⊤ : Submodule K F)

def GaloisOrthonormalStep : Prop := AutomorphismMovesIntegral → GaloisOrthonormalBasis

def FiniteOrthonormalBasis : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), IsValueGroupPreservingExtension b w₀ →
  (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) → HasOrthogonalBasis w₀ (supValuation3 v) (⊤ : Submodule K F)

def FiniteOrthonormalStep : Prop := NormMeanDegreeAxioms → AlgebraicValuationExtension → ValueGroupPreservedAlgebraic → FiniteExtensionsOfValuation → GaloisOrthonormalBasis → FiniteOrthonormalBasis

def GaussFamilyOrthonormalBasis : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (i : ι),
  FiniteDimensional Ω⟮z⟯ F → EnumeratesGaussValuations b v z → HasOrthogonalBasis ((v i).comap (algebraMap Ω⟮z⟯ F)) (supValuation3 v) (⊤ : Submodule Ω⟮z⟯ F)

def GaussFamilyOrthonormalStep : Prop := GaussPointRestriction → FiniteOrthonormalBasis → GaussFamilyOrthonormalBasis

def FiniteSubspaceOrthonormal : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → EnumeratesGaussValuations b v z → ∀ W : Submodule Ω F, Module.Finite Ω W → HasOrthogonalBasis b (supValuation3 v) W

def FiniteSubspaceOrthonormalStep : Prop := NormMeanDegreeAxioms → GaussNormProperties2 → GaussPointPolynomialNorm → GaussFamilyOrthonormalBasis → FiniteSubspaceOrthonormal

def TraceCharpolyIntegral : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) [FiniteDimensional Ω⟮z⟯ F] (ι : Type) [Fintype ι]
  (v : ι → Valuation F ℝ≥0), EnumeratesGaussValuations b v z → ∀ a, (∀ i, v i a ≤ 1) → ∀ i, v i (Algebra.trace Ω⟮z⟯ F a) ≤ 1 ∧
    ∀ k, v i ((LinearMap.mulLeft Ω⟮z⟯ a).charpoly.coeff k) ≤ 1

def TraceCharpolyIntegralStep : Prop := GaussPointPolynomialNorm → GaussFamilyOrthonormalBasis → GaussPointRestriction → TraceCharpolyIntegral

def SimpleRootPolynomialExists : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → EnumeratesGaussValuations b v z → ∀ a, (∀ i, v i a ≤ 1) → ∃ q : Polynomial Ω⟮z⟯,
    ∀ i, (∀ k, v i (q.coeff k) ≤ 1) ∧ v i (aeval a q) < 1 ∧ v i (aeval a (derivative q)) = 1

def SimpleRootPolynomialStep : Prop := GaussPointPolynomialNorm → TraceCharpolyIntegral → GaussPointRestriction → SimpleRootPolynomialExists

def DerivationBoundRational : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), IsGaussValuation2 b w z →
  (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ r : Ω⟮z⟯, w (a r) ≤ w r

def DerivationBoundRationalStep : Prop := GaussNormProperties2 → GaussPointPolynomialNorm → DerivationBoundRational

def LocalDerivationBound : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), IsGaussValuation2 b w z →
  FiniteDimensional Ω⟮z⟯ F → (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f

def DerivativeIdealStep : Prop := GaussPointPolynomialNorm → GaussPointRestriction → SimultaneousValuationApproximation → GaussPointsFinite → GaussFamilyOrthonormalBasis → SimpleRootPolynomialExists → DerivationBoundRational → LocalDerivationBound

def Bounded2 : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (w : Valuation F ℝ≥0) (z : F), IsGaussValuation2 b w z →
  ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → ∃ C : ℝ≥0, ∀ (a : Fin r → Ω) j, b (a j) ≤ C * w (∑ k, a k • e k)

def BoundednessReduction : Prop := FunctionFieldInputs → GaussPointCriterion → LocalDerivationBound → Bounded2

def SingleGaussOrthonormal : Prop := holdsForResidueSettings fun L Ω F _ _ _ _ _ b =>
  ∀ [IsCurveFunctionField Ω F] (w : Valuation F ℝ≥0) (z : F), IsGaussValuation2 b w z →
  ∀ W : Submodule Ω F, Module.Finite Ω W → HasOrthogonalBasis b w W

def SingleGaussOrthonormalStep : Prop := FunctionFieldInputs → GaussPointCriterion → GaussPointPolynomialNorm → GaussPointRestriction → SimultaneousValuationApproximation → GaussPointsFinite → FiniteSubspaceOrthonormal → Bounded2 →
  SingleGaussOrthonormal

def ScaledPointsAreResidueSettings : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t → ∀ b : NormalizedPlace L t, IsResidueSetting L b.1

def ScaledPointsResidueStep : Prop := NormMeanDegreeAxioms → ScaledPointsAreResidueSettings

def ClosureToolkitHolds : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  V.GaloisBasis b

def ClosureToolkitStep : Prop := FunctionFieldInputs → GaussNormProperties2 → GaussPointCriterion → GaussPointRestriction → ClosureToolkitHolds

def TwistedSupOrthonormal : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
  HasOrthogonalBasis b (fun q => Finset.univ.sup fun i => V.v i (q * s i)) W

def TwistedSupOrthonormalStep : Prop := NormMeanDegreeAxioms → SingleGaussOrthonormal → ClosureToolkitHolds → TwistedSupOrthonormal

def IntegralOverGaussPolynomials : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, EnumeratesGaussValuations b V.v f → ∀ a ∈ V.A Ω f,
  ∃ (n : ℕ) (p : Fin n → Polynomial Ω), (∀ j, gaussNorm2 b (p j) ≤ 1) ∧ a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0

def IntegralOverGaussStep : Prop := FunctionFieldInputs → GaussNormProperties2 → GaussPointCriterion → GaussPointPolynomialNorm → TraceCharpolyIntegral → IntegralOverGaussPolynomials

def CoordinateRingIntegrality : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, EnumeratesGaussValuations b V.v f → ∀ a ∈ V.A Ω f,
  (∀ β, V.IsRegular3 f β → V.IsRegular3 a β) ∧ (∀ x : Place5 Ω F, x.OrderAtLeast3 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - mapConstant Ω l) < 1 → ∃ l' : L, w (a - mapConstant Ω l') < 1

def CoordinateRingIntegralityStep : Prop := FunctionFieldInputs → GaussNormProperties2 → ClosureToolkitHolds → IntegralOverGaussPolynomials → CoordinateRingIntegrality

def RegularityOfEnumeration : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, EnumeratesGaussValuations b V.v f → V.IsGoodCoordinate b f

def EnumerationRegularityReduction : Prop := FunctionFieldInputs → GaussNormProperties2 → GaussPointCriterion → ClosureToolkitHolds → CoordinateRingIntegrality → RegularityOfEnumeration

def NormOfProductAlgebra : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  [∀ i, FiniteDimensional k (K i)] (α : ∀ i, K i), Algebra.norm k α = ∏ i, Algebra.norm k (α i)

def NormOfProductStep : Prop := NormOfProductAlgebra

def NormDeterminantFormula : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  (y α : ∀ i, K i) (d : ℕ) (ε : Fin d → ∀ i, K i) (m : Matrix (Fin d) (Fin d) (Polynomial k)) (q : Polynomial k),
  (∀ i, Transcendental k (y i)) →
  (∀ p : Fin d → Polynomial k, (∀ i, ∑ j, aeval (y i) (p j) * ε j i = 0) → p = 0) →
  (∀ u : ∀ i, K i, ∃ (p : Fin d → Polynomial k) (s : Polynomial k), s ≠ 0 ∧
    ∀ i, aeval (y i) s * u i = ∑ j, aeval (y i) (p j) * ε j i) →
  q ≠ 0 → (∀ j i, aeval (y i) q * α i * ε j i = ∑ l, aeval (y i) (m l j) * ε l i) →
    ∃ P Q : ι → Polynomial k, m.det * ∏ i, Q i = q ^ d * ∏ i, P i ∧
      ∀ i, Q i ≠ 0 ∧ (Algebra.norm k⟮y i⟯ (α i) : K i) * aeval (y i) (Q i) = aeval (y i) (P i)

def NormDeterminantStep : Prop := NormOfProductAlgebra → NormDeterminantFormula

def OrthonormalBasisReduces : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, EnumeratesGaussValuations b V.v f → ∃ (d : ℕ) (e : Fin d → F), (∀ i j, V.v i (e j) ≤ 1) ∧
  (∀ p : Fin d → Polynomial Ω, ∑ j, aeval f (p j) * e j = 0 → p = 0) ∧
  (∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), gaussNorm2 b q = 1 ∧
    ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, gaussNorm2 b (p k j) ≤ supValuation3 V.v (a k)) ∧
  (∀ p : Fin d → Polynomial L, (∀ i, ∑ j, aeval (V.red i f) (p j) * V.red i (e j) = 0) → p = 0) ∧
  ∀ u : ∀ i, S.K i, ∃ (p : Fin d → Polynomial L) (s : Polynomial L), s ≠ 0 ∧
    ∀ i, aeval (V.red i f) s * u i = ∑ j, aeval (V.red i f) (p j) * V.red i (e j)

def ValuationApproximationReduction : Prop := FunctionFieldInputs → GaussNormProperties2 → GaussPointCriterion → GaussPointPolynomialNorm → SimultaneousValuationApproximation → GaussFamilyOrthonormalBasis → ClosureToolkitHolds → OrthonormalBasisReduces

def NormReductionCompatible : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a, EnumeratesGaussValuations b V.v f → (∀ i, V.v i a ≤ 1) →
  ∃ (p q : Polynomial Ω) (p' q' : Polynomial L) (P Q : S.ι → Polynomial L), IsCoefficientwiseReduction b p p' ∧ IsCoefficientwiseReduction b q q' ∧ q' ≠ 0 ∧
    (Algebra.norm Ω⟮f⟯ a : F) * aeval f q = aeval f p ∧ p' * ∏ i, Q i = q' * ∏ i, P i ∧ ∀ i, Q i ≠ 0 ∧
      (Algebra.norm L⟮V.red i f⟯ (V.red i a) : S.K i) * aeval (V.red i f) (Q i) = aeval (V.red i f) (P i)

def NormReductionStep : Prop := GaussNormProperties2 → GaussPointPolynomialNorm → ClosureToolkitHolds → NormDeterminantFormula → OrthonormalBasisReduces → NormReductionCompatible

def NormDivisorMultiplicity : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (f a : F) (p q : Polynomial k),
  (∀ c : k, f ≠ algebraMap k F c) → a ≠ 0 → q ≠ 0 → (Algebra.norm k⟮f⟯ a : F) * aeval f q = aeval f p → p ≠ 0 ∧
    ∀ c : k, ∑ᶠ (x : Place5 k F) (_ : x.OrderAtLeast3 0 f ∧ x.val f = c), x.order3 a = p.rootMultiplicity c - q.rootMultiplicity c

def NormDivisorStep : Prop := FunctionFieldInputs → NormDivisorMultiplicity

def ResidueDiskRootCount : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), IsResidueSetting L b →
  ∀ (p : Polynomial Ω) (p' : Polynomial L) (l : L), IsCoefficientwiseReduction b p p' → p' ≠ 0 →
    ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ) = p'.rootMultiplicity l

def ResidueDiskRootStep : Prop := GaussNormProperties2 → ResidueDiskRootCount

def ResidueDiskOrderSum : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a (l : L), EnumeratesGaussValuations b V.v f → (∀ i, V.v i a = 1) →
  ∑ᶠ (x : Place5 Ω F) (_ : x.OrderAtLeast3 0 f ∧ b (x.val f - algebraMap L Ω l) < 1), x.order3 a =
    ∑ᶠ (β : S.ComponentPlace) (_ : V.IsRegular3 f β ∧ V.ev β f = l), β.2.order3 (V.red β.1 a)

def ModelPointsStatement : Prop := FunctionFieldInputs → GaussNormProperties2 → GaussPointCriterion → ClosureToolkitHolds → NormReductionCompatible → NormDivisorMultiplicity → ResidueDiskRootCount → ResidueDiskOrderSum

def PoleDegreeAdditive : Prop := holdsForValuedModels fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, EnumeratesGaussValuations b V.v f →
  (principalDivisor Ω f).poleDegree = ∑ i, (principalDivisor L (V.red i f)).poleDegree

def PoleDegreeAdditiveStep : Prop := FunctionFieldInputs → GaussPointCriterion → ClosureToolkitHolds → ResidueDiskOrderSum → PoleDegreeAdditive

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
