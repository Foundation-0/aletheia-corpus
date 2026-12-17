/- Reading edition
States the analytic and combinatorial estimates on weighted copy families of high-genus
curves, culminating in a core bound showing genus ≤ 10³⁰ times the degree of the field of
moduli over L(t).
-/

import P.Arithmetic.N.NodalConfigurationsAndReductionModels
import P.Arithmetic.N.NormMeanAndDegreeAxiomBundles
import P.Arithmetic.F.FieldOfModuliDefinitions

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open Module IntermediateField
open scoped NNReal Classical

def forAllCopyFamilies (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
    WeightedCopyFamily L F t → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
    FunctionFieldBase L t → 2 ≤ genus2 Ω F → ∀ C : WeightedCopyFamily L F t, p L Ω F t C

def forAllImportedModels (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
    (_ : Frame Ω F) (_ : Valuation Ω ℝ≥0) (S : NodalConfiguration L), GaussianRayAgreement Ω F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
    FunctionFieldBase L t → 2 ≤ genus2 Ω F → ∀ (X : Frame Ω F) (b : NormalizedPlace L t) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S),
      IsAdaptedModel X b.1 M → p L Ω F X b.1 S M

def ImportedModelsCofinite : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C =>
  (∀ b, ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel C.X b.1 M ∧ C.HasInvariantValuations b M) ∧ AlmostEverywhereOnPlaces C.Good ∧
  AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel C.X b.1 M ∧ ∀ i, IsGaussValuation2 b.1 (M.v i) C.X.x

def TransitivityStatement : Prop := forAllImportedModels fun _ _ _ _ _ _ _ _ _ _ _ S _ => S.IsConnected2

def GaussPointProperties : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
  FunctionFieldBase L t → ∀ (b : NormalizedPlace L t) (w : Valuation F ℝ≥0) (z : F), IsGaussValuation2 b.1 w z → (∀ f, ∃ c, w f = b.1 c) ∧
    (∀ a : Derivation ℤ F F, (∀ c, w (a (algebraMap Ω F c)) ≤ b.1 c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f) ∧
    (∀ W : Submodule Ω F, Module.Finite Ω W → HasOrthogonalBasis b.1 w W) ∧
    ∃ (S : NodalConfiguration L) (V : ReductionData5 F S), IsReductionModel b.1 V ∧ ∀ i, V.v i = w ∧ V.z i = z

def SplitModelsExist : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ _ C =>
  ∀ b, ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel C.X b.1 M ∧ S.IsStableDegreeData ∧ C.HasInvariantValuations b M

def BooleanVertexApprox : Prop := forAllImportedModels fun _ _ _ _ _ _ _ _ _ X b S M => S.IsStableDegreeData → ∀ β ∈ S.positiveDegreeBranches, ∀ η > 0,
  ∃ m x y c A, NodeAnnulusData X b M β η m x y c A

def Approximation3 : Prop := forAllImportedModels fun L Ω _ _ _ _ _ _ _ X b S M =>
  (∀ i f, M.v i f ≤ 1 → M.reduceQuotientByDerivPow X 1 (X.D f) i = (S.X i).D (M.red i f)) ∧
  (∀ β x, M.Over x β → x.order3 (M.gen X β) = X.K x) ∧
  (∀ β, M.differentialNorm X (-1) β.1 (M.gen X β) = 1 ∧ M.differentialNorm X (-1) (S.other4 β).1 (M.gen X β) = 1 ∧
    β.2.order3 (M.reduceQuotientByDerivPow X (-1) (M.gen X β) β.1 / S.gen β) = 0) ∧
  (∀ n ≥ (1 : ℤ), ∀ q ∈ X.R n 0, gaussSupNorm X n b q = Finset.univ.sup fun i => M.differentialNorm X n i q) ∧
  (∀ (n : ℤ) (E : Divisor2 Ω _), (∀ x, E x ≠ 0 → M.sp x ∉ S.nodeSupport2) →
    (∀ q ∈ X.R n E, (∀ i, M.differentialNorm X n i q ≤ 1) → M.reduceQuotientByDerivPow X n q ∈ S.gluedDifferentials n (M.push E)) ∧
    (finrank L (S.gluedDifferentials n (M.push E)) ≤ finrank Ω (X.R n E) →
      ∀ y ∈ S.gluedDifferentials n (M.push E), ∃ q ∈ X.R n E, (∀ i, M.differentialNorm X n i q ≤ 1) ∧ M.reduceQuotientByDerivPow X n q = y))

def SplitSectionDimension : Prop := ∀ (L : Type) [Field L] (S : NodalConfiguration L) (n : ℤ) (E : ∀ i, Divisor2 L (S.K i)) (T : Set S.ι),
  (∀ β ∈ S.nodeSupport2, E β.1 β.2 = 0) → (∀ i ∈ T, S.d i = 0 ∧ genus2 L (S.K i) = 0 ∧ 0 ≤ (E i).indexWeight) →
  (∀ β ∈ S.nodeSupport2, β.1 ∈ T → (S.other4 β).1 ∉ T) → (∀ i ∉ T, 0 < (n - 1) * S.d i + (E i).indexWeight) →
    Module.Finite L (S.gluedDifferentials n E) ∧ 2 * (finrank L (S.gluedDifferentials n E) : ℤ) = ∑ i, ((2 * n - 1) * S.d i + 2 * (E i).indexWeight)

def MainResults : Prop := forAllCopyFamilies fun _ Ω F _ _ _ _ _ _ _ C => ∀ n ≥ (2 : ℤ),
  HasGaloisOrthonormalBasis (C.ν n) (C.X.R n 0) ∧ HasGaloisOrthonormalBasis (C.hat n) (C.X.R n 0) ∧
  (∃ (r : ℕ) (e : Fin r → F), Submodule.span Ω (Set.range e) = C.X.R n 0 ∧ LinearIndependent Ω e ∧
    (∀ γ i, C.ρ γ (e i) = e i) ∧ IsGaloisEquivariantNormFamily C.N (C.ν n) e ∧ IsGaloisEquivariantNormFamily C.N (C.hat n) e) ∧
  (∀ b, ∀ q ∈ C.X.R n 0, C.ν n b q ≤ C.hat n b q ∧
    ((∀ γ, C.ρ γ q = q) → ∃ c ∈ C.N.1, C.hat n b q = b.1 c)) ∧
  ∀ n' ≥ (2 : ℤ), ∀ b, ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R n' 0,
    C.ν (n + n') b (q * q') ≤ C.ν n b q * C.ν n' b q' ∧ C.hat (n + n') b (q * q') ≤ C.hat n b q * C.hat n' b q'

def DerivationLiftProperty : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (X : Frame Ω F),
  (∀ (d : Derivation ℤ Ω Ω) (f : F), ∃! a : Derivation ℤ F F, ExtendsDerivation d a ∧ a X.x = f) ∧
  ∃ θ : Derivation ℤ Ω Ω →ₗ[Ω] X.R 2 0 →ₗ[Ω] Ω, (∀ d a, ExtendsDerivation d a → ∀ q : X.R 2 0, derivationResidueSum X a q = θ d q) ∧
    (∀ d, θ d = 0 ↔ ∃ a, ExtendsDerivation d a ∧ ∀ P : Place5 Ω F, P.OrderAtLeast3 0 (a P.uniformizer5)) ∧
    (IsPairingNondegenerate X → ∀ y : Place5 Ω F, ∃ (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F), ExtendsDerivation d a ∧ y.order3 (a y.uniformizer5) = -1 ∧
      ∀ P : Place5 Ω F, P ≠ y → P.OrderAtLeast3 0 (a P.uniformizer5)) ∧
    ∀ (j : F ≃+* F) (σ : Ω ≃+* Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ d d' : Derivation ℤ Ω Ω,
      (∀ c, d' (σ c) = σ (d c)) → ∀ q q' : X.R 2 0, q'.1 = j q.1 * X.D (j X.x) ^ 2 → θ d' q' = σ (θ d q)

def DerivationNormBound : Prop := forAllCopyFamilies fun L Ω _ _ _ _ _ _ _ _ C => ∀ b (d : Derivation ℤ Ω Ω) a, ExtendsDerivation d a →
  ((∀ c, b.1 (d c) ≤ b.1 c) ∨
    (C.Good b ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (d c) ≤ 1)) →
    ∀ q ∈ C.X.R 2 0, b.1 (derivationResidueSum C.X a q) ≤ C.ν 2 b q

def DerivationValuationProperty : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (b : NormalizedPlace L t) (d : Derivation ℤ Ω Ω) (u : Ω), (∀ c, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') →
    u ≠ 0 → b.1 u < 1 → b.1 (d u) ≤ b.1 u → (∀ c, b.1 (d c) ≤ b.1 c) ∧
      ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → ∀ c, c ≠ 0 →
        ∃ ρ : ℚ, size2 (b.1 c) = ρ * size2 (b.1 u) ∧ b.1 (d c / c - ρ) < 1)

def DeltaQuadraticGrowth : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C =>
  IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => delta L C.X b.1) ∧
  (∀ (b : NormalizedPlace L t) (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel C.X b.1 M → S.IsStableDegreeData → delta L C.X b.1 = M.total_layout_size_le) ∧
  ∀ n ≥ (2 : ℤ), avgLogCovolume (C.ν n) (C.X.R n 0) = C.la + n * (n - 1) / 2 * C.twelveLambdaSubMeanDelta

def HeightGrowthBounds : Prop := forAllCopyFamilies fun _ Ω F _ _ _ _ _ _ _ C => 0 ≤ C.twelveLambdaSubMeanDelta ∧ 0 ≤ C.meanDelta ∧
  (∀ ε > (0 : ℝ), ∃ c, ∀ n ≥ (2 : ℤ), IsSlopeBounded (C.ν n) (C.X.R n 0) (ε * n + c)) ∧
  ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, q ≠ 0 → (2 * genus2 Ω F - 2) * vectorDegree (C.ν n) q ≤ n * C.twelveLambdaSubMeanDelta

def admitsChainWeightBound (L : Type) {Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F)
    (b : Valuation Ω ℝ≥0) (p : ℝ) : Prop := ∃ (S : NodalConfiguration L) (M : GaussianRayAgreement Ω F S), IsAdaptedModel X b M ∧ S.IsStableDegreeData ∧
  ((∃ τ : S.ComponentPlace → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.positiveDegreeBranches with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.positiveDegreeBranches, (2 * τ β - τ β ^ 2) * M.branchLengthPairSum β / 2) ∨
  ∃ β ∈ S.positiveDegreeBranches, genus2 L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * M.branchLengthPairSum β)

def WittWeightAtLeast : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => 10 ^ 12 ≤ genus2 Ω F → IsPairingNondegenerate C.X →
  ∀ p : NormalizedPlace L t → ℝ, IsAdmissiblePlaceFunction p → (∀ b, admitsChainWeightBound L C.X b.1 (p b)) → mean2 p ≤ (1 + 1 / 1000) * C.twelveLambdaSubMeanDelta + C.meanDelta / 1000

structure SpanningDerivationFamily {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} (C : WeightedCopyFamily L F t)
    {r : ℕ} (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω) (a₀ : Derivation ℤ F F)
    (a : Fin r → Derivation ℤ F F) : Prop where
  card : r + 4 = 3 * genus2 Ω F
  scaledDerivation : d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0
  derivSpec : ∀ i, d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c'
  lift : ExtendsDerivation d₀ a₀ ∧ ∀ i, ExtendsDerivation (d i) (a i)
  inj : ∀ q ∈ C.X.R 2 0, derivationResidueSum C.X a₀ q = 0 → (∀ i, derivationResidueSum C.X (a i) q = 0) → q = 0

def FiniteIntermediateField.degreeDefect {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : FiniteIntermediateField L t) : ℝ :=
  mean2 (fun b : NormalizedPlace L t => 1 - b.positiveOrderInf N) - 2

def Count2 : Prop := forAllCopyFamilies fun _ Ω F _ _ _ _ _ _ _ C => 10 ^ 20 ≤ genus2 Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, SpanningDerivationFamily C d₀ d a₀ a → 0 ≤ C.N.degreeDefect ∧ C.twelveLambdaSubMeanDelta ≤ 20 * C.N.degreeDefect ∧
    -(10 ^ 18 * C.N.degreeDefect) ≤ avgLogCovolume (C.hat 2) (.span Ω {q | q ∈ C.X.R 2 0 ∧ derivationResidueSum C.X a₀ q = 0}) ∧
    ∀ b i, ∀ q ∈ C.X.R 2 0, derivationResidueSum C.X a₀ q = 0 → b.1 (derivationResidueSum C.X (a i) q) ≤ C.ν 2 b q

def Core : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => 10 ^ 20 ≤ genus2 Ω F →
  ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, SpanningDerivationFamily C d₀ d a₀ a →
  (∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (j : F ≃+* F), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) → ∀ c ∈ C.N.1, σ c = c) →
    genus2 Ω F ≤ 10 ^ 30 * finrank L⟮t⟯ C.N.1

def IntegralityCriterion : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], IsGenericCurve Ω F g →
  ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra ℂ L] [Algebra L Ω'] [Algebra ℂ Ω'] [IsScalarTower ℂ L Ω'] (t : Ω'),
    FunctionFieldBase L t → ∀ (N : FiniteIntermediateField L t) (φ : fieldOfModuli Ω F →ₐ[ℂ] Ω'), (∀ x, φ x ∈ N.1) → (∃ x, Transcendental L (φ x)) →
      g ≤ 10 ^ 30 * finrank L⟮t⟯ N.1

end ArithmeticCore.ValuedFunctionFields
