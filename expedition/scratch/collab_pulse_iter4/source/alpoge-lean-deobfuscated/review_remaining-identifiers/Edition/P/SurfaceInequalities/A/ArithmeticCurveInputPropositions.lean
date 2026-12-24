/- Reading edition
Defines the input bundle for arithmetic curves, embedding-integral norms on ℂⁿ, their
unimodular minima and gauge axioms, together with the propositions on nodes, indices,
finite places and model charts that later files assemble.
-/

import P.SurfaceInequalities.P.PluricanonicalModelsAndNodes
import P.Curves.N.NodalFamiliesAndRelativeHeightBounds

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurveData
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure CurveFoundationInputs : Prop where
  curveFieldComparison : CurveFunctionFieldComparison
  centre : SmoothCurveData.orthogonalCore
  sections : SmoothCurveData.RegularFunctionsAndAffineCenters
  baseData13 : CurveValuationProperties
  basicInput : CurveMassEqEmbeddingMass
  step9 : MassChangeOfParameter
  powers : PluriformBasis
  local_parameter_exists : LocalPluriformParameterExistence
  separable2 : SeparatingDifferentialBasis
  standard : IntegralClosureChartProperties
  span_mem : DedekindOverringProperties
  familyData : FunctionFieldBaseChangeProperties
  rank : WeightedCopyFamily.IndependentDerivationsAtDualisingZero
  cramer : WeightedCopyFamily.BoundedLinearSystemSolution
  jacobianGen : WeightedCopyFamily.JacobianIdealSelfGenerated
  slot_optional_label_card_le : FieldProperties
  mainInputs_holds : MainInputs
  branch : SmoothCurveData.GoodReductionData
  exists_local_sheets_of_covering : ComplexParametrization
  slopeInput : IntegralClosureBaseChange
  measureBound : WeightedCopyFamily.EmbeddingFiberIntegralBound
  embed : WeightedCopyFamily.TranscendentalEmbeddingExtension
  tangent3 : WeightedCopyFamily.SmoothLocusOfJacobianDerivation
  nodeInput : JacobianDerivationExistenceAndSpan
  local_sections : WeightedCopyFamily.LocalRingProperties
  place_residue : WeightedCopyFamily.PointEvaluationProperties
  section_space : WeightedCopyFamily.SectionEvaluationProperties
  restrict : WeightedCopyFamily.RestrictionProperty
  structure_laws : WeightedCopyFamily.CurvePointEvaluationProperties
  affine_dedekind : WeightedCopyFamily.AffineRegularFunctionsDedekind

section
variable {E K : Type} [Field E] [Field K] [Algebra E K]

def embeddingNormIntegral (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → K) (t : K) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : embeddingsOver K σ // χ.1 t = T}, ‖∑ j, c j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ)

variable [NumberField E]

def placeValuationSubring (v : FinitePlace E) : ValuationSubring E := (v.maximalIdeal.valuation E).valuationSubring

end

def unimodularMinimum (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, N (γ k) ^ (m / 2 : ℝ)

def index {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (M : Submodule R V) {n : ℕ} (s : Fin n → V) : ℕ :=
  (Submodule.span R (.range s)).toAddSubgroup.relIndex M.toAddSubgroup

structure IsHomogeneousGauge (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : Prop where
  finite : ∀ c, N c < ⊤
  continuous : Continuous N
  pos : ∀ c ≠ 0, 0 < N c
  smul : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c

def ForCanonicalDerivations (P : ∀ {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K], Derivation E K K → K → ℕ → Prop) :
    Prop := ForAllNumberFieldFunctionFields fun E K _ _ _ _ => ∀ (d : Derivation E K K) (t : K) (m : ℕ), Transcendental E t → d t = 1 →
  (∀ u, D E K u = d u • D E K t) → 0 < m → P d t m

def ForDerivationBaseChanges (P : ∀ {E K L K' : Type} [Field E] [NumberField E] [Field K] [Field L] [NumberField L] [Field K']
    [Algebra E K] [Algebra E L] [Algebra K K'] [Algebra L K'], Derivation E K K → Derivation L K' K' → K → ℕ → Prop) :
    Prop := ForCanonicalDerivations fun {E K} _ _ _ _ d t m => ∀ (L K' : Type) [Field L] [NumberField L] [Field K'] [Algebra E L]
  [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K'] (d' : Derivation L K' K'),
  IntermediateField.adjoin L (Set.range (algebraMap K K')) = ⊤ → (∀ a, d' (algebraMap K K' a) = algebraMap K K' (d a)) →
  (∀ u, D L K' u = d' u • D L K' (algebraMap K K' t)) → P d d' t m

def ForIntegralModels (P : ∀ {E A : Type} [Field E] [NumberField E] [CommRing A] [Algebra A E] (C : SmoothCurveData E)
    [Algebra A C.field] {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of A)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (E A : Type) [Field E]
  [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : SmoothCurveData E)
  [Algebra A C.field] [IsScalarTower A E C.field] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳),
    IsAdaptedModel C f i → P C f i

def Integral : Prop := ForIntegralModels fun {E A} _ _ _ _ C _ {𝒳} f i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  i (genericPoint C.X) = genericPoint 𝒳 ∧ (∀ a, e (constants2 f a) = algebraMap A C.field a) ∧
    (∀ U g h a, e (𝒳.presheaf.germ U _ g a) = genericPointMap2 C i U h a) ∧ (∀ x φ, e φ ∈ localRing2 x ↔ φ ∈ localRing2 (i x)) ∧
      ∀ y, y ∈ Set.range i ↔ (f y).asIdeal = ⊥

def ExistenceOfCompatibleCover : Prop := ForIntegralModels fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U : 𝒳 → 𝒳.Opens, (∀ y, y ∈ U y) → ∃ (n : ℕ)
  (y : Fin n → 𝒳), ∀ W : ValuationSubring C.field, SmoothCurveData.Over A W → ∃ j, ∀ h a, genericPointMap2 C i (U (y j)) h a ∈ W

def EmbeddingMassScaling : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurveData E) (a : ℝ≥0) (σ : E →+* ℂ) (m n : ℕ)
  (s : Fin n → C.field) t c, Transcendental E t → curve_coordinates_integral_over_x C a σ m s t c = a * embeddingNormIntegral σ m s t c

def FinitePlaceValuationRings : Prop := ∀ (E : Type) [Field E] [NumberField E], (∀ (v : FinitePlace E) a, a ∈ placeValuationSubring v ↔ v a ≤ 1) ∧
  ∀ O : ValuationSubring E, O ≠ ⊤ ↔ ∃ v, placeValuationSubring v = O

def Assembly : Prop := ForDerivationBaseChanges fun {E K L K'} _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (N : Fin n → Submodule (𝓞 E) K)
  (O : ValuationSubring L) (φ : K'), (∀ i, φ ∈ Submodule.span O (algebraMap K K' '' N i)) →
    φ ∈ Submodule.span O (algebraMap K K' '' (⨅ i, N i : Submodule (𝓞 E) K))

def LatticeIndexDeterminantFormula : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (n : ℕ)
  (s : Fin n → K), M.FG → LinearIndependent E s → (∀ j, s j ∈ M) → (M : Set K) ⊆ Submodule.span E (.range s) →
    index M s ≠ 0 ∧ ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, (β v).det ≠ 0 ∧
      Submodule.span (placeValuationSubring v) (.range fun i => ∑ j, β v i j • s j) = Submodule.span (placeValuationSubring v) (M : Set K)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧ ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) = Real.log (index M s)

def WedgeIndexEqQuotientCard : Prop := ∀ (E M : Type) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  [IsTorsionFree (𝓞 E) M] (n : ℕ) (ξ : Fin n → M), finrank (𝓞 E) M = n → LinearIndependent (𝓞 E) ξ →
    wedgeIndex2 (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (.range ξ))

def FiniteMassOfIntegralForms : Prop := ForCanonicalDerivations fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) φ, (∀ W : ValuationSubring K,
  SmoothCurveData.Over E W → φ • power2 E m (D E K t) ∈ pluriformsOn2 E m (W : Set K)) → embeddingMass σ m φ t < ⊤

def EmbeddingCombinationMassProperties : Prop := ForCanonicalDerivations fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, embeddingNormIntegral σ m s t (fun j => σ (c j)) = embeddingMass σ m (∑ j, c j • s j) t) ∧
  (∀ c, embeddingNormIntegral (ComplexEmbedding.conjugate σ) m s t (star c) = embeddingNormIntegral σ m s t c) ∧
    (LinearIndependent E s → (∀ j, embeddingMass σ m (s j) t < ⊤) → IsHomogeneousGauge m (embeddingNormIntegral σ m s t))

def UnimodularMinimumProperties : Prop := ∀ (m n : ℕ) (N : (Fin n → ℂ) → ℝ≥0∞), 0 < m → IsHomogeneousGauge m N → 0 < unimodularMinimum m N ∧ unimodularMinimum m N < ⊤ ∧
  (∀ a : ℝ≥0, 0 < a → unimodularMinimum m (fun c => a * N c) = a ^ (n * m / 2 : ℝ) * unimodularMinimum m N) ∧
  unimodularMinimum m (fun c => N (star c)) = unimodularMinimum m N ∧
  (∀ γ : Matrix (Fin n) (Fin n) ℂ, γ.det ≠ 0 → (∀ k, N (γ k) ≤ 1) → Real.log ‖γ.det‖ ≤ -Real.log (unimodularMinimum m N).toReal) ∧
  ∀ (L : Type) [Field L] (τ : L →+* ℂ), (∃ i : L, i ^ 2 = -1) → ∀ ε > (0 : ℝ), ∃ γ : Matrix (Fin n) (Fin n) L,
    γ.det ≠ 0 ∧ (∀ k, N (fun j => τ (γ k j)) ≤ 1) ∧ -Real.log (unimodularMinimum m N).toReal ≤ Real.log ‖τ γ.det‖ + ε

def Bounded2 : Prop := ForAllNumberFieldFunctionFields fun E K _ _ _ _ => ∀ (M : Submodule (𝓞 E) K) (S T : Finset K),
  (M : Set K) ⊆ Submodule.span E (S : Set K) →
  (∀ φ ∈ M, ∀ W : ValuationSubring K, SmoothCurveData.Over (𝓞 E) W → ∃ e ∈ T, ∃ c ∈ W, φ = c * e) → M.FG

def IsEtaleLocalNode {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (q : Ideal B) (b : A) : Prop := ∃ (B' : Type)
  (_ : CommRing B') (u : B →+* B') (v : nodeRing b →+* B') (q' : Ideal B'), u.Etale ∧ v.Etale ∧
    u.comp (algebraMap A B) = v.comp (algebraMap A _) ∧ q'.IsPrime ∧ q'.comap u = q ∧
      ∀ j, v (Ideal.Quotient.mk _ (MvPolynomial.X j)) ∈ q'

def ForFinitePlaceExpansions (P : ∀ (A : Type) {A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A B] [Algebra A' B],
    Derivation A' B B → Ideal B → Prop) : Prop := ∀ (A A' B : Type) [CommRing A] [IsDedekindDomain A] [CommRing A']
  [CommRing B] [Algebra A A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B] [Algebra.Etale A A']
  (δ : Derivation A' B B) (q : Ideal B), q.IsPrime → IsNodal2 δ → P A δ q

def NodeIdealCharacterization : Prop := ForFinitePlaceExpansions fun A {_ B} _ _ _ _ _ δ q => ∀ b : A, b ≠ 0 → IsEtaleLocalNode q b → (∀ x, δ x ∈ q) ∧
  ∀ a : A, (∃ s ∉ q, s * algebraMap A B a ∈ Ideal.span (.range δ)) ↔ ∃ c, algebraMap A B c ∉ q ∧ b ∣ c * a

def LocalDifferentialGeneration : Prop := ForFinitePlaceExpansions fun A {_ B} _ _ _ _ _ δ q => IsDualising2 δ → (∀ x, δ x ∈ q) →
  (∃ c : A, c ≠ 0 ∧ algebraMap A B c ∈ Ideal.span (.range δ)) → ∀ π ∈ q.comap (algebraMap A B),
    π ∉ q.comap (algebraMap A B) ^ 2 → ∃ m, IsEtaleLocalNode q (π ^ m)

def SchemeNodeMatchesAlgebraic : Prop := ∀ (A : Type) [CommRing A] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (U : 𝒳.Opens)
  (hU : IsAffineOpen U) [Algebra A Γ(𝒳, U)] (y : U) (b : A), hU.fromSpec ≫ f = spec (algebraMap A Γ(𝒳, U)) →
    (IsNode2 f y b ↔ IsEtaleLocalNode (hU.primeIdealOf y).asIdeal b)

def ChartFormsDifferByUnit : Prop := ∀ (T 𝒳 : Scheme.{0}) [IsIntegral 𝒳] (f : 𝒳 ⟶ T) U U' θ θ' (y : 𝒳), IsNodalChart2 f U θ →
  IsNodalChart2 f U' θ' → y ∈ U → y ∈ U' → (∃ a, D (Base f) 𝒳.functionField a ≠ 0) → ∃ c, IsUnitAt2 y c ∧ θ = c • θ'

def SmoothLocusOfCharts : Prop := ForIntegralModels fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U δ, IsAffineChart f U δ → ∀ y ∈ U,
  ((f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a)) ∧ ((f y).asIdeal = ⊥ → ∃ a, y ∈ 𝒳.basicOpen (δ a))

def PointBounds2 : Prop := ForIntegralModels fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of A))
  (P : PrimeSpectrum A), WeightedCopyFamily.pointImage o = P → ∃ e : {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (WeightedCopyFamily.pointImage p)).hom.FormallySmooth} ↪
    Node2 f P.asIdeal, ∀ p, WeightedCopyFamily.pointImage (e p).1.1 = WeightedCopyFamily.pointImage p.1

def LocalModelAtPrime : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurveData E) (𝒳 : Scheme.{0})
  (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), IsStable2 C f i →
    ∃ (𝒴 : Scheme.{0}) (g : 𝒴 ⟶ Spec (.of (LocalData l))) (j : C.X ⟶ 𝒴)
      (e : Node2 f l.asIdeal ↪ Node2 g (IsLocalRing.maximalIdeal _)), IsStable2 C g j ∧ ∀ q, (e q).1.2 = q.1.2

def FinitePlaceValuationsInput : Prop := FinitePlaceValuationRings
def AssemblyOfLocalPoleApproximation : Prop := CurveFoundationInputs → FinitePlaceValuationRings → Assembly
def IndexFromValuations : Prop := FinitePlaceValuationRings → LatticeIndexDeterminantFormula
def WedgeIndexFromIndex : Prop := FinitePlaceValuationRings → LatticeIndexDeterminantFormula → WedgeIndexEqQuotientCard
def BoundedOfPrerequisites : Prop := CurveFoundationInputs → Bounded2
def UnimodularMinimumInput : Prop := UnimodularMinimumProperties
def FiniteMassFromInputs : Prop := CurveFoundationInputs → FiniteMassOfIntegralForms
def EstimatesOfSchemeInputs : Prop := CurveFoundationInputs → EmbeddingCombinationMassProperties
def PointMassFromInputs : Prop := CurveFoundationInputs → EmbeddingMassScaling
def SchemeNodeInput : Prop := SchemeNodeMatchesAlgebraic
def SmoothLocusFromIntegral : Prop := CurveFoundationInputs → Integral → SmoothLocusOfCharts
def NodeIdentitiesOfReduction : Prop := CurveFoundationInputs → Integral → SmoothLocusOfCharts → NodeIdealCharacterization → LocalDifferentialGeneration → SchemeNodeMatchesAlgebraic → NodeIdentities2
def NodePointsFromIdentities : Prop := CurveFoundationInputs → Integral → NodeIdentities2 → PointBounds2
def LocalModelFromCharts : Prop := CurveFoundationInputs → Integral → SmoothLocusOfCharts → ChartFormsDifferByUnit → LocalModelAtPrime

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
