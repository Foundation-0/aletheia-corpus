/- Reading edition
Defines derivation charts, chart covers, lattice log volumes and the propositions on
sections, dimensions, height bounds and base change, together with implication statements
chaining these inputs toward node and degree results.
-/

import P.SurfaceInequalities.C.CurveHeightTheoryStatements
import P.SurfaceInequalities.A.ArithmeticCurveInputPropositions
import P.SurfaceInequalities.S.SchemeLogChartInputs
import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurveData
open Scheme (IsRegular3)
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure GaloisBasis : Prop extends Scheme.SchemeInputs where
  saturated_of_lift_base : ValuedFunctionFields.FunctionFieldInputs
  curve_base_change_properties : CurveBaseChangeProperties2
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

theorem GaloisBasis.toSchemeInputs2 (k : GaloisBasis) : CurveFoundationInputs := { k, k.toSchemeInputs with }

section
variable {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K)

structure IsDerivationChart {A : Type} [CommRing A] [Algebra A K] (B : Subalgebra A K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType A B
  is_fraction_ring_of_adjoin_eq_top2 : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra A k], _root_.IsReduced (k ⊗[A] B)
  stability_of_bounds : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, SmoothCurveData.Over E W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : A, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, SmoothCurveData.Over E W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W
  gen : ∀ W : ValuationSubring K, SmoothCurveData.Over E W → (B : Set K) ⊆ W → ∃ z ∈ B, d z ≠ 0 ∧ θ / d z ∈ W

def IsLocallyIntegralLogForm (O : ValuationSubring E) (m : ℕ) (φ : K) : Prop :=
  ∀ W, Scheme.IsCompatible6 O W → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def integralLogForms (m : ℕ) : Set K := {φ | IsRegular3 d m φ ∧ ∀ O ≠ ⊤, IsLocallyIntegralLogForm d O m φ}

def IsSectionBasis (m : ℕ) {n : ℕ} (s : Fin n → K) : Prop :=
  LinearIndependent E s ∧ ∀ φ, IsRegular3 d m φ ↔ φ ∈ Submodule.span E (.range s)

variable [NumberField E]

def IsEtaleAtlas {n : ℕ} (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K) : Prop := (∀ i, IsDerivationChart d (B i) (θ i)) ∧
  ∀ W : ValuationSubring K, SmoothCurveData.Over (𝓞 E) W → ∃ i, (B i : Set K) ⊆ W

def HasChartCover : Prop := ∃ (n : ℕ) (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K), IsEtaleAtlas d B θ

def HasAdelicDeterminantBound (t : K) (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (s : Fin n → K) (γ : InfinitePlace E → Matrix (Fin n) (Fin n) E)
  (γ' : FinitePlace E → Matrix (Fin n) (Fin n) E), IsSectionBasis d m s →
  (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → embeddingMass σ m (∑ j, γ v i j • s j) t ≤ 1) →
  (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, IsLocallyIntegralLogForm d (placeValuationSubring v) m (∑ j, γ' v i j • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤ h

end

def latticeLogVolume {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (m : ℕ) {n : ℕ}
    (s : Fin n → K) (t : K) : ℝ :=
  Real.log (index M s) - ∑ σ : E →+* ℂ, Real.log (unimodularMinimum m (embeddingNormIntegral σ m s t)).toReal

def AffineChartData : Prop := ForIntegralModels fun {E A} _ _ _ _ C _ _ f i => ∀ d : Derivation E C.field C.field, d ≠ 0 → ∀ U δ h,
  IsAffineChart f U δ → ∃ (B : Subalgebra A C.field) (θ : C.field), (B : Set C.field) = .range (genericPointMap2 C i U h) ∧
    IsDerivationChart d B θ ∧ ∀ a, d (genericPointMap2 C i U h a) = genericPointMap2 C i U h (δ a) * θ

def SectionsEqLattice : Prop := ForModels2 fun {E} _ _ C _ f i m => ∀ (d : Derivation E C.field C.field) t,
  Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) →
    HasChartCover d ∧ ∀ φ, φ • power2 E m (D E _ t) ∈ integralDifferentialLattice C f i m ↔ φ ∈ integralLogForms d m

def PluricanonicalDimension : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurveData E), 2 ≤ C.genus2 →
  finrank E (C.pluriforms2 ∅ 1) = C.genus2 ∧ ∀ m ≥ 2, finrank E (C.pluriforms2 ∅ m) = (2 * m - 1) * (C.genus2 - 1)

def HeightBoundIffMatrixBound : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : SmoothCurveData E) (d : Derivation E C.field C.field) t
  (m : ℕ) (h : ℝ), Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) → 0 < m → (DeterminantHeightBound C m h ↔ HasAdelicDeterminantBound d t m h)

def ChartIntegralityBaseChange : Prop := ForDerivationBaseChanges fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => ∀ (B : Subalgebra (𝓞 E) K) θ, IsDerivationChart d B θ →
  ∀ O : ValuationSubring L, O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' B),
    IsLocallyIntegralLogForm d' O m (φ * algebraMap K K' θ ^ m) → φ ∈ Submodule.span O (algebraMap K K' '' B)

def RegularFunctionsAndAffineCenters : Prop := ForCanonicalDerivations fun {E K} _ _ _ _ d _ m => ∀ φ,
  (∀ (n : ℕ) (B : Fin n → _) θ, IsEtaleAtlas d B θ → (∀ i, φ / θ i ^ m ∈ B i) → φ ∈ integralLogForms d m) ∧
    ∀ (B : Subalgebra (𝓞 E) K) θ, IsDerivationChart d B θ → φ ∈ integralLogForms d m → φ / θ ^ m ∈ B

def ExistsLatticeBasis : Prop := ForCanonicalDerivations fun {E K} _ _ _ _ d _ m => ∃ (n : ℕ) (s : Fin n → K), IsSectionBasis d m s

def SectionLatticeExistence : Prop := ForCanonicalDerivations fun {E K} _ _ _ _ d _ m => HasChartCover d → ∃ M : Submodule (𝓞 E) K,
  (M : Set K) = integralLogForms d m ∧ M.FG ∧ ∀ φ, IsRegular3 d m φ ↔ φ ∈ Submodule.span E (M : Set K)

def LatticeLocalSpanBaseChange : Prop := ForDerivationBaseChanges fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => HasChartCover d → ∀ O : ValuationSubring L,
  O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' integralLogForms d m),
    IsLocallyIntegralLogForm d' O m φ ↔ φ ∈ Submodule.span O (algebraMap K K' '' integralLogForms d m)

def CoefficientNormProperties : Prop := ForCanonicalDerivations fun {E K} _ _ _ _ d t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, embeddingNormIntegral σ m s t (fun j => σ (c j)) = embeddingMass σ m (∑ j, c j • s j) t) ∧
  (∀ c, embeddingNormIntegral (ComplexEmbedding.conjugate σ) m s t (star c) = embeddingNormIntegral σ m s t c) ∧
    (IsSectionBasis d m s → IsHomogeneousGauge m (embeddingNormIntegral σ m s t))

def SectionBaseChangeProperties : Prop := ForDerivationBaseChanges fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m =>
  (IsFunctionField2 L K' ∧ Transcendental L (algebraMap K K' t)) ∧
  (∀ (O : ValuationSubring L) φ, IsLocallyIntegralLogForm d (O.comap (algebraMap E L)) m φ → IsLocallyIntegralLogForm d' O m (algebraMap K K' φ)) ∧
    ∀ (n : ℕ) (s : Fin n → K), (IsSectionBasis d m s → IsSectionBasis d' m fun j => algebraMap K K' (s j)) ∧ ∀ τ : L →+* ℂ,
      embeddingNormIntegral τ m (fun j => algebraMap K K' (s j)) (algebraMap K K' t) = embeddingNormIntegral (τ.comp (algebraMap E L)) m s t

def MatrixBoundDescends : Prop := ForDerivationBaseChanges fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => ∀ h : ℝ,
  HasAdelicDeterminantBound d' (algebraMap K K' t) m (finrank E L * h) → HasAdelicDeterminantBound d t m h

def MatrixBoundAttained : Prop := ForDerivationBaseChanges fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => HasChartCover d → ∀ (M : Submodule (𝓞 E) K)
  (n : ℕ) (s : Fin n → K), (M : Set K) = integralLogForms d m → IsSectionBasis d m s → (∀ j, s j ∈ M) →
    HasAdelicDeterminantBound d' (algebraMap K K' t) m (finrank E L * latticeLogVolume M m s t) ∧
      ((∃ i : L, i ^ 2 = -1) → ∀ h, HasAdelicDeterminantBound d' (algebraMap K K' t) m h → finrank E L * latticeLogVolume M m s t ≤ h)

def IntegralOfSchemeInputs : Prop := GaloisBasis → Integral
def NodalChartsOfIntegral : Prop := GaloisBasis → Integral → AffineChartData
def AtlasFinitenessInput : Prop := GaloisBasis → Integral → ExistenceOfCompatibleCover
def SectionsLatticeInput : Prop := GaloisBasis → Integral → AffineChartData → ExistenceOfCompatibleCover → RegularFunctionsAndAffineCenters → SectionsEqLattice
def GlobalSectionsInput : Prop := GaloisBasis → Integral → AffineChartData → ExistenceOfCompatibleCover → RegularFunctionsAndAffineCenters → SectionLatticeExistence → SectionsEqLattice → SectionIdentities2
def DimensionInput : Prop := GaloisBasis → PluricanonicalDimension
def HeightEquivalenceInput : Prop := GaloisBasis → FinitePlaceValuationRings → HeightBoundIffMatrixBound
def ChartBaseChangeInput : Prop := GaloisBasis → ChartIntegralityBaseChange
def RegularFunctionsInput : Prop := GaloisBasis → FinitePlaceValuationRings → ChartIntegralityBaseChange → RegularFunctionsAndAffineCenters
def LatticeBasisInput : Prop := GaloisBasis → ExistsLatticeBasis
def ScaledPeriodsOfCompletionBounds : Prop := GaloisBasis → RegularFunctionsAndAffineCenters → ExistsLatticeBasis → Bounded2 → SectionLatticeExistence
def GaugeFromMassInput : Prop := GaloisBasis → FiniteMassOfIntegralForms → EmbeddingCombinationMassProperties → CoefficientNormProperties
def LocalSpanInput : Prop := GaloisBasis → ChartIntegralityBaseChange → Assembly → RegularFunctionsAndAffineCenters → LatticeLocalSpanBaseChange
def UpperBaseChangeInput : Prop := GaloisBasis → SectionBaseChangeProperties
def MatrixDescentInput : Prop := FinitePlaceValuationRings → CoefficientNormProperties → SectionBaseChangeProperties → MatrixBoundDescends
def MatrixBoundInput : Prop := FinitePlaceValuationRings → SectionLatticeExistence → LatticeLocalSpanBaseChange → LatticeIndexDeterminantFormula → CoefficientNormProperties → UnimodularMinimumProperties → SectionBaseChangeProperties → MatrixBoundAttained
def NodeIdealInput : Prop := NodeIdealCharacterization
def LocalDerivationPropertyOfInputs : Prop := GaloisBasis → LocalDifferentialGeneration
def ChartUnitInput : Prop := GaloisBasis → ChartFormsDifferByUnit
def NodeChartInput : Prop := GaloisBasis → NodeIdealCharacterization → SchemeNodeMatchesAlgebraic → SpreadGainIffThickness
def NodePointInput : Prop := GaloisBasis → Integral → AffineChartData → NodeIdentities2 → PointBounds2 → NodeCountModelCriterion
def NodeAssemblyInput : Prop := GaloisBasis → Integral → AffineChartData → NodeIdentities2 → PointBounds2 → ChartFormsDifferByUnit → SpreadGainIffThickness → NodeCountModelCriterion → LocalInvariantIdentities
def FinalNodeInput : Prop := NodeIdentities2 → LocalInvariantIdentities → LocalModelAtPrime → NodeSumHeightBound

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
