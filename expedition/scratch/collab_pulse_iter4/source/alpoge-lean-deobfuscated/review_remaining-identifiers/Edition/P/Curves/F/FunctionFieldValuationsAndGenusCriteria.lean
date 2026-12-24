/- Reading edition
Defines Dedekind models and valuation bounds, then formulates criteria relating pole
spaces, regular differentials, genus, algebraic base change and reduction of function
fields.
-/

import P.GeometricBounds.F.FunctionFieldReconstructionCriteria
import P.Curves.C.CurveFunctionFieldDictionary

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 Module IntermediateField Filter Polynomial TensorProduct KaehlerDifferential
open scoped LaurentSeries

section
variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K]

abbrev Over (W : ValuationSubring K) : Prop := ∀ c : R, algebraMap R K c ∈ W

def integralClosureAdjoin (t : K) : Subalgebra R K := (integralClosure (Algebra.adjoin R {t}) K).restrictScalars R

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

structure IsAffineDedekindModel (A : Subalgebra k K) : Prop where
  finiteType : Algebra.FiniteType k A
  isDedekind : IsDedekindDomain A
  fraction : IsFractionRing A K

def CoveringAffinePair (A B : Subalgebra k K) : Prop := IsAffineDedekindModel A ∧ IsAffineDedekindModel B ∧
  ∀ W : ValuationSubring K, Over k W → (A : Set K) ⊆ W ∨ (B : Set K) ⊆ W

abbrev Quot (M N : Submodule k K) : Type := M ⧸ N.submoduleOf M

abbrev H (A B : Subalgebra k K) : Type := Quot (A ⊔ B).toSubmodule (A.toSubmodule ⊔ B.toSubmodule)

variable (k)

def valuationBallSubmodule (Q : ValuationSubring K) (τ : K) : Submodule k K := Submodule.span k {f | Q.valuation f ≤ Q.valuation τ}

def valuationQuotientDimension (Q : ValuationSubring K) (τ : K) : ℕ := finrank k (Quot (valuationBallSubmodule k Q 1) (valuationBallSubmodule k Q τ))

def IsLocalParameterChoice (τ : ValuationSubring K → K) (S : Finset (ValuationSubring K)) : Prop := (∀ Q ∈ S, Over k Q) ∧
  ∀ Q, Over k Q → τ Q ≠ 0 ∧ τ Q ∈ Q ∧ (Q.valuation (τ Q) < 1 ↔ Q ∈ S)

def weightedPoleSpace (τ : ValuationSubring K → K) (m : ℕ) : Submodule k K :=
  Submodule.span k {y | ∀ Q, Over k Q → τ Q ^ m * y ∈ Q}

def IsSeparatingTranscendental (t : K) : Prop := Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ K

def TraceIntegral (t s : K) : Prop := ∀ f ∈ integralClosureAdjoin k t, (Algebra.trace k⟮t⟯ K (s * f) : K) ∈ Algebra.adjoin k {t}

end

def ForAllPerfectFunctionFields (P : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K], IsOneVariableFunctionField k K → P k K

def SeparatingDifferentialBasis : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => (∀ φ : K, Transcendental k φ → FiniteDimensional k⟮φ⟯ K) ∧
  (∃ t : K, IsSeparatingTranscendental k t) ∧ ∀ t : K, IsSeparatingTranscendental k t → Function.Bijective fun s : K => s • D k K t

def DedekindOverringProperties : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  (∀ C, A ≤ C → ∀ f, (∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) → f ∈ C) ∧
  (∀ f, {W : ValuationSubring K | (A : Set K) ⊆ W ∧ f ∉ W}.Finite) ∧ ∀ W : ValuationSubring K, (A : Set K) ⊆ W →
    (∀ f ∈ W, ∃ s ∈ A, W.valuation s = 1 ∧ s * f ∈ A) ∧ (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W)

def ApproximationConditions : Prop := ∀ (K : Type) [Field K] (A : Subring K), IsDedekindDomain A → IsFractionRing A K →
  ∀ (S : Finset (ValuationSubring K)) (a : ValuationSubring K → K) (c : K), (∀ P ∈ S, (A : Set K) ⊆ P) →
    ∃ f, (∀ P ∈ S, c * (f - a P) ∈ P) ∧ ∀ P ∉ S, (A : Set K) ⊆ P → f ∈ P

def IntegralClosureChartProperties : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∀ t : K, Transcendental k t → CoveringAffinePair (integralClosureAdjoin k t) (integralClosureAdjoin k t⁻¹) ∧
  (∀ W : ValuationSubring K, Over k W → ((integralClosureAdjoin k t : Set K) ⊆ W ↔ t ∈ W)) ∧
  (∀ f, f ∈ integralClosureAdjoin k t ⊔ integralClosureAdjoin k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ integralClosureAdjoin k t) ∧
  (∀ m f, f ∈ polePowerSpace k t m ↔ ∀ W : ValuationSubring K, Over k W → W.valuation f ≤ max 1 (W.valuation t) ^ m) ∧
  finrank k (Quot (integralClosureAdjoin k t).toSubmodule ((integralClosureAdjoin k t).toSubmodule.map (LinearMap.mulLeft k t))) = finrank k⟮t⟯ K

def FieldProperties : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => (∀ f : K, {W : ValuationSubring K | Over k W ∧ f ∉ W}.Finite) ∧
  (∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f) ∧
  FiniteDimensional k (algebraicClosure k K) ∧ ∀ W : ValuationSubring K, Over k W →
    (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W) ∧ ∀ τ : K, (∀ f, f ∈ valuationBallSubmodule k W τ ↔ W.valuation f ≤ W.valuation τ) ∧
      (τ ≠ 0 → FiniteDimensional k (Quot (valuationBallSubmodule k W 1) (valuationBallSubmodule k W τ)))

def PairChoiceIndependence : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∀ A B A' B' : Subalgebra k K, CoveringAffinePair A B → CoveringAffinePair A' B' →
  Nonempty (H A B ≃ₗ[k] H A' B')

def RiemannRochGenusRealization : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => IsFunctionField2 k K → ∀ t : K, Transcendental k t →
  FiniteDimensional k (H (integralClosureAdjoin k t) (integralClosureAdjoin k t⁻¹)) ∧ ∀ᶠ m in atTop,
    finrank k (polePowerSpace k t m) + finrank k (H (integralClosureAdjoin k t) (integralClosureAdjoin k t⁻¹)) = m * finrank k⟮t⟯ K + 1

def Reduction2 : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∀ (t : K) (N : Submodule k K), IsSeparatingTranscendental k t →
  (∀ s, s ∈ N ↔ TraceIntegral k t s ∧ TraceIntegral k t⁻¹ (t ^ 2 * s)) → Nonempty (N ≃ₗ[k] Dual k (H (integralClosureAdjoin k t) (integralClosureAdjoin k t⁻¹)))

def LocalIntegralGenerator : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∀ (t : K) (W : ValuationSubring K), IsSeparatingTranscendental k t → Over k W →
  t ∈ W → ∃ x ∈ integralClosureAdjoin k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
    ∀ b ∈ integralClosureAdjoin k t, u * b ∈ Algebra.adjoin k {t, x}

def LocalDifferentialDerivativeCriterion : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∀ (t x : K) (W : ValuationSubring K) (f : k[X][X]), IsSeparatingTranscendental k t →
  Over k W → t ∈ W → x ∈ W → f.Monic → f.natDegree = finrank k⟮t⟯ K → aevalAeval t x f = 0 →
  (∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧ u * y ∈ Algebra.adjoin k {t, x}) →
    ∀ s : K, s • D k K t ∈ formsOn2 k (W : Set K) ↔ s * aevalAeval t x (derivative f) ∈ W

def TraceDualityCriterion : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∀ t s : K, IsSeparatingTranscendental k t →
  (TraceIntegral k t s ↔ ∀ W : ValuationSubring K, Over k W → t ∈ W → s • D k K t ∈ formsOn2 k (W : Set K))

def GenusAndRegularFormsDimension : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ g, HasRiemannRochGenus k K g ↔ IsFunctionField2 k K ∧ finrank k (regularFormsAtAllValuationRings k K) = g) ∧ (IsFunctionField2 k K →
    FiniteDimensional k (regularFormsAtAllValuationRings k K) ∧ ∀ A B : Subalgebra k K, CoveringAffinePair A B →
      FiniteDimensional k (H A B) ∧ finrank k (H A B) = finrank k (regularFormsAtAllValuationRings k K))

def AffineDedekindModelSmoothness : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∀ A : Subalgebra k K, IsAffineDedekindModel A → Algebra.Smooth k A ∧
  RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap k A)

def MainInputs : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => IsFunctionField2 k K →
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], IsDomain (Ω ⊗[k] K)

def ForAllAlgebraicBaseChanges (P : ∀ (k K k' K' : Type) [Field k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'], Prop) : Prop :=
  ∀ (k K k' K' : Type) [Field k] [PerfectField k] [Field K] [Field k'] [Field K'] [Algebra k K] [Algebra k k']
    [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'],
    IsFunctionField2 k K → Algebra.IsAlgebraic k k' → adjoin k' (Set.range (algebraMap K K')) = ⊤ → P k K k' K'

def FunctionFieldBaseChangeProperties : Prop := ForAllAlgebraicBaseChanges fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => Algebra.IsPushout k K k' K' ∧
  IsFunctionField2 k' K' ∧ ∀ φ : K, Transcendental k φ →
    Transcendental k' (algebraMap K K' φ) ∧ finrank k'⟮algebraMap K K' φ⟯ K' = finrank k⟮φ⟯ K

def GenusPreservedByBaseChange : Prop := ForAllAlgebraicBaseChanges fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ g, HasRiemannRochGenus k K g → HasRiemannRochGenus k' K' g

def CommonExtension : Prop := ∀ (k K k' : Type) [Field k] [Field K] [Field k'] [Algebra k K] [Algebra k k'],
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Algebra k' K') (_ : Algebra k K') (_ : IsScalarTower k K K')
    (_ : IsScalarTower k k' K'), adjoin k' (Set.range (algebraMap K K')) = ⊤

def ExistsSinglePoleFunction : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => IsFunctionField2 k K → ∀ Q : ValuationSubring K, Over k Q → Q ≠ ⊤ →
  ∃ y ∉ Q, ∀ Q' ≠ Q, Over k Q' → y ∈ Q'

def RiemannRochUpperBound : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∃ c : ℕ, ∀ (τ : ValuationSubring K → K) S (m : ℕ), IsLocalParameterChoice k τ S →
  FiniteDimensional k (weightedPoleSpace k τ m) ∧ finrank k (weightedPoleSpace k τ m) ≤ c + m * ∑ Q ∈ S, valuationQuotientDimension k Q (τ Q)

def WeightedPoleSpaceRealization : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => IsFunctionField2 k K → ∀ (τ : ValuationSubring K → K) S,
  IsLocalParameterChoice k τ S → S.Nonempty → ∃ (e : ℕ) (y : K), 0 < e ∧ Transcendental k y ∧
    finrank k⟮y⟯ K ≤ e * ∑ Q ∈ S, valuationQuotientDimension k Q (τ Q) ∧ ∀ m, polePowerSpace k y m = weightedPoleSpace k τ (e * m)

def PoleSpaceDegreeBounds : Prop := ForAllPerfectFunctionFields fun k K _ _ _ => ∀ (ψ : K) (m : ℕ), Transcendental k ψ →
  FiniteDimensional k (polePowerSpace k ψ m) ∧ (0 < m → finrank k⟮ψ ^ m⟯ K = m * finrank k⟮ψ⟯ K) ∧
    ∀ φ ∈ polePowerSpace k ψ m, Transcendental k φ → finrank k⟮φ⟯ K ≤ m * finrank k⟮ψ⟯ K

def RationalPlacesAndLaurentEmbeddings : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K], (∀ P ∈ rationalValuationRings k K,
  IsDiscreteValuationRing P → ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, ∃ P ∈ rationalValuationRings k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P

def DegreeLe2 : Prop := ∀ (k K κ L : Type) [Field k] [Field K] [Algebra k K] [Field κ] [Field L] [Algebra κ L]
  (V : ValuationSubring K) (ρ : V →+* L) (φ : V), Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap k K).range} ⊆ (algebraMap κ L).range → Transcendental κ (ρ φ) → Transcendental k φ.1 ∧
    (FiniteDimensional k⟮φ.1⟯ K → FiniteDimensional κ⟮ρ φ⟯ L ∧ finrank κ⟮ρ φ⟯ L ≤ finrank k⟮φ.1⟯ K)

def AlgEquivInvariance : Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')
  (g : ℕ), (HasRiemannRochGenus k K' g → HasRiemannRochGenus k K g) ∧
    (∀ w : AbsoluteValue k ℝ, HasGoodGenusReduction K' g w → HasGoodGenusReduction K g w) ∧
    ∀ j : K' →ₐ[k] k⸨X⸩, regularOff2 (j.comp (e : K →ₐ[k] K')) = regularOff2 j

def ValuationExtensionExists : Prop := ∀ (F K k L : Type) [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
  [Algebra F k] [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosure F k]
  (g : ℕ) (w : NumberField.FinitePlace F), adjoin k (Set.range (algebraMap K L)) = ⊤ → HasRiemannRochGenus F K g →
  HasGoodGenusReduction K g w.1 → ∃ (baseField16 bigField2 : Type) (_ : Field baseField16) (_ : Field bigField2) (_ : Algebra baseField16 bigField2) (_ : IsAlgClosed baseField16)
    (W : ValuationSubring L) (ρ : W →+* bigField2) (τ : W.comap (algebraMap k L) →+* baseField16) (x : W), Function.Surjective ρ ∧
    Function.Surjective τ ∧ (∀ a : W.comap (algebraMap k L), ρ ⟨algebraMap k L a, a.2⟩ = algebraMap baseField16 bigField2 (τ a)) ∧
    (∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1) ∧ HasRiemannRochGenus baseField16 bigField2 g ∧ x.1 ∈ (algebraMap K L).range ∧
    Transcendental baseField16 (ρ x) ∧ finrank baseField16⟮ρ x⟯ bigField2 = finrank k⟮x.1⟯ L ∧
    adjoin baseField16 (ρ '' {f | f.1 ∈ (algebraMap K L).range}) = ⊤

end ArithmeticCore.SmoothCurveData
