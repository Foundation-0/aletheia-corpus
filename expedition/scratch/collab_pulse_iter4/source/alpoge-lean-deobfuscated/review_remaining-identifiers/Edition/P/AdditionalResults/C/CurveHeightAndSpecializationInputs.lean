/- Reading edition
Defines hypotheses linking divisor dimensions, specialization heights, discriminants,
logarithmic Jacobian estimates and valuation bounds to height inequalities for function
fields and hyperbolicity.
-/

import P.AdditionalResults.L.LogGeneralTypeAndSpecializationBounds
import P.AdditionalResults.U.UniformBoundsDeductionPipeline
import P.AdditionalResults.D.DerivationsAndCanonicalDegree
import P.AdditionalResults.F.FinitePlaceHeightsAndOrbitZeros
import P.AdditionalResults.N.NumberFieldPlacesAndHeightBaseChange
import P.AdditionalResults.F.FiniteLogJacobianDerivativeBounds

set_option autoImplicit false
noncomputable section
namespace PartialHomomorphisms
open IntermediateField ArithmeticBackground BoundContext UniformBounds2 GT Set NumberField Module Height
open Real (log posLog)
section cmFieldPropertiesProof
variable {k E F : Type} [Field k] [Field E] [Algebra k E] [Field F]
def HasUniquePole (v : IndexSet k E) (ζ : E) : Prop := v.ord2 ζ < 0 ∧ ∀ v' : IndexSet k E, v' ≠ v → v'.OrderGE ζ 0
variable (k) in
def HasPoleBound (t ω : E) (d : ℕ) : Prop := ∀ v : IndexSet k E, v.OrderGE ω (d * min (v.ord2 t) 0)
def lam (ζ : IndexSet k E → E) (p : E → F) (w : AbsoluteValue F ℝ) (v : IndexSet k E) : ℝ := posLog (w (p (ζ v))) / (-v.ord2 (ζ v) : ℤ)
def normalizedPoleHeight [NumberField F] (ζ : IndexSet k E → E) (p : E → F) (v : IndexSet k E) : ℝ := logHeight₁ (p (ζ v)) / (-v.ord2 (ζ v) : ℤ)
open Classical in
def adjustedPoleOrder {σ : Type} (j : E) (u : σ → E) (v : IndexSet k E) : ℤ := -v.ord2 j - if ∃ i, v.ord2 (u i) ≠ 0 then 1 else 0
def specializedAdjustedLogSum {B σ : Type} [NumberField F] (p : E → F) (j : B → E) (u : B → σ → E) (a : InfinitePlace F → B) (b : FinitePlace F → B) : ℝ :=
  weightedPlaceSum2 (fun w => log (norm2 w)) (p ∘ j) (fun β i => p (u β i)) a b
variable (k E)
def WithUniformLocalHeightError (q : ∀ (F : Type) [Field F], (E → F) → AbsoluteValue F ℝ → ℝ → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] (p : E → F) (w : AbsoluteValue F ℝ), CoordinateFamily ℤ G p → (IsNonarchimedean w ∨ w 2 = 2) →
    q F p w C (C * (posLog (w 2) + ∑ c ∈ T, posLog (w (p (algebraMap k E c)))))
def WithUniformNumberFieldHeightError (q : ∀ (F : Type) [Field F] [NumberField F], (E → F) → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] [NumberField F] (p : E → F), CoordinateFamily ℤ G p → q F p (C * (finrank ℚ F + ∑ c ∈ T, logHeight₁ (p (algebraMap k E c))))
end cmFieldPropertiesProof
def ForAllCurveModels (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], Prop) : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [OneVariableFunctionField k E], q k E
def ForBoundedPolynomialFamilies (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], E → Prop) : Prop := ForAllCurveModels fun k E _ _ _ => ∀ t : E, Transcendental k t → q k E t
def UniformCurveSpecialization (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (q : ℕ → ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (R → E) → ℕ → Prop) : Prop :=
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ), ForAllCurveModels fun k E _ _ _ => ∀ p : R → E, CoordinateFamily ℤ G p → q C k E p (∑ c ∈ T, indexWeight k (p (algebraMap Ω R c)))

def DivisorLowerBoundFromPoleBasis : Prop := ForBoundedPolynomialFamilies fun k E _ _ _ t => ∀ (ω : Fin (indexWeight k t) → E) (d : Fin (indexWeight k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, HasPoleBound k t (ω j) (d j)) →
  ∀ D : IndexSet k E →₀ ℕ, ∃ f : Fin (D.degree + indexWeight k t - ∑ j, d j) → E, LinearIndependent k f ∧ ∀ i (v : IndexSet k E), v.OrderGE (f i) (-D v)
def GenusDivisorEstimates2 : Prop := ForAllCurveModels fun k E _ _ _ => (∀ D : IndexSet k E →₀ ℕ, (∃ f : Fin (D.degree + 1 - genus2 k E) → E, LinearIndependent k f ∧ ∀ i (v : IndexSet k E), v.OrderGE (f i) (-D v)) ∧
    (∀ n (f : Fin n → E), LinearIndependent k f → (∀ i (v : IndexSet k E), v.OrderGE (f i) (-D v)) → n ≤ D.degree + 1) ∧
    ∀ D' : IndexSet k E →₀ ℕ, genus2 k E + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : IndexSet k E, v.OrderGE f (D' v - D v)) ∧
  (∀ v : IndexSet k E, ∃ ζ, HasUniquePole v ζ ∧ indexWeight k ζ ≤ genus2 k E + 1) ∧ ∀ t : E, Transcendental k t → ∀ (ω : Fin (indexWeight k t) → E) (d : Fin (indexWeight k t) → ℕ),
    LinearIndependent k⟮t⟯ ω → (∀ j, HasPoleBound k t (ω j) (d j)) → genus2 k E + indexWeight k t ≤ ∑ j, d j + 1
def AdaptedPolynomialBasis : Prop := ForBoundedPolynomialFamilies fun k E _ _ _ t => ∃ (ω : Fin (indexWeight k t) → E) (d : Fin (indexWeight k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ (∀ j, HasPoleBound k t (ω j) (d j)) ∧
  ∑ j, d j + 1 ≤ genus2 k E + indexWeight k t ∧ ∀ r f, HasPoleBound k t f r → ∃ c : Fin (indexWeight k t) → Polynomial k, f = ∑ j, Polynomial.aeval t (c j) * ω j ∧ ∀ j, c j ≠ 0 → (c j).natDegree + d j ≤ r
def BoundedGeneralTypePresentation : Prop := ForBoundedPolynomialFamilies fun k E _ _ _ t => ∀ a d, HasPoleBound k t a d → ∃ τ : Polynomial k, τ.natDegree ≤ d ∧ (Algebra.trace k⟮t⟯ E a : E) = Polynomial.aeval t τ
def DoubleCoverWithSmallBoundary : Prop := ForAllCurveModels fun k E _ _ _ => ∀ S : Finset (IndexSet k E), 2 * genus2 k E + S.card ≤ 2 → ∃ (E' : Type) (_ : Field E') (_ : Algebra k E') (_ : OneVariableFunctionField k E')
  (φ : E →ₐ[k] E') (S' : Finset (IndexSet k E')), growthRate φ = 2 ∧ 2 * genus2 k E' + S'.card ≤ 2 ∧ ∀ v ∈ S, ∀ w : IndexSet k E', (∀ u, v.OrderGE u 0 → w.OrderGE (φ u) 0) → w ∈ S'
def RatIndicatorGenusFormula : Prop := ForAllCurveModels fun k E _ _ _ => ratIndicator k E = 2 - 2 * genus2 k E

def LocalHeightBoundFromRegularity : Prop := ForAllCurveModels fun k E _ _ _ => ∀ (Y : Finset E) (a : E), (∀ v : IndexSet k E, (∀ y ∈ Y, v.OrderGE y 0) → v.OrderGE a 0) →
  WithUniformLocalHeightError k E fun _ _ p w C e => posLog (w (p a)) ≤ C * ∑ y ∈ Y, posLog (w (p y)) + e
def ForAllSinglePoleFamilies (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (IndexSet k E → E) → Prop) : Prop := ForAllCurveModels fun k E _ _ _ => ∀ ζ, (∀ v, HasUniquePole v (ζ v)) → q k E ζ
def LocalLogApproximationAndSeparation : Prop := ForAllSinglePoleFamilies fun k E _ _ _ ζ => ∀ (S : Finset (IndexSet k E)) (Y : Finset E), (∀ f ∈ Y, f ≠ 0 ∧ ∀ v ∉ S, v.ord2 f = 0) → WithUniformLocalHeightError k E fun _ _ p w _ e =>
  (∀ f ∈ Y, p f ≠ 0 ∧ |log (w (p f)) + ∑ v ∈ S, v.ord2 f * lam ζ p w v| ≤ e) ∧ ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → min (lam ζ p w v) (lam ζ p w v') ≤ e
def NormalizedHeightComparison : Prop := ForAllSinglePoleFamilies fun k E _ _ _ ζ => ∀ (v₀ v : IndexSet k E) (y : E), ∀ δ > (0 : ℝ), WithUniformNumberFieldHeightError k E fun _ _ _ p e =>
  |normalizedPoleHeight ζ p v - normalizedPoleHeight ζ p v₀| ≤ δ * normalizedPoleHeight ζ p v₀ + e ∧ |logHeight₁ (p y) - indexWeight k y * normalizedPoleHeight ζ p v₀| ≤ δ * normalizedPoleHeight ζ p v₀ + e
def WeightedHeightToAdjustedLogSum : Prop := ForAllSinglePoleFamilies fun k E _ _ _ ζ => ∀ (B σ : Type) [Fintype B] [Fintype σ] (j : B → E) (u : B → σ → E) (b : IndexSet k E → B) (S : Finset (IndexSet k E)),
  (∀ β, j β ≠ 0 ∧ (∀ i, u β i ≠ 0) ∧ ∀ v ∉ S, v.ord2 (j β) = 0 ∧ ∀ i, v.ord2 (u β i) = 0) → WithUniformNumberFieldHeightError k E fun _ _ _ p e =>
    ∃ a b', ∑ v ∈ S, adjustedPoleOrder (j (b v)) (u (b v)) v * normalizedPoleHeight ζ p v ≤ specializedAdjustedLogSum p j u a b' + e
def NumberFieldQuotientDiscriminantBound : Prop := ∀ (F₀ : Type) [Field F₀] [NumberField F₀] (n : ℕ) (M : ℝ), 0 < n → ∃ C : ℝ, ∀ (A : Type) [CommRing A] [Algebra F₀ A] (ω : Basis (Fin n) F₀ A) (r : Fin n → ℝ),
  (∀ i, IsIntegral ℤ (ω i) ∧ 1 ≤ r i) → Algebra.discr F₀ ω ≠ 0 → (∀ (s : F₀ →+* ℂ) i j, ‖s (Algebra.trace F₀ A (ω i * ω j))‖ ≤ M * (r i * r j)) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F₀ F) (_ : A →ₐ[F₀] F), finrank F₀ F ≤ n ∧
      n * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * ∑ i, log (r i) + C)
def NumberFieldSpecializationDiscriminantBound : Prop := ForBoundedPolynomialFamilies fun k E _ _ _ t => ∀ (G : Finset E) (T : Finset k), ∃ C b₀ : ℕ, ∀ b ≥ b₀, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (p : E → F),
  CoordinateFamily ℤ G p ∧ p t = b ∧ finrank ℚ F ≤ C ∧ (∀ c ∈ T, logHeight₁ (p (algebraMap k E c)) ≤ C) ∧
    indexWeight k t * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * (genus2 k E + indexWeight k t - 1 : ℕ) * log b + C)
def ValuationSumBoundFromSpecializations : Prop := ForAllCurveModels fun k E _ _ _ => ∀ (B σ ι : Type) [Fintype B] [Fintype σ] [Fintype ι] (j : B → E) (u : B → σ → E) (y : ι → E) (e : ι → ℝ) (C : ℕ) (c : ℕ → ℝ)
  (G : Finset E), (∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) → (∀ (F : Type) [Field F] [NumberField F] (p : E → F), CoordinateFamily ℤ G p → ∀ a b,
    specializedAdjustedLogSum p j u a b ≤ ∑ i, e i * logHeight₁ (p (y i)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|) →
  ∀ b : IndexSet k E → B, (∑ᶠ v, adjustedPoleOrder (j (b v)) (u (b v)) v : ℤ) ≤ ∑ i, e i * indexWeight k (y i) + 4 * C * genus2 k E

def UniformOverIndependentParameters (q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Prop) : Prop :=
  ForAllFieldExtensions fun Ω R _ _ _ => ∀ n z D, IsDualTranscendenceFrame z D → q Ω R n z D
def ArithmeticLogJacobianBound : Prop := UniformOverIndependentParameters fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, logJacobianDet2 D (u β) ≠ 0) → ∀ ε > (0 : ℝ),
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ) (c : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (p : R → F), CoordinateFamily ℤ G p → ∀ a b,
    specializedAdjustedLogSum p (fun β => logJacobianDet2 D (u β)) u a b ≤ ε * ∑ i, (logHeight₁ (p (z i)) + ∑ β, logHeight₁ (p (u β i))) +
      C * ∑ t ∈ T, logHeight₁ (p (algebraMap Ω R t)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|
def AlgebraicSpecializationDegreeBound : Prop := ForAllFieldExtensions fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → R) (y : R), IsAlgebraic (adjoin Ω (range s)) y →
  UniformCurveSpecialization Ω R fun C k _ _ _ _ p h => indexWeight k (p y) ≤ C * (∑ i, indexWeight k (p (s i)) + h)
def CurveLogJacobianBound : Prop := UniformOverIndependentParameters fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, logJacobianDet2 D (u β) ≠ 0) → ∀ ε > (0 : ℝ), UniformCurveSpecialization Ω R fun C k E _ _ _ p h =>
  ∀ b : IndexSet k E → B, (∑ᶠ v, adjustedPoleOrder (p (logJacobianDet2 D (u (b v)))) (p ∘ u (b v)) v : ℤ) ≤ ε * ∑ i, indexWeight k (p (z i)) + C * (genus2 k E + h)
def WeightedOrderComparison : Prop := ∀ (R E : Type) [Field R] [Field E] (G : Finset R) (p : R → E) (V : ValuationSubring E), CoordinateFamily ℤ G p → ∃ O : ValuationSubring R,
  ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ a' ∈ Algebra.adjoin ℤ (G : Set R), p a' ≠ 0 → (O.valuation a ≤ O.valuation a' ↔ V.valuation (p a) ≤ V.valuation (p a'))
def ValuationCompactnessAndBounds : Prop := ForAllFieldExtensions fun Ω R _ _ _ => (∀ (A : Type) (q : A → ValuationSubring R → Prop), (∀ a, ∃ Y : Finset R, ∀ O O', (∀ y ∈ Y, y ∈ O ↔ y ∈ O') → q a O → q a O') →
    (∀ O, Over Ω O → ∃ a, q a O) → ∃ (U : Finset A) (T : Finset Ω), ∀ O, (∀ c ∈ T, algebraMap Ω R c ∈ O) → ∃ a ∈ U, q a O) ∧
  ∀ (ι : Type) [Fintype ι] (y : ι → R) (f : R), (∀ O, Over Ω O → O.valuation f ≤ maxValuation2 O y) →
    ∃ T : Finset Ω, ∀ O : ValuationSubring R, O.valuation f ≤ UniformBounds2.ht (fun c : T => algebraMap Ω R c) O * maxValuation2 O y
def UnitBoundAtIntegralParameters : Prop := UniformOverIndependentParameters fun Ω R _ _ _ _ _ D => ∀ m > 0, ∀ (ι : Type) [Fintype ι] (s : ι → R) c g, TaggedIndex D m (fun O => UniformBounds2.ht s O ^ c) g →
  ∀ O, Over Ω O → (∀ i, s i ∈ O) → HasLogJacobianValuationBound D O m g 1
def ForAllLogFormData (q : ∀ (Ω R ι α : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype α] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Set ι → (ι → R) → ι →
    ℕ → (α → R) → Prop) : Prop := UniformOverIndependentParameters fun Ω R _ _ _ n z D => ∀ (ι α : Type) [Fintype ι] [Fintype α] J x j₀, j₀ ∈ J → x j₀ ≠ 0 → ∀ m > 0, ∀ a ≠ 0, q Ω R ι α n z D J x j₀ m a
def LocalLogJacobianWitness : Prop := ForAllLogFormData fun Ω R _ _ _ _ _ _ _ n _ D J x j₀ m a => ∀ f, Log2 D J x m a f → ∀ A > 0, ∀ O, Over Ω O → ∃ u : Fin n → R, logJacobianDet2 D u ≠ 0 ∧
  (IsAdapted J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation (f ^ A * x j₀) ≤ (maxValuation2 O a * O.valuation (logJacobianDet2 D u) ^ m) ^ A * maxValuation2 O x
def LogFormSpecializationHeightBound : Prop := ForAllLogFormData fun Ω R _ _ _ _ _ _ _ _ z D J x _ m a => ∀ s (f : Fin s → R), (∀ i, Log2 D J x m a (f i)) → ∀ ε > (0 : ℝ), UniformCurveSpecialization Ω R fun C k E _ _ _ p h =>
  (ArithmeticBackground.ht k (p ∘ f) : ℝ) ≤ m * count2 k J (p ∘ x) + ArithmeticBackground.ht k (p ∘ a) + ε * (ArithmeticBackground.ht k (p ∘ x) + ∑ i, indexWeight k (p (z i))) + C * (genus2 k E + h)
def LogGeneralTypeHeightBound : Prop := ForAllFieldExtensions fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → LogGeneralType Ω J x →
  UniformCurveSpecialization Ω R fun C k E _ _ _ p h => ArithmeticBackground.ht k (p ∘ x) ≤ (C * (2 * genus2 k E + count2 k J (p ∘ x) - 2 + h) : ℕ)
def FullIndexGeneralTypeEquivalence : Prop := ForAllFieldExtensions fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → R), LogGeneralType Ω univ x ↔ GeneralType2 Ω R
def HeightBoundReductions : Prop := AlgebraicSpecializationDegreeBound → (LogFormSpecializationHeightBound → LogFormHeightBound) ∧ (LogGeneralTypeHeightBound → HeightConductorBound)
def HyperbolicityFromHeightBounds : Prop := GeneralTypeStableUnderBaseChange → GeneralTypeOpenSpecialization → FullIndexGeneralTypeEquivalence → LogGeneralTypeHeightBound → Hyperbolic2
def HypersurfaceBoundFromLogForms : Prop := DualDerivationsAndJacobianChange → LogFormHeightBound → SmoothHypersurfaceHeightBound
end PartialHomomorphisms
