/- Reading edition
Defines a transcendental cone extension with Euler derivation and formulates how Gauss
valuations and polynomial coefficient descent transfer cone bounds to normalized points.
-/

import P.GeometricBounds.W.WeightedConeSystems
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

structure EulerExtension {n : ℕ} (X : DifferentialField n) : Type 1 where
  Ω : Type
  [field : Field Ω]
  [charZero : CharZero Ω]
  [algebra : Algebra X.K Ω]
  u : Ω
  D : Fin (n + 1) → Derivation ℚ Ω Ω
  free : Transcendental X.K u
  top : IntermediateField.adjoin X.K {u} = ⊤
  euler : D 0 u = u ∧ ∀ a, D 0 (algebraMap X.K Ω a) = 0
  extend : ∀ j : Fin n, D j.succ u = 0 ∧ ∀ a, D j.succ (algebraMap X.K Ω a) = algebraMap X.K Ω (X.D j a)

attribute [instance] EulerExtension.field EulerExtension.charZero EulerExtension.algebra

def IsGaussUnit (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω) (w : Ω) : Prop :=
  O.valuation w = 1 ∧ ∀ (P : Polynomial K) (i : ℕ),
    O.valuation (algebraMap K Ω (P.coeff i)) ≤ O.valuation (Polynomial.aeval w P)

def System.IsRealizingPoint (Q : System) {n : ℕ} (X : DifferentialField n) (c : ℕ) (x : Fin Q.N → X.K) : Prop :=
    Q.IsPoint2 x ∧ Q.IsSplitAlong x ∧
  (Q.forms2 x).encard ≤ c ∧ (∃ p₀, 0 < Q.wt p₀ ∧ x p₀ = 1) ∧ ∀ l, ∃ p, Q.pow x p = X.τ l

def System.cone2 (Q : System) {n : ℕ} {X : DifferentialField n} (R : EulerExtension X) (x : Fin Q.N → X.K) : Fin Q.N → R.Ω :=
  Q.scale_transfer_props R.u (algebraMap X.K R.Ω ∘ x)

def ConeExtensionExistence : Prop := ∀ (n : ℕ) (X : DifferentialField n), Nonempty (EulerExtension X)

def TranscendentalValuationExtension : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (w : Ω) (O : ValuationSubring K),
  Transcendental K w → ∃ O' : ValuationSubring Ω, O'.comap (algebraMap K Ω) = O ∧ IsGaussUnit K O' w

def ramifiedPlaceUniformizerBound : Prop := ∀ (n : ℕ) (X : DifferentialField n) (O : ValuationSubring X.K), IsDivisorial2 n O →
  ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ ∀ x, O.valuation x < 1 → x / π ∈ O

def DivisorialDerivationFrames : Prop := ∀ (n : ℕ) (X : DifferentialField n) (O : ValuationSubring X.K), IsDivisorial2 n O →
  (∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), placeVolumeSum E u = 1 ∧ ∀ j x, E j x / x ∈ O) ∧
  ∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), placeVolumeSum E u = 1 ∧ (∀ i, O.valuation (u i) = 1) ∧
    ∀ j, ∀ x ∈ O, E j x ∈ O

def ValuationDerivationComparison : Prop := ∀ (n : ℕ) (X Y : DifferentialField n) (ι : Y.K →+* X.K) (R :
    EulerExtension X) (a : X.K) (O : ValuationSubring R.Ω),
  ι ∘ Y.τ = X.τ → a ≠ 0 → IsGaussUnit X.K O (R.u * algebraMap X.K R.Ω a) →
  IsDivisorial2 n (O.comap ((algebraMap X.K R.Ω).comp ι)) → ∃ u u' : Fin n → Y.K,
    (∀ i, O.valuation (algebraMap X.K R.Ω (ι (u' i))) = 1) ∧ ∀ ξ : Fin (n + 1) → R.Ω,
      (∀ i, ξ i ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (Set.range (algebraMap X.K R.Ω ∘ ι)))) →
      O.valuation (placeVolumeSum R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (placeVolumeSum Y.D u))) ∧
        ((∀ i, O.valuation (ξ i) = 1) →
          O.valuation (placeVolumeSum R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (placeVolumeSum Y.D u'))))

def ConeVolumeIntegralOverBase : Prop := ∀ (n : ℕ) (X : DifferentialField n) (R : EulerExtension X) (O :
    ValuationSubring R.Ω) (ξ : Fin (n + 1) → R.Ω),
  (∀ a, algebraMap X.K R.Ω a ∈ O) → (O.valuation R.u = 1 → ∀ i, O.valuation (ξ i) = 1) → placeVolumeSum R.D ξ ∈ O

def RationalFunctionFieldFacts : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (u : Ω), Transcendental K u →
  (∀ (K₀ : Subfield K) (P : Polynomial K), Polynomial.aeval u P ∈ Subfield.closure (insert u (algebraMap K Ω '' K₀)) →
    ∀ i, P.coeff i ∈ K₀) ∧
  (IntermediateField.adjoin K {u} = ⊤ → ∀ (f : Ω) (e : ℕ), (∀ O : ValuationSubring Ω, (∀ a, algebraMap K Ω a ∈ O) →
    (u ∈ O → f ∈ O) ∧ (u ∉ O → f / u ^ e ∈ O)) → ∃ P : Polynomial K, P.natDegree ≤ e ∧ Polynomial.aeval u P = f)

def SystemScalingProperties : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
  (μ : L), Q.BoxEstimates → Q.IsPoint2 x → μ ≠ 0 → Q.IsPoint2 (Q.scale_transfer_props μ (ρ ∘ x)) ∧
    (∀ p, Q.pow (Q.scale_transfer_props μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p)) ∧ (Q.IsSplitAlong x →
        Q.IsSplitAlong (Q.scale_transfer_props μ (ρ ∘ x)) ∧
      Q.forms2 (Q.scale_transfer_props μ (ρ ∘ x)) = (fun z => (z.1, Q.scale_transfer_props μ (ρ ∘ z.2))) '' Q.forms2 x ∧
      ∀ (O : ValuationSubring L) (a : K), Q.ImportedBelow x (O.comap ρ) a →
          Q.ImportedBelow (Q.scale_transfer_props μ (ρ ∘ x)) O (μ * ρ a))

def ConeFormValuationBound : Prop := ∀ (Q : System) (n c j k : ℕ) (X : DifferentialField n) (R : EulerExtension X)
    (x : Fin Q.N → X.K), Q.BoxEstimates → Q.Approximation3 →
  Q.IsRealizingPoint X c x → ∃ f ∈ gen (Q.cone2 R x), f ≠ 0 ∧ ∀ O : ValuationSubring R.Ω, (∀ a : ℚ, (a : R.Ω) ∈ O) →
    ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.cone2 R x)) ∧ (Q.Good (Q.cone2 R x) O → ∀ i, O.valuation (ξ i) = 1) ∧
      ∀ a, Q.ImportedBelow (Q.cone2 R x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (Q.pow (Q.cone2 R x) p) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.valuationExponent c) * (Q.pow (Q.cone2 R x) p ^ k * f)) ≤
          B ^ (n + 3) * O.valuation (placeVolumeSum R.D ξ) ^ (j * Q.valuationExponent c + k * Q.E + 1)

def System.IsRescaledChartLift (Q : System) {n : ℕ} {X Y : DifferentialField n} (ι : Y.K →+* X.K) (x : Fin Q.N → X.K) (a : X.K)
    (z : Fin Q.r × (Fin Q.N → X.K)) (l : Fin Q.q) (x' z' : Fin Q.N → Y.K) : Prop := ι ∘ Y.τ = X.τ ∧ a ≠ 0 ∧
  z ∈ Q.forms2 x ∧ ι ∘ x' = Q.scale_transfer_props a⁻¹ x ∧ ι ∘ z' = Q.scale_transfer_props a⁻¹ z.2 ∧ aeval z' (Q.δ z.1 l) ≠ 0

def NormalizedPointSectionBound : Prop := ∀ (Q : System) (n c j : ℕ) (X : DifferentialField n) (x : Fin Q.N →
    X.K), Q.BoxEstimates → Q.Approximation3 → Q.IsRealizingPoint X c x →
  ∃ (i : ℕ) (F : X.K), i ≤ (n + 3) * Q.W ∧ F ≠ 0 ∧ (∀ a ≠ (0 : X.K), F ∈ gen (Q.scale_transfer_props a⁻¹ x)) ∧ ∀ p p',
    (∀ O, ∀ a ≠ (0 : X.K), IsDivisorial2 n O → Q.ImportedBelow x O a →
        ∃ u, X.Le O ((j * Q.valuationExponent c + (n + 5) * Q.E + 1) * Q.W)
      (Q.pow x p * Q.pow x p' * a ^ ((j * Q.valuationExponent c + i) * Q.W) * F) u) ∧
    ∀ (Y : DifferentialField n) (ι : Y.K →+* X.K) a z l x' z' b, Q.IsRescaledChartLift ι x a z l x' z' →
      ι b = Q.pow x p * Q.pow x p' * a ^ ((j * Q.valuationExponent c + i) * Q.W) * F →
        Y.HasUnitDivisorialBound (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') ((j * Q.valuationExponent c +
            (n + 5) * Q.E + 1) * Q.W) b

def ConeExtensionFromDualDerivations : Prop := LogJacobianBounds.DualDerivationsExist2 →
    LogJacobianBounds.DerivationBasisExtensionality → ConeExtensionExistence
def DivisorialFramesFromUniformizers : Prop := DivisorialDerivationGrowth → LogJacobianBounds.DualDerivationsExist2 →
    ramifiedPlaceUniformizerBound → DivisorialDerivationFrames
def DerivationComparisonReduction : Prop := CoordinateFieldEmbeddingFacts → DivisorialDerivationFrames → ValuationDerivationComparison
def ConeFormBoundFromScaling : Prop := LogJacobianBounds.DualDerivationsExist2 →
    LogJacobianBounds.DerivationBasisExtensionality → SystemScalingProperties → ConeFormValuationBound
def NormalizedBoundFromConeDescent : Prop := CoordinateFieldEmbeddingFacts → ConeExtensionExistence →
    TranscendentalValuationExtension → ValuationDerivationComparison → ConeVolumeIntegralOverBase →
    RationalFunctionFieldFacts → SystemScalingProperties → ConeFormValuationBound →
  NormalizedPointSectionBound

end ArithmeticCore.MilnorWood2.Cone
