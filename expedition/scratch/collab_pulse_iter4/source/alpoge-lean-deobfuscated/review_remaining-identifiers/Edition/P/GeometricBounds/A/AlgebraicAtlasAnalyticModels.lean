/- Reading edition
Defines monomial charts, smooth subalgebra atlases and character spaces of function
fields, and states the localization, derivation, embedding and covering properties linking
algebraic atlases to analytic models.
-/

import P.GeometricBounds.R.RootDifferenceHeightStatements
import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates
import P.Hyperbolicity.L.LogPluriformsAndArithmeticFiniteness

noncomputable section

open Metric Set Topology Module ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2 restrictToVar Dominates2 PeriodRepresentation IsPrimitiveElementRepresentation evalPolynomialAtParams evalAt4 complexifyPolynomial)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

variable (k) in
structure IsMonomialChart (y : Fin d → K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) : Prop where
  mem : ∀ i, z i ∈ S ∧ z i ≠ 0
  span : ∀ w ∈ S, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
    KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)
  coprime : ∀ i, ∀ w ∈ S, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ S → w / z i ∈ S
  monomial : ∃ l, y l ≠ 0 ∧ (∀ j, y j / y l ∈ S) ∧ pairwiseDiffProduct (fun j => y j / y l) / ∏ i, z i ^ a i ∈ S ∧
    (∏ i, z i ^ a i) / pairwiseDiffProduct (fun j => y j / y l) ∈ S

def SmoothMonomialChart (y : Fin d → K) (A : Subalgebra k K) (z : Fin n → K) (a : Fin n → ℕ) : Prop :=
  Algebra.FormallySmooth k A ∧ IsMonomialChart k y A z a

def adjoinInv (A : Subalgebra k K) (s : K) : Subalgebra k K := Algebra.adjoin k (insert s⁻¹ A)

variable (k) in
def ratioAlgebra2 {M : ℕ} (w : Fin M → K) (s : K) : Subalgebra k K := Algebra.adjoin k (range fun i => w i / s)

def base_scale_input (D : Fin n → Derivation k K K) (z : Fin n → K) : K := (Matrix.of fun i j => D j (z i)).det

variable (k) in
structure MonomialChartModel (y : Fin d → K) (n : ℕ) where
  M : ℕ
  N : ℕ
  w : Fin M → K
  o : Fin (n + 1) → Fin M
  s : Fin N → Fin M
  z : Fin N → Fin n → K
  a : Fin N → Fin n → ℕ
  D : Basis (Fin n) K (Derivation k K K)
  one : w (o 0) = 1
  basis : IsTranscendenceBasis k fun i : Fin n => w (o i.succ)
  dual : ∀ i j, D j (w (o i.succ)) = if i = j then 1 else 0
  ne : ∀ b, w (s b) ≠ 0
  top : IntermediateField.adjoin k (range w) = ⊤
  dom : ∀ i, Dominates2 k (w ∘ o) (w i) ∧ Dominates2 k (w ∘ s) (w i)
  chart2 : ∀ b, SmoothMonomialChart y (ratioAlgebra2 k w (w (s b))) (z b) (a b)

namespace MonomialChartModel
variable {y : Fin d → K} (A : MonomialChartModel k y n)

def affineCoordinates3 (i : Fin n) : K := A.w (A.o i.succ)
def σ (b : Fin A.N) : K := A.w (A.s b)
def ring (b : Fin A.N) : Subalgebra k K := ratioAlgebra2 k A.w (A.σ b)
def volume3 (b : Fin A.N) : K := base_scale_input A.D (A.z b)
def monomialVolumeRatio (b : Fin A.N) : K := A.volume3 b / supportProduct (A.a b) (A.z b)

def IsAdmissibleAtlas (c : ℕ) : Prop := (∀ O : ValuationSubring K, (∀ x : k, algebraMap k K x ∈ O) → ∃ b, ∀ x ∈ A.ring b, x ∈ O) ∧
  ∀ b, A.volume3 b ≠ 0 ∧ IsTranscendenceBasis k (A.z b) ∧ IsFractionRing (A.ring b) K ∧ ∀ b',
    (∀ i, (A.σ b / A.σ b') ^ c * A.z b i ∈ A.ring b') ∧ (A.σ b / A.σ b') ^ c * (A.volume3 b' / A.volume3 b) ∈ A.ring b' ∧
      (A.σ b / A.σ b') ^ c * (A.monomialVolumeRatio b / A.monomialVolumeRatio b') ∈ A.ring b'

def AdmissibleScale (R : Subalgebra k K) : Prop := (∀ i, A.w i ∈ R) ∧ (∀ i, y i ∈ R ∧ ∀ j, (y i - y j)⁻¹ ∈ R) ∧
  ∀ b, (A.σ b)⁻¹ ∈ R ∧ A.volume3 b ∈ R ∧ (A.volume3 b)⁻¹ ∈ R ∧ ∀ i, (A.z b i)⁻¹ ∈ R

end MonomialChartModel

def DerivationBasisFacts : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ),
  (∀ ξ : Fin n → K, IsTranscendenceBasis k ξ →
    ∃ D : Basis (Fin n) K (Derivation k K K), ∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧
  ∀ D : Basis (Fin n) K (Derivation k K K),
    (∀ (d : ℕ) (y : Fin d → K), Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
      ∃ b : Fin n → Fin d, IsTranscendenceBasis k (y ∘ b)) ∧
    (HasTrdeg2 k K n → ∀ z : Fin n → K, IsTranscendenceBasis k z ↔ base_scale_input D z ≠ 0) ∧
    ∀ D' : Basis (Fin n) K (Derivation k K K), ∃ c ≠ (0 : K), ∀ u, placeVolumeSum D' u = c * placeVolumeSum D u

def LocalChartsAtMaximalIdeals : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (ImportedModel k K) → HasTrdeg2 k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ Y : ImportedModel k K, ∀ b,
    Algebra.FormallySmooth k (Y.chart2 b) ∧ ∀ q : PrimeSpectrum (Y.chart2 b), q.asIdeal.IsMaximal →
      ∃ (z : Fin n → K) (a : Fin n → ℕ), IsMonomialChart k y (localizationSet (Y.chart2 b) q) z a

def PrincipalLocalizationFacts : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (A : Subalgebra k K), ∀ s ∈ A, s ≠ 0 →
  (∀ x, x ∈ adjoinInv A s ↔ ∃ e : ℕ, s ^ e * x ∈ A) ∧ (Algebra.FormallySmooth k A → Algebra.FormallySmooth k (adjoinInv A s)) ∧
    ∀ (n d : ℕ) (y : Fin d → K) (z : Fin n → K) (a : Fin n → ℕ), IsMonomialChart k y A z a → IsMonomialChart k y (adjoinInv A s) z a

def MonomialChartLocalization : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K) (A : Subalgebra k K)
  (q : PrimeSpectrum A) (z : Fin n → K) (a : Fin n → ℕ), A.FG → IsMonomialChart k y (localizationSet A q) z a →
    ∃ s : A, s ∉ q.asIdeal ∧ IsMonomialChart k y (adjoinInv A s) z a

def FiniteLocalizationCover : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : ImportedModel k K) (P : Subalgebra k K → Prop),
  (∀ b (q : PrimeSpectrum (Y.chart2 b)), q.asIdeal.IsMaximal → ∃ s : Y.chart2 b, s ∉ q.asIdeal ∧ P (adjoinInv (Y.chart2 b) s)) →
  ∃ (M N : ℕ) (w : Fin (M + 1) → K) (s : Fin N → Fin (M + 1)), w 0 = 1 ∧ IntermediateField.adjoin k (range w) = ⊤ ∧
    (∀ i, Dominates2 k (w ∘ s) (w i)) ∧ ∀ b, w (s b) ≠ 0 ∧ P (ratioAlgebra2 k w (w (s b)))

def MonomialChartModelExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (ImportedModel k K) → HasTrdeg2 k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → Nonempty (MonomialChartModel k y n)

def JacobianRatioIntegrality : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (D : Basis (Fin n) K (Derivation k K K)) (z z' : Fin n → K)
  (a a' : Fin n → ℕ), Function.Injective y → IsMonomialChart k y A z a → IsMonomialChart k y A z' a' →
    base_scale_input D z ≠ 0 ∧ base_scale_input D z' / base_scale_input D z ∈ A ∧ base_scale_input D z' / supportProduct a' z' / (base_scale_input D z / supportProduct a z) ∈ A

def CompatibleSectionExistence : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : MonomialChartModel k y n), Function.Injective y → ∃ c, A.IsAdmissibleAtlas c

def SmoothJacobianPresentation : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n M : ℕ) (A : Subalgebra k K)
  [IsFractionRing A K] (z : Fin n → K) (x : Fin M → K), Algebra.adjoin k (range (Sum.elim z x)) = A →
  Algebra.FormallySmooth k A → IsTranscendenceBasis k z → (∀ j, ∃ c : Fin n → K, (∀ i, c i ∈ A) ∧
    KaehlerDifferential.D k K (x j) = ∑ i, c i • KaehlerDifferential.D k K (z i)) →
  ∃ (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k) (g : MvPolynomial (Fin n ⊕ Fin M) k),
    (∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0) ∧
    MvPolynomial.aeval (Sum.elim z x) g = 1 ∧
      ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f)

def UniformWeightedBound : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (d r : ℕ) (y : Fin (d + 2) → K) (x : Fin r → K),
  y 1 = 1 → Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
    ∃ (s : K) (e : ℕ), s ≠ 0 ∧ ∀ i, Dominates2 k (fun a => y a ^ e) (s * x i)

def MonomialJacobianValuation : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K) (S : Set K)
  (z : Fin n → K) (a : Fin n → ℕ) (D : Fin n → Derivation k K K) (O : ValuationSubring K), y 0 = 0 → IsMonomialChart k y S z a →
  (∀ x ∈ S, x ∈ O) → ∃ u : Fin n → K, ((∀ i j, i ≠ j → O.valuation (y i - y j) = 1) → ∀ i, O.valuation (u i) = 1) ∧
    O.valuation (placeVolumeSum D u) = O.valuation (base_scale_input D z / supportProduct a z)

variable [Algebra k ℂ]

def ComplexPoint (R : Subalgebra k K) : Type := R →ₐ[k] ℂ

open Classical in
def ComplexPoint.val {R : Subalgebra k K} (s : K) (φ : ComplexPoint R) : ℂ := if h : s ∈ R then (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ else 0

instance (R : Subalgebra k K) : TopologicalSpace (ComplexPoint R) := .induced (fun φ s => φ.val s) Pi.topologicalSpace

def ComplexPoint.evalFamily {R : Subalgebra k K} {ι : Type} (s : ι → K) (φ : ComplexPoint R) (i : ι) : ℂ := φ.val (s i)

def primitiveAlgebra (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) : Subalgebra k K :=
  Algebra.adjoin k (insert t (insert (MvPolynomial.aeval ξ Δ)⁻¹ (range ξ)))

def primitiveCover (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Ω : Set (ComplexPoint (primitiveAlgebra ξ t Δ))) :
    BranchedDomain (ComplexPoint (primitiveAlgebra ξ t Δ)) n := ⟨Ω, ComplexPoint.evalFamily ξ, MvPolynomial.map (algebraMap k ℂ) Δ⟩

section
variable {R : Subalgebra k K} (U : BranchedDomain (ComplexPoint R) n)

def DerivationsCompatible (D : Fin n → Derivation k K K) : Prop := ∀ s ∈ R, ∀ j, D j s ∈ R ∧ ∀ O τ, U.IsLocalSection O τ → ∀ ζ ∈ O,
  fderiv ℂ (ComplexPoint.val s ∘ τ) ζ (restrictToVar j) = (τ ζ).val (D j s)

variable (R) in
def AdmissibleBounds : Prop := ∀ (ι : Type) [Fintype ι] (g : ι → K) (f : K), (∀ i, g i ∈ R) → f ∈ R → Dominates2 k g f →
  ∃ B : ℝ, ∀ φ : ComplexPoint R, ‖φ.val f‖ ^ 2 ≤ B * normSq2 (φ.evalFamily g)

def EvalHeightRestricts : Prop := ∀ h, U.IsRegularFunction h → (∃ φ ∈ U.Ω, h φ ≠ 0) → ∃ f ≠ (0 : K), ∀ (ι : Type) [Fintype ι] [Nonempty ι]
  (g : ι → K) (s : K) (B : ℝ), (∀ i, g i ∈ R) → s ∈ R → (∀ φ ∈ U.Ω, ‖h φ * φ.val s‖ ^ 2 ≤ B * normSq2 (φ.evalFamily g)) →
    Dominates2 k g (f * s)

structure IsGoodAnalyticModel (ξ : Fin n → K) (D : Fin n → Derivation k K K) : Prop where
  fg : R.FG
  regular8 : U.IsConnectedFiniteCover
  clopen : IsClopen U.Ω
  proj : U.p = ComplexPoint.evalFamily ξ
  hData27 : ∀ s ∈ R, U.IsRegularFunction (ComplexPoint.val s)
  setup4 : DerivationsCompatible U D
  bounds2 : AdmissibleBounds R
  three_step_transfer : EvalHeightRestricts U

def MonomialChartModel.lossWeight {y : Fin d → K} (A : MonomialChartModel k y n) (c : ℕ) (φ : ComplexPoint R) : ℝ :=
  Real.log (normSq2 (φ.evalFamily fun b => A.σ b ^ c * A.monomialVolumeRatio b)) - c * U.α φ

def MonomialChartModel.IsSmoothFormDisk {y : Fin d → K} (A : MonomialChartModel k y n) (b : Fin A.N) (T : LocalChart3 (ComplexPoint R) n) : Prop :=
  (∀ φ ∈ T.V.Ω, T.V.p φ = φ.evalFamily (A.z b) ∧ T.J φ = φ.val (A.volume3 b)) ∧ ∃ Φ : ComplexVec n → ComplexPoint (A.ring b),
    ContinuousOn Φ (closedBall T.c (2 * T.r)) ∧ (∀ ζ ∈ closedBall T.c (2 * T.r), (Φ ζ).evalFamily (A.z b) = ζ) ∧
      ∀ ζ ∈ T.regularLocus, ∀ s ∈ A.ring b, (T.ι ζ).val s = (Φ ζ).val s

end

def ForAllPeriodData (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ},
    (Fin n → K) → K → MvPolynomial (Fin n) k → PeriodRepresentation n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K) (t : K)
    (Δ : MvPolynomial (Fin n) k) (Z : PeriodRepresentation n), IsPrimitiveElementRepresentation ξ t Δ Z → P ξ t Δ Z

def PeriodEmbeddingFacts : Prop := ForAllPeriodData fun {k _} _ _ _ _ {n} ξ t Δ Z =>
  IsEmbedding (fun φ : ComplexPoint (primitiveAlgebra ξ t Δ) => (φ.evalFamily ξ, φ.val t)) ∧
  range (fun φ : ComplexPoint (primitiveAlgebra ξ t Δ) => (φ.evalFamily ξ, φ.val t)) = Z.periodPoints2 ∧ MvPolynomial.aeval ξ Δ ≠ 0 ∧
  (∀ S : Polynomial (MvPolynomial (Fin n) k), evalPolynomialAtParams ξ t S ∈ primitiveAlgebra ξ t Δ ∧
    ∀ φ : ComplexPoint (primitiveAlgebra ξ t Δ), φ.val (evalPolynomialAtParams ξ t S) = evalAt4 (complexifyPolynomial S) (φ.evalFamily ξ, φ.val t)) ∧
  ∀ s ∈ primitiveAlgebra ξ t Δ, ∀ᶠ e : ℕ in Filter.atTop,
    ∃ S : Polynomial (MvPolynomial (Fin n) k), evalPolynomialAtParams ξ t S = MvPolynomial.aeval ξ Δ ^ e * s

def PrimitiveCoverFinite : Prop := ForAllPeriodData fun ξ t Δ _ => (primitiveCover ξ t Δ univ).IsFiniteCover ∧
  Nonempty (ComplexPoint (primitiveAlgebra ξ t Δ)) ∧ ∀ s ∈ primitiveAlgebra ξ t Δ, (primitiveCover ξ t Δ univ).IsRegularFunction (ComplexPoint.val s)

def PrimitiveDerivationsCompatible : Prop := ForAllPeriodData fun {k K} _ _ _ _ {n} ξ t Δ _ => ∀ D : Fin n → Derivation k K K,
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) → DerivationsCompatible (primitiveCover ξ t Δ univ) D

def PrimitiveAdmissibleBounds : Prop := ForAllPeriodData fun ξ t Δ _ => AdmissibleBounds (primitiveAlgebra ξ t Δ)

def ClopenEvalHeightRestriction : Prop := ForAllPeriodData fun ξ t Δ _ => ∀ Ω, IsClopen Ω → EvalHeightRestricts (primitiveCover ξ t Δ Ω)

def GoodModelExistence : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (D : Fin n → Derivation k K K) (u : ι → K), Nonempty (ImportedModel k K) → IsTranscendenceBasis k ξ →
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) →
    ∃ (R : Subalgebra k K) (U : BranchedDomain (ComplexPoint R) n), IsGoodAnalyticModel U ξ D ∧ ∀ i, u i ∈ R

def CharacterSpaceClosedEmbedding : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (A : Subalgebra k K) (x : ι → K),
  Algebra.adjoin k (range x) = A → IsClosedEmbedding (ComplexPoint.evalFamily x : ComplexPoint A → ι → ℂ) ∧
    range (ComplexPoint.evalFamily x : ComplexPoint A → ι → ℂ) = {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0}

def ChartLocalHomeomorph : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (z : Fin n → K) (a : Fin n → ℕ), A.FG → SmoothMonomialChart y A z a →
    IsTranscendenceBasis k z → IsLocalHomeomorph (ComplexPoint.evalFamily z : ComplexPoint A → ComplexVec n)

def CompactLocalHomeoCover : Prop := ∀ (n : ℕ) (E : Type) [TopologicalSpace E] (p : E → ComplexVec n) (Q : Set E),
  IsLocalHomeomorph p → IsCompact Q → ∃ (N : ℕ) (c : Fin N → ComplexVec n) (r : Fin N → ℝ) (Φ : Fin N → ComplexVec n → E),
    (∀ γ, 0 < r γ ∧ ContinuousOn (Φ γ) (closedBall (c γ) (2 * r γ)) ∧ ∀ ζ ∈ closedBall (c γ) (2 * r γ), p (Φ γ ζ) = ζ) ∧
      ∀ x ∈ Q, ∃ γ, p x ∈ ball (c γ) (r γ) ∧ Φ γ (p x) = x

def GenericCharacterExtension : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (A R : Subalgebra k K)
  [IsFractionRing A K] [Nonempty (ComplexPoint R)] (z : Fin n → K), A ≤ R → R.FG → (∀ i, z i ∈ A) → IsTranscendenceBasis k z →
  ∃ (H : MvPolynomial (Fin n) ℂ) (e : ComplexPoint A → ComplexPoint R), H ≠ 0 ∧ ContinuousOn e {φ | MvPolynomial.eval (φ.evalFamily z) H ≠ 0} ∧
    ∀ φ : ComplexPoint A, MvPolynomial.eval (φ.evalFamily z) H ≠ 0 → ∀ ψ : ComplexPoint R, ψ = e φ ↔ ∀ s ∈ A, ψ.val s = φ.val s

def JacobianChartChange : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (R : Subalgebra k K)
  (U : BranchedDomain (ComplexPoint R) n) (ξ z : Fin n → K) (D : Fin n → Derivation k K K), IsGoodAnalyticModel U ξ D → (∀ i, z i ∈ R) →
  base_scale_input D z ≠ 0 → (base_scale_input D z)⁻¹ ∈ R → U.Indep (fun i => ComplexPoint.val (z i)) 1 ∧ ∀ H : MvPolynomial (Fin n) ℂ, H ≠ 0 →
    ∃ V J, U.IsLeadingScaledAuto V J ∧ V.Ω = {φ ∈ U.Ω | MvPolynomial.eval (φ.evalFamily z) V.Δ ≠ 0} ∧
      (∀ ζ, MvPolynomial.eval ζ V.Δ ≠ 0 → MvPolynomial.eval ζ H ≠ 0) ∧
        ∀ φ ∈ V.Ω, V.p φ = φ.evalFamily z ∧ J φ = φ.val (base_scale_input D z)

def ForAllAtlasData (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {y : Fin (d + 2) → K}
    {R : Subalgebra k K}, MonomialChartModel k y n → BranchedDomain (ComplexPoint R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d c : ℕ) (y : Fin (d + 2) → K) (A : MonomialChartModel k y n)
    (R : Subalgebra k K) (U : BranchedDomain (ComplexPoint R) n), Function.Injective y → y 0 = 0 → y 1 = 1 → A.IsAdmissibleAtlas c → A.AdmissibleScale R →
      IsGoodAnalyticModel U A.affineCoordinates3 A.D → P A U c

def AtlasPatchesExist : Prop := ForAllAtlasData fun A U _ => ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → LocalChart3 _ _),
  IsAdaptedChartCover U T ∧ ∀ γ, A.IsSmoothFormDisk (b γ) (T γ)

def AtlasEtaleNormalized : Prop := ForAllAtlasData fun {_ _} _ _ _ _ {_ _ y _} A U c => U.IsNormalizedConfiguration (ComplexPoint.evalFamily y) ∧
  ∀ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → LocalChart3 _ _), IsAdaptedChartCover U T → (∀ γ, A.IsSmoothFormDisk (b γ) (T γ)) →
    WeightedChartCover U (ComplexPoint.evalFamily y) (A.lossWeight U c) T (fun γ => ComplexPoint.val (A.σ (b γ))) (A.a ∘ b) c

def EventualHomogeneousSpanExpansion : Prop := ForAllAtlasData fun {k K} _ _ _ _ {_ _ y _} A U c => ∀ q : ℕ, 0 < q →
  U.Vojta (A.lossWeight U c - energy (ComplexPoint.evalFamily y) + (q : ℝ)⁻¹ • U.α) → ∃ (e : ℕ) (f : K), 0 < e ∧ f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ j, ∃ i,
      O.valuation (y j ^ (e * q) * f) ≤ O.valuation (A.monomialVolumeRatio b) ^ (e * q) * O.valuation (A.w (A.o i)) ^ e

end ArithmeticCore.MilnorWood2.ArithmeticModel
