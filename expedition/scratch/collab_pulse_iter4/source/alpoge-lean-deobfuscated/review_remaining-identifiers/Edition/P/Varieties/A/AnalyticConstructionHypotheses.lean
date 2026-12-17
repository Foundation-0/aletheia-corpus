/- Reading edition
Defines the analytic hypotheses on varieties, line fields, top forms and multilinear
derivative data, and packages the implications between them into structures used to
assemble the main estimate.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
import P.Varieties.L.LogChartPatchesAndIteratedMaps

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces2 MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace ProjectiveVarieties2

variable {σ : ChartIndexData} {J' : Type}

def Cert.HighOrderVanishing (J : Type) (ϑ : IteratedDerivativeFamily σ J') : Prop :=
  forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, iteratedFamilyDerivative ϑ G' P y v = 0
def Cert.const (J : Type) (ν : (J' → ComplexPolynomial σ.N') → PatchPolynomials σ ℂ → ℝ) : Prop :=
  forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
def Cert.IteratedDerivativeRecursionBound (J : Type) (θ : MultiplicationOperatorModel σ.N' J') (ϑ : IteratedDerivativeFamily σ J') (ν : (J' → ComplexPolynomial σ.N') → PatchPolynomials σ ℂ → ℝ) : Prop :=
  forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖iteratedFamilyDerivative ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖directionalPairing σ.d' θ G' y v₀‖ * ‖iteratedFamilyDerivative ϑ G' P y v‖
def Cert.holomorphic (J : Type) (ϑ : IteratedDerivativeFamily σ J') : Prop :=
  forAllCovers J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] EllTwo),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, iteratedFamilyDerivative ϑ G' P y' v = T y' (η y')
def Cert.GramDeterminantOrder (J : Type) (ϑ : IteratedDerivativeFamily σ J') : Prop :=
  forAllCovers J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, iteratedFamilyDerivative ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < gramDet (fun a => iteratedFamilyDerivative ϑ G' P y (v a)) → ∀ w,
      HasLogSupport (fun t => gramDet fun a => iteratedFamilyDerivative ϑ G' P (y + t • w) (v a)) 0 0
def Cert.first (J : Type) (ϑ : IteratedDerivativeFamily σ J') : Prop :=
  forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U, iteratedFamilyDerivative ϑ G' P y ![] ≠ 0 → ∀ w,
    HasLogSupport (fun t => ‖iteratedFamilyDerivative ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖iteratedFamilyDerivative ϑ G' P y ![w]‖ ^ 2 / ‖iteratedFamilyDerivative ϑ G' P y ![]‖ ^ 2))
def Cert.LiftVanishesOfZeroDerivative (J : Type) (ϑ : IteratedDerivativeFamily σ J') : Prop :=
  forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U, iteratedFamilyDerivative ϑ G' P y ![] = 0 → ∀ x ∈ vanishingLocus2 (G' y), ∀ β w,
    (∀ a, w a ∈ tangent2 (gen (G' y)) (RingHom.id ℂ) x) → (P y).liftValue (RingHom.id ℂ) β x w = 0
def Cert.IteratedDerivativeGrowthBound (J : Type) (u u' : ℕ) (ϑ : IteratedDerivativeFamily σ J') : Prop :=
  ∃ B : ℝ, forAllCovers J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → ComplexPolynomial σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), HolomorphicSmoothFamily σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ vanishingLocus2 (G₁ y) ↔ (g y).mulVec x ∈ vanishingLocus2 (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(isVector_sum_elim σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ vanishingLocus2 (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (jacobianMinor (G₁ y) ι κ)‖) →
      ‖iteratedFamilyDerivative ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖iteratedFamilyDerivative ϑ G' P y ![]‖
def Cert.IteratedDerivativeNormBound (J : Type) (ϑ : IteratedDerivativeFamily σ J') (ν : (J' → ComplexPolynomial σ.N') → PatchPolynomials σ ℂ → ℝ) : Prop :=
  forAllCovers J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ vanishingLocus2 (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ tangent2 (gen (G y)) (RingHom.id ℂ) ((P y).point2 (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).point2 (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖iteratedFamilyDerivative ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
def Cert.mass2 (J : Type) (ϑ : IteratedDerivativeFamily σ J') : Prop :=
  forAllCovers J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ vanishingLocus2 (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖iteratedFamilyDerivative ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).liftValue (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

end ProjectiveVarieties2

namespace ProjectiveVarieties2.OperatorModel
open SmoothHypersurfaces2.OperatorModel

variable {σ : ChartIndexData} {J J' : Type}

def pairPartialDeriv (p : E (σ.r * σ.n) → E σ.N') (y : E (σ.r * σ.n)) (a : Fin σ.r × Fin σ.n) : E σ.N' := partialDeriv3 p y (finProdFinEquiv a)

def isTopFormRepresentation (G' : J' → ComplexPolynomial σ.N') (P : PatchPolynomials σ ℂ) {Z : KahlerManifold (σ.r * σ.n)} (ε : Z.M → SquareMatrix σ.N') (Ω : Z.M → ℂ) : Prop :=
  IsLocallyHolomorphic (n := σ.r * σ.n) Ω ∧ ∀ (c : ComplexChart (σ.r * σ.n) Z.M) p x β, IsHolomorphicChart c → IsRegularProjectiveLiftAt G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
    chartDensity Ω c (c x) = P.liftValue (RingHom.id ℂ) β (p (c x)) (pairPartialDeriv p (c x))
def isPushedLineField (G' : J' → ComplexPolynomial σ.N') (P : PatchPolynomials σ ℂ) {M : Type} (ε : M → SquareMatrix σ.N') (g : SquareMatrix σ.N) (e : Fin σ.r → M → SquareMatrix σ.N) :
    Prop := ∀ x ∈ vanishingLocus2 G', ∀ β z i, eval x (P.h β) ≠ 0 → ε z = projectorMatrix x → e i z = projectorMatrix (g *ᵥ P.point2 (RingHom.id ℂ) β x i)

structure ThetaFamilyData2 (σ : ChartIndexData) (J' : Type) where
  m : ℕ
  𝒢 : FormFiberModel (σ.r * σ.n) (Fin m → ℂ)
  Z : (J' → ComplexPolynomial σ.N') → KahlerManifold (σ.r * σ.n)
  ε : ∀ G', (Z G').M → SquareMatrix σ.N'
  K : ∀ G', SectionHilbertModel 𝒢 (Z G')
  Ω : ∀ G', PatchPolynomials σ ℂ → (Z G').M → ℂ
  e : ∀ G', PatchPolynomials σ ℂ → Fin σ.r → (Z G').M → SquareMatrix σ.N
  γ : ∀ G', PatchPolynomials σ ℂ → Fin σ.r → (Z G').M → SquareMatrix (σ.r * σ.n)
  θ : MultiplicationOperatorModel σ.N' J'
  ϑ : IteratedDerivativeFamily σ J'

def ThetaFamilyData2.ν (D : ThetaFamilyData2 σ J') (G' : J' → ComplexPolynomial σ.N') (P : PatchPolynomials σ ℂ) : ℝ := √((D.K G').subspaceRank : ℝ) +
  (σ.N : ℝ) ^ ((σ.n + 1) * σ.r) * |∫ x, (∑ i, D.γ G' P i x).det.re / ((D.Z G').g x).det.re ∂(D.K G').μ|

def ThetaFamilyData2.withinBounds (D : ThetaFamilyData2 σ J') (J : Type) : Prop := ∀ G',
  (∃ (Z' : KahlerManifold (σ.r * σ.n)) (ε' : Z'.M → SquareMatrix σ.N'), IsProjectiveEmbedding σ.d' G' Z' ε') → IsProjectiveEmbedding σ.d' G' (D.Z G') (D.ε G') ∧
    (∀ k, (D.K G').subspaceRank = k → ∃ (b : Fin k → Completion (D.K G').S) (ι : EuclideanSpace ℂ (Fin k × Fin k) →ₗᵢ[ℂ] EllTwo)
      (ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EllTwo), (D.K G').P.IsAdaptedBasis2 b ∧
      (∀ ξ μ, IsDeformationClass σ.d' G' ξ (D.ε G') μ → D.θ G' ξ = ((√(k : ℝ) : ℝ) : ℂ)⁻¹ • ι (exists_bounded_bezout_coefficients (selfOpMatrix b ((D.K G').endoAction μ)))) ∧
      ∀ P (j : ℕ) (ξ : Fin j → _) (μ : Fin j → _), (∀ i, IsDeformationClass σ.d' G' (ξ i) (D.ε G') (μ i)) →
        D.ϑ G' P j ξ = ι' (ev ((D.K G').wordCoords b (List.ofFn μ) (D.Ω G' P)))) ∧
    ∀ (G : J → ComplexPolynomial σ.N) P, IsCompatiblePatch G G' P → isTopFormRepresentation G' P (D.ε G') (D.Ω G' P) ∧ isPushedLineField G' P (D.ε G') 1 (D.e G' P) ∧
      ∀ i, IsPulledBackFubiniStudy (D.e G' P i) (D.γ G' P i)

def forallValidData (q : ∀ (σ : ChartIndexData) (J J' : Type) [Fintype J] [Fintype J'] (rightData2 : ThetaFamilyData2 σ J'), Prop) : Prop :=
  ∀ (σ : ChartIndexData) (J J' : Type) [Fintype J] [Fintype J'] (D : ThetaFamilyData2 σ J'), D.withinBounds J → q σ J J' D

def forallAdmissibleSetup (q : ∀ (σ : ChartIndexData) (J J' : Type) (_G : J → ComplexPolynomial σ.N) (formsPrime : J' → ComplexPolynomial σ.N') (_P : PatchPolynomials σ ℂ)
    (Z : KahlerManifold (σ.r * σ.n)) (_ε : Z.M → SquareMatrix σ.N'), Prop) : Prop := ∀ (σ : ChartIndexData) (J J' : Type) (G : J → ComplexPolynomial σ.N)
  (G' : J' → ComplexPolynomial σ.N') (P : PatchPolynomials σ ℂ) (Z : KahlerManifold (σ.r * σ.n)) (ε : Z.M → SquareMatrix σ.N'), IsCompatiblePatch G G' P → IsProjectiveEmbedding σ.d' G' Z ε →
    q σ J J' G G' P Z ε

def analyticityHypothesis : Prop := ∀ (σ : ChartIndexData) (J J' : Type), ProjectiveVarieties2.forAllCovers (σ := σ) J J' fun p U _ _ P => ∀ y ∈ U, ∀ x β,
  AnalyticAt ℂ (fun q : E σ.N' × E p => eval q.1 ((P q.2).h β)) (x, y) ∧
  (∀ a : ℂ, a ≠ 0 → eval (a • x) ((P y).h β) = a ^ σ.e * eval x ((P y).h β) ∧
    (P y).point2 (RingHom.id ℂ) β (a • x) = (P y).point2 (RingHom.id ℂ) β x) ∧
  (eval x ((P y).h β) ≠ 0 → (∀ i, AnalyticAt ℂ (fun q : E σ.N' × E p => (P q.2).point2 (RingHom.id ℂ) β q.1 i) (x, y)) ∧
    ∀ w, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') =>
      (P q.1.2).liftValue (RingHom.id ℂ) β q.1.1 q.2) ((x, y), w))

def DeterminantFormLaws2 : Prop := forallAdmissibleSetup fun σ _ _ _ G' P _ ε => (∃ Ω, isTopFormRepresentation G' P ε Ω) ∧
  (isTopFormRepresentation G' P ε 0 → ∀ x ∈ vanishingLocus2 G', ∀ β w, (∀ a, w a ∈ tangent2 (gen G') (RingHom.id ℂ) x) →
    P.liftValue (RingHom.id ℂ) β x w = 0) ∧
  ∀ (p : E (σ.r * σ.n) → E σ.N') y β, AnalyticAt ℂ p y → eval (p y) (P.h β) ≠ 0 →
    (∀ i, AnalyticAt ℂ (fun z => P.point2 (RingHom.id ℂ) β (p z) i) y) ∧ P.liftValue (RingHom.id ℂ) β (p y) (pairPartialDeriv p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        partialDeriv3 (fun z => P.point2 (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det
def lineFieldExistence : Prop := forallAdmissibleSetup fun σ _ _ _ G' P Z ε => ∀ g : SquareMatrix σ.N, g.det ≠ 0 → (∃ e, isPushedLineField G' P ε g e) ∧
  ∀ e, isPushedLineField G' P ε g e → (∀ i x, ∃ c q, IsLocalAnalyticLift (e i) c q x) ∧
    ∀ (c : ComplexChart (σ.r * σ.n) Z.M) p x β i, IsHolomorphicChart c → IsRegularProjectiveLiftAt G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      IsLocalAnalyticLift (e i) c (fun y => g *ᵥ P.point2 (RingHom.id ℂ) β (p y) i) x

def dataExistence : Prop := ∀ (σ : ChartIndexData) (J J' : Type), ∃ D : ThetaFamilyData2 σ J', D.withinBounds J

def smoothLocalTopForm : Prop := forallValidData fun σ J J' _ _ D => ProjectiveVarieties2.forAllCovers J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) Φ A c₀ c φ Q,
  O ⊆ U → FamilyTrivialization G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q → ∀ q ∈ A, ∃ A', IsOpen A' ∧ q ∈ A' ∧
    A' ⊆ A ∧ ∃ F : E (σ.r * σ.n) × E p → ℂ, ContDiffOn ℝ ∞ F A' ∧
      (∀ q ∈ A', DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
      ∀ (t : O) y, (y, t.1) ∈ A' → chartDensity (D.Ω (G' t) (P t)) (c t) (φ (y, t)) = F (y, t)
def lineFieldsNondegenerateNearby : Prop := forallValidData fun _ J J' _ _ D => ProjectiveVarieties2.forAllCovers J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) (hs : s ∈ O)
  (Φ : ∀ t : O, (D.Z (G' s)).M ≃ₜ (D.Z (G' t)).M), O ⊆ U → Φ ⟨s, hs⟩ = Homeomorph.refl _ →
  (∀ x, ∃ A c₀ c φ Q, FamilyTrivialization G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧
    (c₀ x, s) ∈ A) →
  ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0

def localTrivializationExists : Prop := forallValidData fun σ J J' _ _ D => ProjectiveVarieties2.forAllCovers J J' fun p U _ G' P => ∀ s ∈ U, ∃ O : Set (E p), s ∈ O ∧
  O ⊆ U ∧ ∃ Φ μ', IsHolomorphicFamily2 O (fun t => D.Z (G' t)) (D.Z (G' s)) Φ μ' {fun t => D.Ω (G' t) (P t)} ∧
    (∀ t ∈ O, ∀ v μ, IsDeformationClass σ.d' (G' t) (isVector_sum_elim σ.d' G' t v) (D.ε (G' t)) μ → IsGloballyDbarExact (μ' t v - μ)) ∧
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0
def matrixDerivativeRepresentation : Prop := forallValidData fun σ J J' _ _ D => ProjectiveVarieties2.forAllCovers J J' fun p U _ G' P => ∀ s ∈ U, ∃ (k : ℕ) (O : Set (E p))
  (θ' : E p → E p →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (x : E p → Fin k → ℂ), s ∈ O ∧
    FormMatrixRepresentation (σ.r * σ.n) k O θ' (fun _ => {x}) ∧ ∀ t ∈ O, (D.K (G' t)).subspaceRank = k ∧
      (∀ v, ‖exists_bounded_bezout_coefficients (θ' t v)‖ = √(k : ℝ) * ‖directionalPairing σ.d' D.θ G' t v‖) ∧ ∃ ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EllTwo,
        ∀ (j : ℕ) (v : Fin j → E p), iteratedFamilyDerivative D.ϑ G' P t v = ι' (ev ((List.ofFn fun i => θ' t (v i)).prod *ᵥ x t))

def normSquaredEqIntegral : Prop := forallValidData fun _ J J' _ _ D => ProjectiveVarieties2.forAllCovers J J' fun _ U _ G' P => ∀ y ∈ U,
  Continuous (fun x => ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re) ∧ ‖iteratedFamilyDerivative D.ϑ G' P y ![]‖ ^ 2 =
    ∫ x, ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re ∂(D.K (G' y)).μ

def MeasurableConeParametrization : Prop := ∀ (σ : ChartIndexData) (J J' : Type) [Fintype J'], ProjectiveVarieties2.forAllCovers (σ := σ) J J' fun p U _ G' P =>
  Nonempty (Fin σ.q) → ∃ (Q : ℕ → E (σ.r * σ.n) × E p → E σ.N') (β : ℕ → Fin σ.q) (A : ℕ → Set (E (σ.r * σ.n) × E p)),
    (∀ i, MeasurableSet (A i) ∧ (∃ Ω D O l L, IsAnalyticConeParam G' Ω D O l L (Q i) ∧ O ⊆ U ∧ A i ⊆ D ×ˢ O) ∧ ∀ z ∈ A i,
      eval (Q i z) ((P z.2).h (β i)) ≠ 0 ∧ ∀ i', ∀ z' ∈ A i', ∀ a : ℂ, z'.2 = z.2 → Q i' z' = a • Q i z → i' = i ∧ z' = z) ∧
    ∀ t ∈ U, ∀ x ∈ vanishingLocus2 (G' t), ∃ i y, ∃ a : ℂ, (y, t) ∈ A i ∧ x = a • Q i (y, t)

def pullbackLineFieldFactorization : Prop := forallAdmissibleSetup fun σ J _ G G' P Z ε => ∀ (G₁ : J → ComplexPolynomial σ.N) (X : KahlerManifold σ.n) (ε₁ : X.M → SquareMatrix σ.N) (g : SquareMatrix σ.N) Ω,
  IsProjectiveEmbedding σ.d G₁ X ε₁ → g.det ≠ 0 → (∀ x, x ∈ vanishingLocus2 G₁ ↔ g *ᵥ x ∈ vanishingLocus2 G) → isTopFormRepresentation G' P ε Ω →
    ∃ ψ : Fin σ.r → Z.M → X.M, isPushedLineField G' P ε g⁻¹ (fun i z => ε₁ (ψ i z)) ∧ IsMultiPullbackForm ψ Ω

def push {p : ℕ} (P : E p → PatchPolynomials σ ℂ) (g : E p → SquareMatrix σ.N) (β : Fin σ.q) (i : Fin σ.r) (q : E σ.N' × E p) : E σ.N :=
  (g q.2)⁻¹ *ᵥ (P q.2).point2 (RingHom.id ℂ) β q.1 i

def isOrthogonalDeformationLift {N : ℕ} (G ξ : J → ComplexPolynomial N) (x ν : E N) : Prop :=
  x ∈ vanishingLocus2 G ∧ (∀ j, dirDerivAt G x ν j + eval x (ξ j) = 0) ∧ ∀ w, dirDerivAt G x w = 0 → fubiniStudyForm x ν w = 0

def forallPushedFamily (q : ∀ (σ : ChartIndexData) (Z : KahlerManifold (σ.r * σ.n)) (X : KahlerManifold σ.n) (componentMaps : Fin σ.r → Z.M → X.M)
    (_μ : Z.M → E (σ.r * σ.n) →L[ℝ] E (σ.r * σ.n)) (baseOperator : X.M → E σ.n →L[ℝ] E σ.n)
    (mapPredicate : (Fin σ.r → Z.M → E σ.n) → Prop), Prop) : Prop :=
  ∀ (σ : ChartIndexData) (J J' : Type) [Fintype J] [Fintype J'], ProjectiveVarieties2.forAllCovers (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → ComplexPolynomial σ.N) (g : E p → SquareMatrix σ.N), ProjectiveVarieties2.HolomorphicSmoothFamily σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ vanishingLocus2 (G₁ y) ↔ g y *ᵥ x ∈ vanishingLocus2 (G y)) → ∀ y ∈ U,
    ∀ (Z : KahlerManifold (σ.r * σ.n)) (ε : Z.M → SquareMatrix σ.N') (X : KahlerManifold σ.n) (ε₁ : X.M → SquareMatrix σ.N) (ψ : Fin σ.r → Z.M → X.M) v μ ν,
      IsProjectiveEmbedding σ.d' (G' y) Z ε → IsProjectiveEmbedding σ.d (G₁ y) X ε₁ → isPushedLineField (G' y) (P y) ε (g y)⁻¹ (fun i z => ε₁ (ψ i z)) →
      (∀ i, Continuous (ψ i)) → IsDeformationClass σ.d' (G' y) (isVector_sum_elim σ.d' G' y v) ε μ → IsDeformationClass σ.d (G₁ y) (isVector_sum_elim σ.d G₁ y v) ε₁ ν →
      q σ Z X ψ μ ν fun w => ∀ z i x η β (c' : ComplexChart σ.n X.M) p₁ (s : ℂ), ε z = projectorMatrix x →
        isOrthogonalDeformationLift (G' y) (isVector_sum_elim σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → IsHolomorphicChart c' → IsRegularProjectiveLiftAt (G₁ y) ε₁ c' p₁ (ψ i z) →
        push P g β i (x, y) = s • p₁ (c' (ψ i z)) → fromChartDeriv c' (c' (ψ i z)) (w i z) =
          tangentProjection2 p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z))

def pushedPointsAnalytic : Prop := ∀ (σ : ChartIndexData) (J J' : Type) [Fintype J] [Fintype J'], ProjectiveVarieties2.forAllCovers (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → ComplexPolynomial σ.N) (g : E p → SquareMatrix σ.N), ProjectiveVarieties2.HolomorphicSmoothFamily σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ vanishingLocus2 (G₁ y) ↔ g y *ᵥ x ∈ vanishingLocus2 (G y)) → ∀ y ∈ U, ∀ x ∈ vanishingLocus2 (G' y), ∀ β i,
      eval x ((P y).h β) ≠ 0 → AnalyticAt ℂ (push P g β i) (x, y) ∧ push P g β i (x, y) ∈ vanishingLocus2 (G₁ y) ∧ ∀ v η,
        (∀ j, dirDerivAt (G' y) x η j + eval x (isVector_sum_elim σ.d' G' y v j) = 0) →
        (∀ j, dirDerivAt (G₁ y) (push P g β i (x, y)) (fderiv ℂ (push P g β i) (x, y) (η, v)) j +
          eval (push P g β i (x, y)) (isVector_sum_elim σ.d G₁ y v j) = 0) ∧
        ∀ β' (a b : ℂ), a ≠ 0 → eval (a • x) ((P y).h β') ≠ 0 → ∃ a' b' : ℂ,
          push P g β' i (a • x, y) = a' • push P g β i (x, y) ∧ fderiv ℂ (push P g β' i) (a • x, y) (a • η + b • x, v) =
            a' • fderiv ℂ (push P g β i) (x, y) (η, v) + b' • push P g β i (x, y)
def pushedWitnessExists : Prop := forallPushedFamily fun _ _ _ _ _ _ H => ∃ w, H w
def UniformBoundLaw : Prop := forallPushedFamily fun _ _ _ ψ μ ν _ => IsMultiCompatiblePair ψ μ ν

structure AnalyticInputs : Prop extends ProjectiveGeometryInputs where
  (AnalyticityHypothesis : analyticityHypothesis) (chartTransform2 : DeterminantFormLaws2) (lineField : lineFieldExistence) (localTrivialization3 : localTrivializationExists) (derivativeRepr : matrixDerivativeRepresentation) (normSquaredIntegral : normSquaredEqIntegral) (chartVolume : MeasurableConeParametrization) (lineFieldFactorization : pullbackLineFieldFactorization) (auxInput11 : UniformBoundLaw)

structure ReductionChain : Prop where
  AnalyticityHypothesis : analyticityHypothesis
  chartTransform2 : ProjectiveGeometryInputs → DeterminantFormLaws2
  lineField : ProjectiveGeometryInputs → DeterminantFormLaws2 → lineFieldExistence
  ThetaMatrices : ProjectiveGeometryInputs → DeterminantFormLaws2 → lineFieldExistence → dataExistence
  operatorData : ProjectiveGeometryInputs → analyticityHypothesis → smoothLocalTopForm
  TraceNonvanishingFamily : ProjectiveGeometryInputs → analyticityHypothesis → lineFieldsNondegenerateNearby
  localTrivialization3 : ProjectiveGeometryInputs → smoothLocalTopForm → lineFieldsNondegenerateNearby → localTrivializationExists
  derivativeRepr : ProjectiveGeometryInputs → localTrivializationExists → matrixDerivativeRepresentation
  normSquaredIntegral : ProjectiveGeometryInputs → normSquaredEqIntegral
  chartVolume : ProjectiveGeometryInputs → analyticityHypothesis → MeasurableConeParametrization
  lineFieldFactorization : ProjectiveGeometryInputs → DeterminantFormLaws2 → lineFieldExistence → pullbackLineFieldFactorization
  auxInput11 : ProjectiveGeometryInputs → analyticityHypothesis → pushedPointsAnalytic
  PushedWitnessConstruction : ProjectiveGeometryInputs → pushedPointsAnalytic → pushedWitnessExists
  TangentProjectionCompatibility : ProjectiveGeometryInputs → pushedPointsAnalytic → pushedWitnessExists → UniformBoundLaw
  holomorphicProps : AnalyticInputs → forallValidData fun _ J _ _ _ D => Cert.HighOrderVanishing J D.ϑ ∧ Cert.IteratedDerivativeRecursionBound J D.θ D.ϑ D.ν ∧ Cert.holomorphic J D.ϑ
  secondOrderProps : AnalyticInputs → forallValidData fun _ J _ _ _ D => Cert.GramDeterminantOrder J D.ϑ ∧ Cert.first J D.ϑ
  constProps : AnalyticInputs → forallValidData fun _ J _ _ _ D => Cert.const J D.ν ∧ Cert.LiftVanishesOfZeroDerivative J D.ϑ
  nuProps : AnalyticInputs → forallValidData fun _ J _ _ _ D => Cert.IteratedDerivativeNormBound J D.ϑ D.ν
  approxValid : AnalyticInputs → forallValidData fun _ J _ _ _ D => Cert.mass2 J D.ϑ
  contractBounds : AnalyticInputs → ∀ N n d : ℕ, ∃ u u' : ℕ, forallValidData fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → Cert.IteratedDerivativeGrowthBound J u u' D.ϑ

theorem ReductionChain.hWitness (R : ReductionChain) (o : ProjectiveGeometryInputs) (tm : latticeThetaBounded) : ProjectiveVarieties2.ExistsIteratedDerivativeModel := by
  have hTrace := R.chartTransform2 o
  have hGram := R.lineField o hTrace
  have hDerivFourth := R.localTrivialization3 o (R.operatorData o R.AnalyticityHypothesis) (R.TraceNonvanishingFamily o R.AnalyticityHypothesis)
  have hAux := R.auxInput11 o R.AnalyticityHypothesis
  have q : AnalyticInputs := ⟨o, R.AnalyticityHypothesis, hTrace, hGram, hDerivFourth, R.derivativeRepr o hDerivFourth, R.normSquaredIntegral o, R.chartVolume o R.AnalyticityHypothesis, R.lineFieldFactorization o hTrace hGram, R.TangentProjectionCompatibility o hAux (R.PushedWitnessConstruction o hAux)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.contractBounds q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.ThetaMatrices o hTrace hGram σ J J'
  obtain ⟨κ, hκ⟩ := tm (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1, fun k hk =>
    let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.holomorphicProps q σ J J' D hD
  have b := R.secondOrderProps q σ J J' D hD
  have e := R.constProps q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.nuProps q σ J J' D hD,
    R.approxValid q σ J J' D hD⟩

end ProjectiveVarieties2.OperatorModel
