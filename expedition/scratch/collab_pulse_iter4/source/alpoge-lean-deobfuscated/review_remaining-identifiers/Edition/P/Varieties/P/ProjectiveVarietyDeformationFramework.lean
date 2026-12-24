/- Reading edition
Defines the Fubini–Study form, projective lifts and charts of smooth projective varieties,
and states hypotheses on graphs, implicit functions, trivializations and deformation
classes, assembled into a reduction structure for lattice theta bounds.
-/

import P.Varieties.K.KahlerChartModelDefinitions
import P.Varieties.H.HolomorphicFamiliesOfCanonicalCones

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

variable {n N k : ℕ} {J : Type}

def pairing2 (x y : E N) : ℂ := star x ⬝ᵥ y
def projectorMatrix (x : E N) : SquareMatrix N := Matrix.of fun i j => x i * star (x j) / pairing2 x x

def fubiniStudyForm (x u u' : E N) : ℂ := pairing2 u' u / pairing2 x x - pairing2 x u * pairing2 u' x / pairing2 x x ^ 2

def partialDeriv3 (p : E n → E N) (y : E n) (j : Fin n) : E N := fderiv ℂ p y (Pi.single j 1)
def pullbackMetricMatrix (p : E n → E N) (y : E n) : SquareMatrix n := Matrix.of fun j l => fubiniStudyForm (p y) (partialDeriv3 p y j) (partialDeriv3 p y l)
def distancePotential (p : E n → E N) (y : E n) (j : Fin n) : ℂ := pairing2 (p y) (partialDeriv3 p y j) / pairing2 (p y) (p y)
def tangentProjection2 (p Y : E n → E N) (y : E n) : E n := (fun l => fubiniStudyForm (p y) (Y y) (partialDeriv3 p y l)) ᵥ* (pullbackMetricMatrix p y)⁻¹

def IsConeImmersionAt (p : E n → E N) (y : E n) : Prop :=
  AnalyticAt ℂ p y ∧ ∀ (a : ℂ) (w : E n), a • p y + fderiv ℂ p y w = 0 → a = 0 ∧ w = 0

def dirDerivAt (G : J → ComplexPolynomial N) (x w : E N) (j : J) : ℂ := ∑ i, eval x (pderiv i (G j)) * w i

section
variable {M : Type} [TopologicalSpace M]

def IsRegularProjectiveLiftAt (G : J → ComplexPolynomial N) (ε : M → SquareMatrix N) (c : ComplexChart n M) (p : E n → E N) (x : M) : Prop := x ∈ c.source ∧
  ∀ᶠ y in 𝓝 (c x), IsConeImmersionAt p y ∧ p y ∈ vanishingLocus2 G ∧ projectorMatrix (p y) = ε (c.symm y) ∧
    ∀ w, dirDerivAt G (p y) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u

def isProjectiveLiftAt (ε : M → SquareMatrix N) (c : ComplexChart n M) (p : E n → E N) (x : M) : Prop :=
  x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), IsConeImmersionAt p y ∧ projectorMatrix (p y) = ε (c.symm y)

def isProjectiveEmbedding (G : J → ComplexPolynomial N) (ε : M → SquareMatrix N) : Prop := IsEmbedding ε ∧ Set.range ε = projectorMatrix '' vanishingLocus2 G

variable [ChartedSpace (E n) M]

def Loc (G ξ : J → ComplexPolynomial N) (ε : M → SquareMatrix N) (c : ComplexChart n M) (p Y : E n → E N) (x : M) : Prop := IsHolomorphicChart c ∧ IsRegularProjectiveLiftAt G ε c p x ∧
  AnalyticAt ℂ Y (c x) ∧ ∀ᶠ y in 𝓝 (c x), ∀ j, dirDerivAt G (p y) (Y y) j + eval (p y) (ξ j) = 0

def IsDeformationClass (d : ℕ) (G ξ : J → ComplexPolynomial N) (ε : M → SquareMatrix N) (μ : M → E n →L[ℝ] E n) : Prop := (∀ j, (ξ j).IsHomogeneous d) ∧
  (∀ (c : ComplexChart n M) p x, IsHolomorphicChart c → IsRegularProjectiveLiftAt G ε c p x → ∃ Y, Loc G ξ ε c p Y x) ∧
    ∀ (c : ComplexChart n M) p Y x, Loc G ξ ε c p Y x → IsLocalRepresentative μ c (-tangentProjection2 p Y) x
end

structure IsProjectiveEmbedding (d : ℕ) (G : J → ComplexPolynomial N) (Z : KahlerManifold n) (ε : Z.M → SquareMatrix N) : Prop where
  form : ∀ j, (G j).IsHomogeneous d
  lines : isProjectiveEmbedding G ε
  holomorphic : ∀ c : ComplexChart n Z.M, IsHolomorphicChart c ↔ ∀ x ∈ c.source, ∃ p, IsRegularProjectiveLiftAt G ε c p x
  metric : ∀ (c : ComplexChart n Z.M) p x, IsHolomorphicChart c → IsRegularProjectiveLiftAt G ε c p x → chartMetric Z.g c =ᶠ[𝓝 (c x)] pullbackMetricMatrix p

structure IsAnalyticConeParam (G : E k → J → ComplexPolynomial N) (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N) (L : E N →L[ℂ] E n)
    (P : E n × E k → E N) : Prop where
  opens : IsOpen Ω ∧ IsOpen D ∧ IsOpen O
  hAnalytic2 : AnalyticOnNhd ℂ P (D ×ˢ O)
  mem : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ∈ vanishingLocus2 (G t) ∩ Ω ∧ pairing2 l (P (y, t)) = 1 ∧ L (P (y, t)) = y ∧
    ∀ w, dirDerivAt (G t) (P (y, t)) w = 0 ↔ ∃ (a : ℂ) (u : E n), w = a • P (y, t) + fderiv ℂ (fun y' => P (y', t)) y u
  hLeftInverse5 : ∀ t ∈ O, ∀ z ∈ vanishingLocus2 (G t) ∩ Ω, pairing2 l z = 1 → L z ∈ D ∧ P (L z, t) = z

def forAllEmbeddedFamilies (q : ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (_U : Set (E k)) (_G : E k → J → ComplexPolynomial N) (Z : E k → KahlerManifold n)
    (_ε : ∀ t, (Z t).M → SquareMatrix N), Prop) : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k))
  (G : E k → J → ComplexPolynomial N) (Z : E k → KahlerManifold n) (ε : ∀ t, (Z t).M → SquareMatrix N), ProjectiveVarieties2.HolomorphicSmoothFamily n d a b U G →
    (∀ t ∈ U, IsProjectiveEmbedding d (G t) (Z t) (ε t)) → q n N k d a b J U G Z ε

def pullbackMetricFacts : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y : E n), IsConeImmersionAt p y → (∀ᶠ z in 𝓝 y, IsConeImmersionAt p z) ∧ (pullbackMetricMatrix p y).PosDef ∧
  IsLocalKahlerPrimitive (pullbackMetricMatrix p) (distancePotential p) y ∧ (∀ w, hermQuadForm (pullbackMetricMatrix p y) w = (fubiniStudyForm (p y) (fderiv ℂ p y w) (fderiv ℂ p y w)).re) ∧
  (∀ w, tangentProjection2 p Y y = w ↔ ∀ u, fubiniStudyForm (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0) ∧
  (ContDiffAt ℝ ∞ Y y → ContDiffAt ℝ ∞ (tangentProjection2 p Y) y) ∧ (AnalyticAt ℂ Y y →
    (∀ l, antiholomorphicPartial l (fun z => pairing2 (p z) (Y z) / pairing2 (p z) (p z)) y = ∑ j, tangentProjection2 p Y y j * pullbackMetricMatrix p y j l) ∧
      ((∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) → AnalyticAt ℂ (tangentProjection2 p Y) y)) ∧
  ∀ (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ), IsConeImmersionAt p' (τ y) → AnalyticAt ℂ τ y → AnalyticAt ℂ s y →
    (∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) → pullbackMetricMatrix p y = pull (fderiv ℝ τ y) (pullbackMetricMatrix p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → tangentProjection2 p' Y' (τ y) = fderiv ℝ τ y (tangentProjection2 p Y y))

def liftChartCompatibility : Prop := ∀ (n N d : ℕ) (J M : Type) [TopologicalSpace M] (G : J → ComplexPolynomial N) (ε : M → SquareMatrix N) (c c' : ComplexChart n M)
  (p p' : E n → E N) (x : M), (IsRegularProjectiveLiftAt G ε c p x → isProjectiveLiftAt ε c p x ∧ ∀ᶠ y in 𝓝 (c x), IsRegularProjectiveLiftAt G ε c p (c.symm y)) ∧
    (isProjectiveLiftAt ε c p x → isProjectiveLiftAt ε c' p' x → ((∀ j, (G j).IsHomogeneous d) → IsRegularProjectiveLiftAt G ε c' p' x → IsRegularProjectiveLiftAt G ε c p x) ∧
      AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ s : E n → ℂ, AnalyticAt ℂ s (c x) ∧
        ∀ᶠ y in 𝓝 (c x), s y ≠ 0 ∧ p' (c' (c.symm y)) = s y • p y)

def holomorphicImpliesAnalytic : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (f : E n → F) (y : E n), IsHolomorphicNear f y → AnalyticAt ℂ f y

def localGraphParamExists : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → ComplexPolynomial N),
  ProjectiveVarieties2.HolomorphicSmoothFamily n d a b U G → ∀ s ∈ U, ∀ x ∈ vanishingLocus2 (G s), ∃ (Ω : Set (E N)) (D : Set (E n)) (O : Set (E k)) (l : E N)
    (L : E N →L[ℂ] E n) (P : E n × E k → E N), IsAnalyticConeParam G Ω D O l L P ∧ x ∈ Ω ∧ s ∈ O ∧ O ⊆ U ∧ pairing2 l x = 1

def graphGivesCharts : Prop := ∀ (n N k d : ℕ) (J : Type) (G : E k → J → ComplexPolynomial N) Ω (D : Set (E n)) O l L P, IsAnalyticConeParam G Ω D O l L P →
  D.Nonempty → ∃ A : Set (SquareMatrix N), IsOpen A ∧ ∃ f : SquareMatrix N → E n, ContinuousOn f A ∧ ∀ t ∈ O, (∀ j, (G t j).IsHomogeneous d) →
    ∀ (M : Type) [TopologicalSpace M] (ε : M → SquareMatrix N), isProjectiveEmbedding (G t) ε → ∃ c : ComplexChart n M, c.target = D ∧ c.source = ε ⁻¹' A ∧
      ∀ x ∈ c.source, c x = f (ε x) ∧ ε x = projectorMatrix (P (c x, t)) ∧ IsRegularProjectiveLiftAt (G t) ε c (fun y => P (y, t)) x

def varietyModelExists : Prop := ∀ (n N k d a b : ℕ) (J : Type) [Fintype J] (U : Set (E k)) (G : E k → J → ComplexPolynomial N),
  ProjectiveVarieties2.HolomorphicSmoothFamily n d a b U G → ∀ s ∈ U, ∃ (Z : KahlerManifold n) (ε : Z.M → SquareMatrix N), IsProjectiveEmbedding d (G s) Z ε

def PotentialUniqueness : Prop := ∀ (n : ℕ) (Z : KahlerManifold n) (𝓦 : ComplexChart n Z.M → (E n → E n) → Z.M → Prop),
  (∀ c W x, 𝓦 c W x → IsHolomorphicChart c ∧ x ∈ c.source ∧ ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ 𝓦 c W (c.symm y)) →
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → IsHolomorphicNear (fun y => W' (c' (c.symm y)) - translateWitt c c' y (W y)) (c x)) →
    ∃ μ, ∀ c W x, 𝓦 c W x → IsLocalRepresentative μ c W x) ∧
  ((∀ c W c' W' x, 𝓦 c W x → 𝓦 c' W' x → W' (c' x) = translateWitt c c' (c x) (W (c x))) → ∀ μ μ',
    (∀ x, ∃ c W W', IsLocalRepresentative μ c W x ∧ IsLocalRepresentative μ' c W' x ∧ 𝓦 c (W - W') x) → IsGloballyDbarExact (μ - μ'))

def deformationClassProperties : Prop := (∀ (n N d : ℕ) (J : Type) (G ξ : J → ComplexPolynomial N) (Z : KahlerManifold n) (ε : Z.M → SquareMatrix N), IsProjectiveEmbedding d G Z ε →
    ((∀ j, (ξ j).IsHomogeneous d) → (∀ x, ∃ (c : ComplexChart n Z.M), ∃ p Y, Loc G ξ ε c p Y x) → ∃ μ, IsDeformationClass (n := n) d G ξ ε μ) ∧
    IsDeformationClass (n := n) d G 0 ε 0 ∧ ∀ μ, IsDeformationClass (n := n) d G ξ ε μ → IsLocallyDbarExact μ ∧ (∀ μ', IsDeformationClass d G ξ ε μ' → IsGloballyDbarExact (μ - μ')) ∧
      ∀ (a : ℂ) compositeMap μ', IsDeformationClass d G compositeMap ε μ' → IsDeformationClass d G (a • ξ + compositeMap) ε (a • μ + μ')) ∧
  forAllEmbeddedFamilies fun n N k d _ _ _ _ U G Z ε => ∀ t ∈ U, ∀ v, (∃ μ, IsDeformationClass (n := n) d (G t) (isVector_sum_elim d G t v) (ε t) μ) ∧
    ∀ (c : ComplexChart n (Z t).M) (P : E n × E k → E N) x, IsHolomorphicChart c → IsRegularProjectiveLiftAt (G t) (ε t) c (fun y => P (y, t)) x →
      AnalyticAt ℂ P (c x, t) → (∀ᶠ q in 𝓝 (c x, t), P q ∈ vanishingLocus2 (G q.2)) →
        Loc (G t) (isVector_sum_elim d G t v) (ε t) c (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) x

def parametricImplicitFunction : Prop := ∀ (n k : ℕ) (F : E n × E k × E n → E n) (y₀ : E n) (s : E k),
  (∀ᶠ q in 𝓝 (y₀, s, y₀), ContDiffAt ℝ ∞ F q ∧ DifferentiableAt ℂ (fun r => F (q.1, r)) q.2) → (∀ᶠ y in 𝓝 y₀, F (y, s, y) = 0) →
  Function.Injective (fderiv ℝ (fun y' => F (y₀, s, y')) y₀) → ∃ (D : Set (E n × E k)) (D' : Set (E n))
    (φ : E n × E k → E n), IsOpen D ∧ IsOpen D' ∧ (y₀, s) ∈ D ∧ φ (y₀, s) = y₀ ∧ ContDiffOn ℝ ∞ φ D ∧
      (∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧ 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D' ∧
        ∀ y' ∈ D', F (q.1, q.2, y') = 0 ↔ y' = φ q) ∧ Set.InjOn (fun q => (φ q, q.2)) D ∧
      𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))

def localMatchingStability : Prop := ∀ (X B : Type) [MetricSpace X] [TopologicalSpace B] (M : B → Set X) (R : X → X → Prop) (s : B),
  IsCompact (M s) → (∀ A, IsOpen A → M s ⊆ A → ∀ᶠ t in 𝓝 s, M t ⊆ A) →
  (∀ x₀ ∈ M s, (∃ A ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 x₀, ∃ A' ∈ 𝓝 x₀, ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z) →
  ∃ δ > (0 : ℝ), ∀ᶠ t in 𝓝 s, (∀ x ∈ M s, ∃! z, z ∈ M t ∧ dist x z < δ ∧ R x z) ∧
    ∀ z ∈ M t, ∃! x, x ∈ M s ∧ dist x z < δ ∧ R x z

structure FamilyTrivialization (G : E k → J → ComplexPolynomial N) (O : Set (E k)) (Z : E k → KahlerManifold n) (ε : ∀ t, (Z t).M → SquareMatrix N) (s : E k)
    (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (D : Set (E n × E k)) (c₀ : ComplexChart n (Z s).M) (c : ∀ t : O, ComplexChart n (Z t).M)
    (φ : E n × E k → E n) (P : E n × E k → E N) : Prop where
  isOpen : IsOpen D
  sub : D ⊆ c₀.target ×ˢ O
  baseHolomorphic : IsHolomorphicChart c₀
  holomorphic : ∀ t, IsHolomorphicChart (c t)
  smooth : ContDiffOn ℝ ∞ φ D
  holo : ∀ q ∈ D, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2
  det : ∀ q ∈ D, 0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det
  eq : ∀ (t : O) y, (y, t.1) ∈ D → c t (Φ t (c₀.symm y)) = φ (y, t) ∧
    IsRegularProjectiveLiftAt (G t) (ε t) (c t) (fun y' => P (y', t)) (Φ t (c₀.symm y)) ∧ IsRegularProjectiveLiftAt (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
    AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t.1), P q ∈ vanishingLocus2 (G q.2)) ∧ pairing2 (P (y, s)) (P (φ (y, t), t)) ≠ 0

def localTrivializationExists2 : Prop := forAllEmbeddedFamilies fun _ _ k _ _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), IsOpen O ∧ s ∈ O ∧ O ⊆ U ∧
  ∃ Φ, ∀ x, ∀ t ∈ O, ∃ D c₀ c φ P, FamilyTrivialization G O Z ε s Φ D c₀ c φ P ∧ x ∈ c₀.source ∧ (c₀ x, t) ∈ D

def EmbeddingRigidity : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → ComplexPolynomial N) (Z₀ Z : KahlerManifold n) (ε₀ : Z₀.M → SquareMatrix N) (ε : Z.M → SquareMatrix N)
  (Φ : Z₀.M ≃ₜ Z.M) (g : SquareMatrix N), IsProjectiveEmbedding d G₀ Z₀ ε₀ → IsProjectiveEmbedding d G Z ε → (∀ x, ∃ (c₀ : ComplexChart n Z₀.M) (c : ComplexChart n Z.M), ∃ p₀ p,
    IsHolomorphicChart c₀ ∧ IsHolomorphicChart c ∧ IsRegularProjectiveLiftAt G₀ ε₀ c₀ p₀ x ∧ IsRegularProjectiveLiftAt G ε c p (Φ x) ∧ pairing2 (g *ᵥ p₀ (c₀ x)) (p (c (Φ x))) ≠ 0 ∧
      ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ (c ∘ Φ ∘ c₀.symm) y) → PreservesKahlerClass Φ

def deformationClassMatchesFamily : Prop := forAllEmbeddedFamilies fun n _ k d _ _ _ _ U G Z ε => ∀ s ∈ U, ∃ O : Set (E k), s ∈ O ∧ O ⊆ U ∧
  ∃ Φ μ', IsHolomorphicFamily2 O Z (Z s) Φ μ' ∅ ∧ ∀ t ∈ O, ∀ v μ, IsDeformationClass (n := n) d (G t) (isVector_sum_elim d G t v) (ε t) μ → IsGloballyDbarExact (μ' t v - μ)

def linearChangeGivesIsometry : Prop := ∀ (n N d : ℕ) (J : Type) (G₀ G : J → ComplexPolynomial N) (Z₀ Z : KahlerManifold n) (ε₀ : Z₀.M → SquareMatrix N) (ε : Z.M → SquareMatrix N)
  (g : SquareMatrix N), IsProjectiveEmbedding d G₀ Z₀ ε₀ → IsProjectiveEmbedding d G Z ε → g.det ≠ 0 → (∀ x, x ∈ vanishingLocus2 G₀ ↔ g *ᵥ x ∈ vanishingLocus2 G) →
    ∃ Φ : Z₀.M ≃ₜ Z.M, PullbackChartsHolomorphic Φ ∧ PreservesKahlerClass Φ ∧ ∀ (c : ComplexChart n Z.M), (IsHolomorphicChart c ↔ IsHolomorphicChart (pullbackChart Φ c)) ∧
      ∀ p x, IsRegularProjectiveLiftAt G₀ ε₀ (pullbackChart Φ c) p x ↔ IsRegularProjectiveLiftAt G ε c (fun y => g *ᵥ p y) (Φ x)

def linearChangeTransportsDeformation : Prop := forAllEmbeddedFamilies fun n N k d a b J _ U G Z ε => ∀ (G' : E k → J → ComplexPolynomial N) (g : E k → SquareMatrix N) (t v : E k) (Z' : KahlerManifold n)
  (ε' : Z'.M → SquareMatrix N) μ μ', ProjectiveVarieties2.HolomorphicSmoothFamily n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
  (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ vanishingLocus2 (G' y) ↔ g y *ᵥ x ∈ vanishingLocus2 (G y)) → t ∈ U → IsProjectiveEmbedding d (G' t) Z' ε' →
  IsDeformationClass d (G t) (isVector_sum_elim d G t v) (ε t) μ → IsDeformationClass d (G' t) (isVector_sum_elim d G' t v) ε' μ' → ∃ (Φ : Z'.M ≃ₜ (Z t).M) (μ₀ : _),
    PullbackChartsHolomorphic Φ ∧ PreservesKahlerClass Φ ∧ (∀ x, ∃ c W, IsLocalRepresentative μ c W (Φ x) ∧ IsLocalRepresentative μ₀ (pullbackChart Φ c) W x) ∧ IsGloballyDbarExact (μ₀ - μ')

def tangentProjectionDerivative : Prop := ∀ (n N : ℕ) (p Y : E n → E N) (y u u' : E n), IsConeImmersionAt p y → AnalyticAt ℂ Y y →
  fubiniStudyForm (p y) (fderiv ℂ p y (complexLinearPart3 (fderiv ℝ (tangentProjection2 p Y) y) u)) (fderiv ℂ p y u') =
    fubiniStudyForm (p y) (Y y - fderiv ℂ p y (tangentProjection2 p Y y)) (fderiv ℂ (fun z => fderiv ℂ p z u') y u)

def deformationNormBound : Prop := ∀ n N d : ℕ, ∃ (B : ℝ) (e : ℕ), 0 ≤ B ∧ ∀ (J : Type) (G ξ : J → ComplexPolynomial N) (Z : KahlerManifold n) (ε : Z.M → SquareMatrix N) μ
  (R ρ : ℝ), IsProjectiveEmbedding d G Z ε → IsDeformationClass d G ξ ε μ → 1 ≤ R → 0 < ρ → (∀ j α, ‖(G j).coeff α‖ ≤ R ∧ ‖(ξ j).coeff α‖ ≤ 1) →
  (∀ x ∈ vanishingLocus2 G, ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), ρ ≤ ‖eval x (jacobianMinor G ι κ)‖) →
    ∀ x w, hermQuadForm (Z.g x) (complexLinearPart3 (μ x) w) ≤ (B * R ^ e / ρ ^ 2) ^ 2 * hermQuadForm (Z.g x) w

def nonvanishingVolumeFormExists : Prop := ∀ (n N d e : ℕ) (J : Type) (G : J → ComplexPolynomial N) (Z : KahlerManifold n) (ε : Z.M → SquareMatrix N) γ, IsProjectiveEmbedding d G Z ε →
  DeterminantChartData n 1 0 e (Ideal.span (Set.range G)) γ → ∃ Ω : Z.M → ℂ, IsLocallyHolomorphic (n := n) Ω ∧ ∀ x, Ω x ≠ 0

def DeformationLiftExistence : Prop := forAllEmbeddedFamilies fun n N _ d _ _ J _ U G Z ε => ∀ t ∈ U, ∀ (ξ : J → ComplexPolynomial N) μ (w : (Z t).M → E n)
  (f : (Z t).M → ℂ), IsDeformationClass d (G t) ξ (ε t) μ → (∀ c x, IsHolomorphicChart c → x ∈ c.source → IsLocalRepresentative μ c (chartVector w c) x ∧
    ContDiffAt ℝ ∞ (f ∘ c.symm) (c x) ∧ ∀ l, antiholomorphicPartial l (f ∘ c.symm) (c x) = ∑ j, chartVector w c (c x) j * chartMetric (Z t).g c (c x) j l) →
  ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, IsLocallyAnalyticOn (vanishingLocus2 (G t)) (Y i)) ∧ ∀ x ∈ vanishingLocus2 (G t),
    (∀ i (a : ℂ), a ≠ 0 → Y i (a • x) = a * Y i x) ∧ ∀ j, ∑ i, eval x (pderiv i (G t j)) * Y i x = eval x (ξ j)

def HasThetaRepresentation (n d : ℕ) (θ : MultiplicationOperatorModel N J) : Prop := ∃ (m : ℕ) (Γ : FormFiberModel n (Fin m → ℂ)) (Z : (J → ComplexPolynomial N) → KahlerManifold n)
  (ε : ∀ G, (Z G).M → SquareMatrix N) (K : ∀ G, SectionHilbertModel Γ (Z G)), ∀ G, (∃ (Z' : KahlerManifold n) (ε' : Z'.M → SquareMatrix N), IsProjectiveEmbedding d G Z' ε') →
    IsProjectiveEmbedding d G (Z G) (ε G) ∧ ∀ r, (K G).subspaceRank = r → ∃ (b : Fin r → Completion (K G).S)
      (ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] EllTwo), (K G).P.IsAdaptedBasis2 b ∧
        ∀ ξ μ, IsDeformationClass d G ξ (ε G) μ → θ G ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exists_bounded_bezout_coefficients (selfOpMatrix b ((K G).endoAction μ)))

def forAllLatticeTheta (q : ∀ (n N d : ℕ) (J : Type) [Fintype J] (coordSum : MultiplicationOperatorModel N J), Prop) : Prop :=
  ∀ (n N d : ℕ) (J : Type) [Fintype J] (θ : MultiplicationOperatorModel N J), HasThetaRepresentation n d θ → q n N d J θ

def ThetaRepresentationsExist : Prop := ∀ (n N d : ℕ) (J : Type), ∃ θ : MultiplicationOperatorModel N J, HasThetaRepresentation n d θ

def latticeThetaLocalPeriods : Prop := forAllLatticeTheta fun n _ d _ _ θ => ∀ (k a b : ℕ) (U : Set (E k)) G, ProjectiveVarieties2.HolomorphicSmoothFamily n d a b U G → ∀ s ∈ U,
  ∃ (r : ℕ) (O : Set (E k)) (θ' : E k → E k →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : _), s ∈ O ∧ FormMatrixRepresentation n r O θ' 𝓗 ∧
    ∀ t ∈ O, ∀ v w, ⟪directionalPairing d θ G t v, directionalPairing d θ G t w⟫_ℂ = (r : ℂ)⁻¹ * ⟪exists_bounded_bezout_coefficients (θ' t v), exists_bounded_bezout_coefficients (θ' t w)⟫_ℂ

def latticeThetaBounded : Prop := forAllLatticeTheta fun n _ d _ _ θ => ∀ a b, ∃ c, ProjectiveVarieties2.CurvedFormMetric n d a b c θ

def latticeThetaSatisfiesK : Prop := forAllLatticeTheta fun n _ d _ _ θ => KernelGivesVectorField n d 1 0 θ

structure ProjectiveDeformationReduction : Prop where
  twistOp : pullbackMetricFacts
  commutatorTerm2 : liftChartCompatibility
  modelExists2 : localGraphParamExists
  commutatorTerm : graphGivesCharts
  holomorphicCharts : holomorphicImpliesAnalytic → pullbackMetricFacts → liftChartCompatibility → localGraphParamExists → graphGivesCharts → varietyModelExists
  chartUnitDifference : holomorphicImpliesAnalytic → PotentialUniqueness
  cellDecomposition : pullbackMetricFacts → liftChartCompatibility → localGraphParamExists → graphGivesCharts → PotentialUniqueness → deformationClassProperties
  HolomorphicImplicitFunction : parametricImplicitFunction
  localMatchingHolds : localMatchingStability
  localTrivialization2 : pullbackMetricFacts → liftChartCompatibility → localGraphParamExists → graphGivesCharts → parametricImplicitFunction → localMatchingStability → localTrivializationExists2
  canonicalClassExists : pullbackMetricFacts → liftChartCompatibility → EmbeddingRigidity
  canonicalClass : pullbackMetricFacts → liftChartCompatibility → PotentialUniqueness → deformationClassProperties → localTrivializationExists2 → EmbeddingRigidity → deformationClassMatchesFamily
  embeddingTransfer : liftChartCompatibility → EmbeddingRigidity → linearChangeGivesIsometry
  ProjectiveTangentTransport : pullbackMetricFacts → liftChartCompatibility → localGraphParamExists → graphGivesCharts → PotentialUniqueness → deformationClassProperties → linearChangeGivesIsometry → linearChangeTransportsDeformation
  tangentDeriv : pullbackMetricFacts → tangentProjectionDerivative
  ProjectiveCurvatureBounds : pullbackMetricFacts → tangentProjectionDerivative → deformationNormBound
  DegreeOneCanonicalForm : liftChartCompatibility → nonvanishingVolumeFormExists
  analyticLiftExtension : holomorphicImpliesAnalytic → pullbackMetricFacts → liftChartCompatibility → localGraphParamExists → graphGivesCharts → DeformationLiftExistence
  modelsInput : FormModelsExist → ModelsExistWithFrame → DeformationMapLinearBound → deformationClassProperties → ThetaRepresentationsExist
  primeSelection : DeformationMapLinearBound → FamilyVariesHolomorphically → varietyModelExists → deformationClassProperties → deformationClassMatchesFamily → latticeThetaLocalPeriods
  GramCurvatureAssembly : DeformationMapLinearBound → DimensionInvariantUnderPullback → GeneratedSheafContinuity → GramDetCurvatureBound → varietyModelExists → deformationClassProperties → linearChangeTransportsDeformation → deformationNormBound → latticeThetaLocalPeriods → latticeThetaBounded
  Smoothness : KernelImpliesGloballyExact → pullbackMetricFacts → varietyModelExists → deformationClassProperties → nonvanishingVolumeFormExists → DeformationLiftExistence → latticeThetaSatisfiesK
  operatorModel2 : holomorphicImpliesAnalytic

theorem ProjectiveDeformationReduction.smooth_hypersurfaces_result (R : ProjectiveDeformationReduction) (ge : FormModelsExist) (hg : GeneratedSheafContinuity) (hInput49 : GramDetCurvatureBound) (om : ModelsExistWithFrame)
    (of : DeformationMapLinearBound) (hDimInvariant : DimensionInvariantUnderPullback) (hHolomorphicFamily : FamilyVariesHolomorphically) (hKernelExact : KernelImpliesGloballyExact) : ProjectiveVarieties2.ExistsInvariantFormMetric 1 0 := by
  intro N n d J _
  have hBase := R.operatorModel2
  have co := R.chartUnitDifference hBase
  have hMain := R.holomorphicCharts hBase R.twistOp R.commutatorTerm2 R.modelExists2 R.commutatorTerm
  have hModel := R.cellDecomposition R.twistOp R.commutatorTerm2 R.modelExists2 R.commutatorTerm co
  have cl := R.canonicalClassExists R.twistOp R.commutatorTerm2
  obtain ⟨θ, hθ⟩ := R.modelsInput ge om of hModel n N d J
  obtain ⟨c, hc⟩ := R.GramCurvatureAssembly of hDimInvariant hg hInput49 hMain hModel (R.ProjectiveTangentTransport R.twistOp R.commutatorTerm2 R.modelExists2 R.commutatorTerm co hModel (R.embeddingTransfer R.commutatorTerm2 cl)) (R.ProjectiveCurvatureBounds R.twistOp (R.tangentDeriv R.twistOp))
    (R.primeSelection of hHolomorphicFamily hMain hModel (R.canonicalClass R.twistOp R.commutatorTerm2 co hModel (R.localTrivialization2 R.twistOp R.commutatorTerm2 R.modelExists2 R.commutatorTerm R.HolomorphicImplicitFunction R.localMatchingHolds) cl)) n N d J θ hθ 1 0
  exact ⟨c, θ, hc, R.Smoothness hKernelExact R.twistOp hMain hModel (R.DegreeOneCanonicalForm R.commutatorTerm2) (R.analyticLiftExtension hBase R.twistOp R.commutatorTerm2 R.modelExists2 R.commutatorTerm) n N d J θ hθ⟩

end ProjectiveVarieties2.OperatorModel
