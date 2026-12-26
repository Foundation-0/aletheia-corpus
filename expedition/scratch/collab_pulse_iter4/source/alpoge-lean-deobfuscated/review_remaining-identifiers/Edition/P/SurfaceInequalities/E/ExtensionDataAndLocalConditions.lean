/- Reading edition
Defines extension data over function fields with adapted derivation pairs, basis
compatibility, nefness, canonical generation, coordinate vectors, log form spans,
determinant drop bounds and depth conditions.
-/

import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces
import P.SurfaceInequalities.U.UniformFrameSplitSlopeBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

abbrev SubFamily (F : Type) (ρ : ℕ) : Type := (Fin ρ → F) × F

variable (F) in
def up (e : Fin ρ → Ω) : SubFamily F ρ := (fun j => algebraMap Ω F (e j), 0)

def contractPair (κ : Fin ρ → Ω) (g : SubFamily F ρ) : F × F := (∑ j, κ j • g.1 j, g.2)

def logDerivativePair (a a' : F → F) (f : F) : F × F := (a f / f, a' f / f)

def LocalSpanPresentation (E P : Set (Fin ρ → Ω)) (G : Set (SubFamily F ρ)) (V : ValuationSubring F) (u x σ : F) : Prop :=
  ∃ p ∈ E, (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ ∃ w,
    Submodule.span V G = .span V ((fun e => u • up F e) '' E ∪ {(u / x) • up F p, (w, σ)})

section Base

variable {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]

def flagDegreeIncrement (ν : NormalizedPlace L t → V → ℝ≥0) (ε : Fin r → V) (i : Fin r) : ℝ :=
  avgLogCovolume ν (.span Ω (ε '' {j | j ≤ i})) - avgLogCovolume ν (.span Ω (ε '' {j | j < i}))

variable (ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0)

def boundedByFiniteCentres (κ : Fin r → Ω) : Prop :=
  ∃ Z : Finset L, ∀ b, ∃ c ∈ Z, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def IsLowerTriangularAdaptation (ε : Matrix (Fin r) (Fin r) Ω) (m : NormalizedPlace L t → Matrix (Fin r) (Fin r) Ω) : Prop :=
  ∀ b, (∀ i j, i < j → m b i j = 0) ∧ IsOrthonormal2 b.1 (ν b) (m b * ε)

def matrixNormDrop (Ξ : Matrix (Fin ρ) (Fin r) Ω) (b : NormalizedPlace L t) : ℝ :=
  drop (ν b) (ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω))

end Base

def IsMinimalModuloInitialRows {t : Ω} (ν : NormalizedPlace L t → (Fin (r + 1) → Ω) → ℝ≥0) (P : Finset (Fin (r + 1) → Ω)) (a : Ω)
    (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) : Prop := ∀ b, b.1 a ≠ 1 → ∀ p ∈ P,
  ∀ v ∈ Submodule.span Ω (Set.range fun i : Fin r => ε i.castSucc), ν b p ≤ ν b (p + v)

section Auxiliary60

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
structure DerivationPair (t : Ω) (x : K) (A A' : Derivation ℤ K K) : Prop where
  const : ∀ c : L, A (mapConstant Ω c) = 0
  scaledDerivation : A (algebraMap Ω K t) = 1
  vert : ∀ c, A' (algebraMap Ω K c) = 0
  one : A' x = 1

structure LogarithmicGeneratorData {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : NormalizedPlace L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G : Finset (SubFamily K r)) (D baseVec2 orthVec : RationalDivisor K) : Prop where
  degreeSub : HasGaloisOrthonormalBasis ν (⊤ : Submodule Ω (Fin r → Ω))
  shape : ∀ b V, IsUnitBounded b.1 V → ∃ u θ x, RepresentsDivisorValuation D V u ∧ RepresentsDivisorValuation baseVec2 V θ ∧ RepresentsDivisorValuation (-orthVec) V x ∧ x ∈ V ∧
    LocalSpanPresentation {v | ν b v ≤ 1} P G V u x (u * θ * x)
  flat : AlmostEverywhereOnPlaces fun b : NormalizedPlace L t => ∀ V, IsUnitBounded b.1 V → RepresentsDivisorValuation orthVec V 1
  log : ∃ Ψ : Finset K, ∀ V, Over L Ω V → ∀ u, RepresentsDivisorValuation D V u → ∀ g ∈ G,
    contractPair κ g ∈ Submodule.span V ((fun f => u • logDerivativePair A A' f) '' Ψ)

def basisExtendsRows (ε : Matrix (Fin r) (Fin r) Ω) (e : Basis (Fin (r + 1)) K (SubFamily K r)) : Prop :=
  (∀ i, e i.castSucc = up K (ε i)) ∧ e (Fin.last r) = (0, 1)

variable (L Ω) in
def isNef (B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) (H : RationalDivisor K) : Prop := ∀ E, Vojta L Ω E → 0 ≤ B H E

variable (L) in
structure IntersectionFormConditions (t : Ω) (B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ) (D baseVec2 orthVec : RationalDivisor K) (z : ℝ) : Prop where
  hFormD2 : isNef L Ω B D
  hFormTensor : isNef L Ω B baseVec2
  hFiberIsotropic : B (eval2 K t) (eval2 K t) = 0
  fL : 0 < B (eval2 K t) baseVec2
  riemannRochSpace2 : 0 ≤ B baseVec2 baseVec2
  hFiberOrth : B (eval2 K t) orthVec = 0
  hOrthD : B D orthVec = 0
  hBaseOrth : B baseVec2 orthVec = 0
  hSelfPairingGe : -z ≤ B orthVec orthVec

end Auxiliary60

variable (Ω F ρ r) in
structure Ext where
  X : Frame Ω F
  a : Derivation ℤ F F
  h : Fin ρ → F
  κ : Fin ρ → Ω
  Ξ : Matrix (Fin r) (Fin ρ) Ω
  l : Finset F
  k : ℕ

variable (Ω F ρ) in
structure GeneratorDatum where
  g : SubFamily F ρ
  s : F
  e : Fin ρ → Ω
  c : Ω
  φ : F

def GeneratorDatum.scale15 (c : Ω) (i : GeneratorDatum Ω F ρ) : GeneratorDatum Ω F ρ := ⟨c • i.g, c • i.s, c • i.e, c * i.c, i.φ⟩

def GeneratorDatum.mapEmbedding2 (j : SemilinearFieldIso Ω F F) (i : GeneratorDatum Ω F ρ) : GeneratorDatum Ω F ρ :=
  ⟨(j.σ ∘ i.g.1, j.σ i.g.2), j.σ i.s, j.τ ∘ i.e, j.τ i.c, j.σ i.φ⟩

def GeneratorDatum.changeBasis (m : Matrix (Fin ρ) (Fin ρ) Ω) (i : GeneratorDatum Ω F ρ) : GeneratorDatum Ω F ρ :=
  ⟨(i.g.1 ᵥ* m.map (algebraMap Ω F), i.g.2), i.s, i.e ᵥ* m, i.c, i.φ⟩

variable (L) in
def IsDerivationDivisor (t : Ω) (X : Frame Ω F) (l : Finset F) (k : ℕ) : Prop := ∀ b : NormalizedPlace L t,
  (∀ q ∈ l, q ∈ X.R 3 0 ∧ gaussSupNorm X 3 b.1 q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ X.R 3 0, gaussSupNorm X 3 b.1 v ≤ max 1 (b.1 t) ^ k →
    ∃ c : F → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ l, c q • q

def weightedDivisorSum (X : Frame Ω F) (μ : Place5 Ω F → ℝ) (n : ℤ) (q : F) : ℝ := (principalDivisor Ω q + n • X.K).sum fun y k => k * μ y

namespace Ext

variable (E : Ext Ω F ρ r)

def localCorrection2 (V : ValuationSubring F) (j : Fin ρ) : F := if E.X.x ∈ V then 0 else E.h j

def changeBasis (m : Matrix (Fin ρ) (Fin ρ) Ω) : Ext Ω F ρ r :=
  { E with h := E.h ᵥ* m⁻¹.map (algebraMap Ω F), κ := m *ᵥ E.κ, Ξ := E.Ξ * mᵀ }

variable (L) in
structure Is (t : Ω) (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) : Prop where
  span : Submodule.span Ω (Set.range η) = E.X.R 2 0
  ind : LinearIndependent Ω η
  dual : ∀ i j, ∑ᶠ y : Place5 Ω F, E.X.residue4 y (E.localCorrection2 y.R i * η j) = if i = j then 1 else 0
  lift : ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ ExtendsDerivation d E.a
  pair : ∀ j, E.κ j = derivationResidueSum E.X E.a (η j)
  reg : ∀ y : Place5 Ω F, y.OrderAtLeast3 (E.X.K y) (E.a y.uniformizer5 / E.X.D y.uniformizer5 - ∑ j, E.κ j • E.localCorrection2 y.R j)
  forms2 : ∀ a j, E.Ξ a j = ξ a (η j)
  can : IsDerivationDivisor L t E.X E.l E.k

variable (L) in
structure PreservesExtension (t : Ω) (j : SemilinearFieldIso Ω F F) : Prop where
  const : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c
  base : j.τ t = t
  x : j.σ E.X.x = E.X.x
  a : ∀ f, E.a (j.σ f) = j.σ (E.a f)
  h : ∀ i, j.σ (E.h i) = E.h i
  κ : ∀ i, j.τ (E.κ i) = E.κ i
  Ξ : ∀ a i, j.τ (E.Ξ a i) = E.Ξ a i
  l : ∀ q ∈ E.l, j.σ q = q

end Ext

section Good

variable (t : Ω) (E : Ext Ω F ρ r) (n : ℕ) (b : Valuation Ω ℝ≥0) (d : Finset (GeneratorDatum Ω F ρ))

def auxiliaryImage : Finset (SubFamily F ρ) := d.image GeneratorDatum.g

def hNegS : Finset (Fin ρ → Ω) := d.image GeneratorDatum.e

def supScalarValuation (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.s

def supSecondValuation (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.g.2

def baseValuationPower (V : ValuationSubring F) : V.ValueGroup := max 1 (V.valuation (algebraMap Ω F t)) ^ E.k

def coefficientLattice : Set (Fin ρ → Ω) := {v | ∀ i ∈ d, i.c • v ∈ Submodule.span b.integer (hNegS d : Set (Fin ρ → Ω))}

structure PreservesConstantsAndValuation : Prop where
  base : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (hNegS d : Set (Fin ρ → Ω)) = ⊤
  sec : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → supScalarValuation d V ^ 3 = E.l.sup V.valuation ^ n ∧
    supSecondValuation d V ^ 3 = E.l.sup V.valuation ^ (n + 1) ∧ ∀ i ∈ d, ∀ j, V.valuation (i.g.1 j - i.g.2 * E.localCorrection2 V j) ≤ supScalarValuation d V

def LocalSpanValuationCondition (V : ValuationSubring F) : Prop := ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧ V.valuation u = supScalarValuation d V ∧ x ∈ V ∧
  LocalSpanPresentation (coefficientLattice b d) (hNegS d) (auxiliaryImage d) V u x σ ∧
    V.valuation σ ^ 3 * baseValuationPower t E V = V.valuation (x * u) ^ 3 * E.l.sup V.valuation

def logFormSpanCondition (V : ValuationSubring F) : Prop :=
  ∀ i ∈ d, contractPair E.κ i.g ∈ Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • logDerivativePair E.a E.X.D i''.φ}

variable (L) in
structure AdmissibleLocalExtensionData : Prop where
  adm : PreservesConstantsAndValuation E n d
  span5 : ∀ V, IsUnitBounded b V → LocalSpanValuationCondition t E b d V
  log : ∀ V, IsUnitBounded b V → logFormSpanCondition E d V
  hPreserved3 : ∃ c : L, ∀ v ∈ coefficientLattice b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def determinantDropBound (z y : ℝ) : Prop := ∃ m m' : Matrix (Fin ρ) (Fin ρ) Ω,
  (∀ v ∈ coefficientLattice b d, v ∈ Submodule.span b.integer (Set.range m)) ∧
  (∀ j, m' j ∈ coefficientLattice b d ∧ ∀ a, b ((E.Ξ *ᵥ m' j) a) ≤ 1) ∧ m'.det ≠ 0 ∧
    (2 * genus2 Ω F - 2) * (size2 (b m'.det) - size2 (b m.det)) + 3 * z ≤ y

def depthCondition (μ : Place5 Ω F → ℝ) : Prop := ∀ (y : Place5 Ω F) (V : ValuationSubring F),
  (∀ f, f ∈ V ↔ y.OrderAtLeast3 0 f ∧ b (y.val f) ≤ 1) → ∃ c : Ω, c ≠ 0 ∧ size2 (b c) ≤ μ y ∧
    (V.valuation (algebraMap Ω F c) * supScalarValuation d V) ^ 3 * E.l.sup V.valuation ≤ supSecondValuation d V ^ 3 * baseValuationPower t E V

structure Count2 (μ : Place5 Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ) : Prop where
  published_result : ∀ V ∈ 𝒱, IsUnitBounded b V
  depth : depthCondition t E b d μ
  top : ∀ q ∈ E.X.R (n + 1) 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = supSecondValuation d V) → weightedDivisorSum E.X μ (n + 1) q ≤ z
  twist : ∀ q ∈ E.X.R n 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = supScalarValuation d V) → weightedDivisorSum E.X μ n q ≤ 0
  can : ∀ q ∈ E.X.R 3 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = E.l.sup V.valuation) → weightedDivisorSum E.X μ 3 q ≤ 0

variable (L) in
def Good (y : ℝ) : Prop := AdmissibleLocalExtensionData L t E n b d ∧ ∃ z μ 𝒱, determinantDropBound E b d z y ∧ Count2 t E n b d μ 𝒱 z

def IsBoundedByFamily (i : GeneratorDatum Ω F ρ) : Prop :=
  (∀ V, IsUnitBounded b V → i.g ∈ unitSubmodule (auxiliaryImage d) V ∧ V.valuation i.s ≤ supScalarValuation d V) ∧
    i.e ∈ Submodule.span b.integer (hNegS d : Set (Fin ρ → Ω)) ∧ b i.c ≤ d.sup fun i' => b i'.c

end Good

section Model

variable {S : NodalConfiguration L} (E : Ext Ω F ρ r) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : GaussianRayAgreement Ω F S) (P : Finset S.ComponentPlace)

def localDropBound (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * genus2 Ω F - 2) * drop (spanGauge b (splitQuadraticSections X b M P))
  (spanGauge b (splitQuadraticSections X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.branchLength β

def selectedParameter (β : S.ComponentPlace) : F := if β ∈ P ∨ S.other4 β ∈ P then M.par β else 1

structure CanonicalGeneratorDegreeBounds (n : ℕ) (G : S.ComponentPlace → F) : Prop where
  coneGenerators : CompatibleLocalGenerators M G
  poleDivisor : negativeWeightDivisor M G = n • X.K
  deg : ∀ i, S.d i + S.val i + 2 < componentDegree M G i

structure AdaptedQuadraticBasis (η : Fin ρ → F) (w : Fin ρ → Ω) (io : S.ComponentPlace → Fin ρ) : Prop where
  on : IsOrthonormal2 b (gaussSupNorm X 2 b) fun j => (w j)⁻¹ • η j
  ball : IsOrthonormal2 b (spanGauge b (splitQuadraticSections X b M P)) η
  edge : ∀ β ∈ P, S.other4 β ∉ P
  other4 : ∀ β, io (S.other4 β) = io β
  inj : Set.InjOn io P
  width : ∀ β ∈ P, M.par β * M.par (S.other4 β) = algebraMap Ω F (w (io β))
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → w j = 1
  value : ∀ β ∈ P, ∀ j, ∃ a ∈ M.CoordPolynomial β, ∃ a' ∈ M.CoordPolynomial β,
    (w j)⁻¹ • η j * M.gen X β ^ 2 - (if j = io β then 1 else 0) = M.par β * a + M.par (S.other4 β) * a'

structure CompatibleLocalApproximations (io : S.ComponentPlace → Fin ρ) (f : Fin ρ → F) (lam : S.ComponentPlace → Fin ρ → F) : Prop where
  reg : ∀ β y, M.Over y β → ∀ j, y.OrderAtLeast3 0 ((E.localCorrection2 y.R j - lam β j) / M.gen E.X β)
  controlled_approx_of_same_point : ∀ β j, M.v β.1 ((lam β j - f j) / M.gen E.X β) ≤ 1
  lam_reflect : ∀ β j, lam (S.other4 β) j = lam β j +
    if (β ∈ P ∨ S.other4 β ∈ P) ∧ j = io β then M.gen E.X β / (M.par β * M.par (S.other4 β)) else 0

def branchGenerator (lam : S.ComponentPlace → Fin ρ → F) (β : S.ComponentPlace) : SubFamily F ρ := (selectedParameter M P β / M.gen X β) • (lam β, 1)

def HasBranchExpansion (lam : S.ComponentPlace → Fin ρ → F) (G : S.ComponentPlace → F) (β : S.ComponentPlace) (g : SubFamily F ρ) (a a' : F) : Prop :=
  ∃ o : Fin ρ → F, (∀ j, o j ∈ M.CoordPolynomial β) ∧ g = G β • ((o, 0) + a • branchGenerator X M P lam β + a' • branchGenerator X M P lam (S.other4 β))

structure IntegralDerivationLift (τ : Ω) (lam : S.ComponentPlace → Fin ρ → F) : Prop where
  base : ∀ j, b (τ * E.κ j) ≤ 1
  lift : ∀ β, τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β ∈ M.CoordPolynomial β
  keep : ∀ β, ∀ o ∈ M.CoordPolynomial β, τ • (E.a o - E.a (M.par β) / E.X.D (M.par β) * E.X.D o) ∈ M.CoordPolynomial β

structure LocalGeneratorSystem (τ : Ω) (lam : S.ComponentPlace → Fin ρ → F) (G : S.ComponentPlace → F) (d : Finset (GeneratorDatum Ω F ρ)) : Prop where
  normalizedCoords : (∀ i ∈ d, i.c = 1) ∧ (hNegS d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)
  size : ∀ β (V : ValuationSubring F), (∀ a ∈ M.CoordPolynomial β, a ∈ V) → supScalarValuation d V = V.valuation (G β)
  span : ∀ β (V : ValuationSubring F), (∀ a ∈ M.CoordPolynomial β, a ∈ V) → unitSubmodule (auxiliaryImage d) V = .span V ((G β • ·) ''
    (Set.range (fun j => (Pi.single j 1, 0)) ∪ {branchGenerator X M P lam β, branchGenerator X M P lam (S.other4 β)}))
  base : ∃ i ∈ d, i.φ = algebraMap Ω F τ
  node : ∀ β ∈ S.nodeSupport2, ∃ i ∈ d, i.φ = M.par β
  smooth : ∀ β ∉ S.nodeSupport2, ∃ i ∈ d, i.φ ∈ M.CoordPolynomial β ∧ X.D i.φ ≠ 0 ∧ M.gen X β * X.D i.φ ∈ M.CoordPolynomial β ∧
    (M.gen X β * X.D i.φ)⁻¹ ∈ M.CoordPolynomial β

end Model

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
