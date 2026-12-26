/- Reading edition
Packages a function field with Hecke-type automorphisms, local evaluation charts, étale
localizations and good-prime conditions, defining the chart algebras and finite covers
used in a reduction argument.
-/

import P.PureShimura.E.EtaleCoordinateFrameworkStatements
import P.PureShimura.D.DifferentialChartsAndFrameLifting
import P.PureShimura.G.GradedPowerSeriesFamilyData

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Matrix MvPolynomial NumberField Filter Topology PureShimura2.normProduct
open matrixSubring2 (isChartPlace IsCompatibleGauge EquivariantBasisChanges natSmulCancels)
open Subring (inclusion closure)

abbrev TriBits := IntermediateField ℚ ℂ
def Invariant2 (K : TriBits) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ K, σ a = a
def IsPositiveMultipleOfThree (M : ℕ) : Prop := 0 < M ∧ 3 ∣ M
def CombinedMaskIndex {D : Datum2} (C : D.ThetaFamilyData) (σ : ℂ ≃+* ℂ) (M : ℕ) : Prop := ∃ y y' u, C.GaloisCompatibleData σ y y' u ∧ sameValueAt M (u M) 1
structure CompatibleTransport (D : Datum2) (C : D.ThetaFamilyData) (s : GradedPairingData) (K : TriBits) where
  F : Type
  [kerFixedField : Field F]
  [alg : Algebra AlgNumbers F]
  L : Vec2 D.n ℝ → Subring F
  ev : ∀ y, L y →+* ℂ
  π : SquareMatrix D.n ℚ → F ≃ₐ[AlgNumbers] F
  k : ℕ
  ζ : SquareMatrix D.n ℚ → Fin (C.r 3) → F
  κ : 𝓞 K →+* F
  n : ℕ
  i : Fin n → Fin (C.r 3)
  U : Fin n → MvPolynomial (Fin (C.r 3)) (𝓞 K)
  S : Fin n → Subring F
  P : ∀ j, isChartPlace (S j) s.N s.m
  d : Fin n → Fin s.m → Derivation ℤ F F
  𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)
  E₀ : Matrix (Fin s.N) (Fin D.n) ℂ
  E : Fin n → Vec2 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ
  c : Fin n → Fin n → SquareMatrix D.n ℚ → SquareMatrix s.N F
attribute [instance] CompatibleTransport.kerFixedField CompatibleTransport.alg
namespace CompatibleTransport
variable {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} (W : CompatibleTransport D C s K)
def consistentBlockSum (y : Vec2 D.n ℝ) (a : W.F) (z : ℂ) : Prop := y ∈ D.X ∧ ∃ h : a ∈ W.L y, W.ev y ⟨a, h⟩ = z
def CoordinateFamily {S : Subring W.F} (y : Vec2 D.n ℝ) (ε : S →+* ℂ) : Prop := ∀ a : S, W.consistentBlockSum y a (ε a)
def f (i l : Fin (C.r 3)) : W.F := W.ζ 1 l / W.ζ 1 i
def logT (M : ℕ) : Subring W.F := ⨅ γ ∈ D.level2 M, RingHom.eqLocus (W.π (queryKey γ.1) : W.F →+* W.F) (.id _)
def Z (O : Subring ℂ) (i : Fin (C.r 3)) : Subring W.F := constantLift W.F O ⊔ closure (Set.range (W.f i))
def normalization4 (S : Subring W.F) : Subring W.F := (integralClosure S W.F).toSubring
def B (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) : Subring W.F := W.logT M ⊓ W.normalization4 (W.Z O i)
def h (i : Fin (C.r 3)) (j' : Fin W.n) (α : SquareMatrix D.n ℚ) : W.F := eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) (W.U j')
def pS (α : SquareMatrix D.n ℚ) (S : Subring W.F) : Subring W.F := S.map (W.π α : W.F →+* W.F)
def EtaleIdentityChart (O : Subring ℂ) (M : ℕ) : Prop := ∀ j, ∃ l : W.S j ⊔ constantLift W.F O ≤ W.S j ⊔ W.B O M (W.i j), (inclusion l).Etale ∧ (inclusion l).Finite
def HasBoundedDuplicationModel (σ : ℂ ≃+* ℂ) (M : ℕ) (u₀ : SquareMatrix D.n ℤ) (a a' : W.F) : Prop :=
  ∀ y y' u z, C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) u₀ → W.consistentBlockSum y a z → W.consistentBlockSum y' a' (σ z)
structure GroupAction2 (σ : ℂ ≃+* ℂ) (u₀ : ℕ → SquareMatrix D.n ℤ) (Ψ : W.F ≃+* W.F) : Prop where
  cs : ∀ c c' : AlgNumbers, c'.1 = σ c → Ψ (algebraMap _ _ c) = algebraMap _ _ c'
  fx : ∀ i l, Ψ (W.f i l) = W.f i l
  lv : ∀ M, IsPositiveMultipleOfThree M → ∀ a, (Ψ a ∈ W.logT M ↔ a ∈ W.logT M) ∧ (a ∈ W.logT M → W.HasBoundedDuplicationModel σ M (u₀ M) a (Ψ a))
  hk : ∀ d α β x x' u, IsBoundedIsogeny D D d α → IsBoundedIsogeny D D d β → C.GaloisCompatibleData σ x x' u → IsRationallyIntertwined u₀ u α β → ∀ i l, Ψ (W.ζ α l / W.ζ 1 i) = W.ζ β l / W.ζ 1 i
variable {l : ℕ} (H : Transfer4.WeightedLieData s.N l) (N : ℕ)
structure FieldOfDefinition : Prop where
  fin : FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K ∧ 0 < N ∧ ∀ (a : 𝓞 K) (c : AlgNumbers), c.1 = (a : K) → W.κ a = algebraMap _ _ c
  loc : ∀ y ∈ D.X, (∀ c : AlgNumbers, W.consistentBlockSum y (algebraMap _ _ c) c) ∧ ∀ a : W.L y, W.ev y a ≠ 0 → a.1⁻¹ ∈ W.L y
  den : ∀ A : Finset W.F, ∃ y ∈ D.X, ∀ a ∈ A, ∃ z, W.consistentBlockSum y a z ∧ (z = 0 → a = 0)
  pull : ∀ d α, IsBoundedIsogeny D D d α → ∀ y ∈ D.X, ∀ a z, W.consistentBlockSum y (W.π α a) z ↔ W.consistentBlockSum (translateWitt α y) a z
  val : ∀ d α, IsBoundedIsogeny D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.normalization4 (W.Z ⊤ i) ∧ ∀ y ∈ D.X, D.idx5 (ratMatrixToComplex α) y ≠ 0 ∧ (C.θ 3 y i ≠ 0 →
    W.consistentBlockSum y (W.ζ α l / W.ζ 1 i) (C.θ 3 (translateWitt α y) l / (D.idx5 (ratMatrixToComplex α) y ^ W.k * C.θ 3 y i)) ∧ W.consistentBlockSum y (W.f i l) (C.θ 3 y l / C.θ 3 y i))
  spliceComm : ∀ d α d' β, IsBoundedIsogeny D D d α → IsBoundedIsogeny D D d' β → (∀ i l, W.π α (W.ζ β l / W.ζ 1 i) = W.ζ (β * α) l / W.ζ α i) ∧
    ∀ γ ∈ D.level2 3, W.ζ (queryKey γ.1 * α) = W.ζ α
  grading_rep : ∀ a, ∃ M, IsPositiveMultipleOfThree M ∧ a ∈ W.logT M
  reg : ∀ y ∈ D.X, ∀ i, C.θ 3 y i ≠ 0 ↔ W.ζ 1 i ≠ 0 ∧ W.normalization4 (W.Z ⊤ i) ≤ W.L y
  periodPoints2 : ∀ M i (ε : W.B ⊤ M i →+* ℂ), IsPositiveMultipleOfThree M → (∀ a (c : AlgNumbers), a.1 = algebraMap _ _ c → ε a = c) → W.ζ 1 i ≠ 0 →
    (∃ T ∈ C.𝒯 3, ∀ l ∈ T, ∀ a, a.1 = W.f i l → ε a ≠ 0) → ∃ y, W.CoordinateFamily y ε
  sep : ∀ M i (ε : W.B ⊤ M i →+* ℂ) y y', IsPositiveMultipleOfThree M → W.ζ 1 i ≠ 0 → W.CoordinateFamily y ε → W.CoordinateFamily y' ε → ∃ γ ∈ D.level2 M, y' = act2 γ y
  free : ∀ γ ∈ D.level2 3, ∀ y ∈ D.X, act2 γ y = y → γ = 1
  norm2 : ∀ i, W.B ⊤ 3 i ≤ W.Z ⊤ i
  act : ∀ σ y y' u, Invariant2 K σ → C.GaloisCompatibleData σ y y' u → ∃ Ψ, W.GroupAction2 σ u Ψ
  levelSubgroupEtaleReduction_holds : ∀ M, IsPositiveMultipleOfThree M → W.EtaleIdentityChart ⊤ M
  gen : ∀ j, W.S j = closure (Set.range W.κ ∪ Set.range (W.f (W.i j)) ∪ {(N : W.F)⁻¹, (W.h (W.i j) j 1)⁻¹}) ∧ W.h (W.i j) j 1 ≠ 0 ∧
    (∃ e, (W.U j).IsHomogeneous e) ∧ ∃ T ∈ C.𝒯 3, X (W.i j) * ∏ l ∈ T, X l ∣ W.U j
  cast_val_of_dvd : ∀ T ∈ C.𝒯 3, ∀ i, W.ζ 1 i ≠ 0 → ∃ (a n : ℕ) (b : Fin W.n → _),
    (N : W.F) ^ a * (∏ l ∈ T, W.f i l) ^ n = ∑ j, eval₂ W.κ (W.f i) (b j * W.U j)
  exists_finite_valuation_conditions : ∀ M, IsPositiveMultipleOfThree M → ∀ a ∈ W.logT M, ∃ A : Finset AlgNumbers, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → CombinedMaskIndex C σ M ∧ W.HasBoundedDuplicationModel σ M 1 a a
  intervalProjection2 : ∀ j, IsEtaleCoordinates (W.P j).t ∧ (W.P j).withinBounds ∧ matrixSubring2.UniformResiduesBelowDepth s (W.S j) ∧ (∀ b a, ((W.P j).d b a).1 = W.d j b a) ∧
    ∀ κ' : 𝓞 K →+* W.S j, (∀ a, (κ' a).1 = W.κ a) → (eval₂Hom κ' (W.P j).t).Etale
  bounded_of_bounded_mul : ∀ j (p e : ℕ), p.Prime → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : W.S j →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (R : Type) (_ : CommRing R) (ι : W.S j →+* R) (g : SquareMatrix s.N R) (y : R →+* k),
      ι.Etale ∧ EquivariantBasisChanges (W.P j) W.𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
  fr : ∀ j y (ε : W.S j →+* ℂ), W.CoordinateFamily y ε → (∃ g, EquivariantBasisChanges (W.P j) W.𝒬 ε g) ∧ (∀ g, EquivariantBasisChanges (W.P j) W.𝒬 ε g → Frame s y (g * W.E j y) ∧
    ∃ k ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), g * W.E j y = k * W.E₀) ∧ ∀ γ ∈ D.level2 3, W.E j (PureShimura2.act2 γ y) * γ.1.map (Int.cast : ℤ → ℂ) = W.E j y
  arithmetic_action_preserves_curve : ∀ j y (ε₀ : W.S j →+* ℂ) w, W.CoordinateFamily y ε₀ → D.LocalModelGrowth w → w 0 = y → ∃ ε : ℂ → W.S j →+* ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), W.CoordinateFamily (w z) (ε z) ∧
    (∀ a, DifferentiableAt ℂ (ε · a) z) ∧ ∀ i k, HasDerivAt (fun z => W.E j (w z) i k)
      (((∑ b, deriv (ε · ((W.P j).t b)) z • ((W.P j).Γ b).map (ε z)) * W.E j (w z)) i k) z
  hk : ∀ j j' d α, IsBoundedIsogeny D D d α → (W.P j).IsTransition (W.S j).subtype (W.P j') ((W.π α : W.F →+* W.F).comp (W.S j').subtype) (W.d j) (W.c j j' α) ∧
    ∀ y ∈ D.X, W.S j ≤ W.L y → W.S j' ≤ W.L (translateWitt α y) → ∃ c₀ : SquareMatrix s.N ℂ, (∀ a b, W.consistentBlockSum y (W.c j j' α a b) (c₀ a b)) ∧
      W.E j' (translateWitt α y) * ratMatrixToComplex α = c₀ * W.E j y
def ZetaRatioIntegral (O : Subring ℂ) (d : ℕ) : Prop := W.EtaleIdentityChart O (3 * d ^ 2) ∧ ∀ α, IsBoundedIsogeny D D d α → ∀ i l, W.ζ α l / W.ζ 1 i ∈ W.normalization4 (W.Z O i)
def isogenyIntegralAway : Prop := ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ v : Place2 p, ∀ d ∈ coprimeLevelSet D.n p, W.ZetaRatioIntegral v.V.toSubring d
variable {p : ℕ} (v : Place2 p)
structure GoodPrimeData : Prop where
  pr : p.Prime ∧ ¬ p ∣ 3 * N ∧ fiberTranslationCentralizer p v.V ∧ ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V
  intervalProjection2 : ∀ M, IsPositiveMultipleOfThree M → M.Coprime p → W.EtaleIdentityChart v.V.toSubring M
  iso : ∀ d : ℕ, d.Coprime p → W.ZetaRatioIntegral v.V.toSubring d
  norm2 : ∀ i, W.B v.V.toSubring 3 i ≤ W.Z v.V.toSubring i
  rowSchedule : ∀ d α y, IsBoundedIsogeny D D d α → inSomeLocalChart v C y → inSomeLocalChart v C (translateWitt α y)
  zeta_statement : ∀ M i, IsPositiveMultipleOfThree M → ∀ b ∈ W.B v.V.toSubring M i, ∃ g, Control v C M i g ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → W.consistentBlockSum y b (g y)
  witnessRelation : ∀ M j g, IsPositiveMultipleOfThree M → M.Coprime p → Control v C M (W.i j) g → ∃ (n : ℕ) (a : Fin n → v.V) (b : Fin n → ↥(W.S j ⊔ W.B v.V.toSubring M (W.i j))),
    ∀ y ε, W.CoordinateFamily y ε → g y = ∑ l, a l * ε (b l)
  uniform_period_consequence2 : ∀ σ M, Support2 v.V σ → IsPositiveMultipleOfThree M → M.Coprime p → ∃ y y' u, C.GaloisCompatibleData σ y y' u ∧ sameValueAt M (u M) 1 ∧ ∀ Ψ, W.GroupAction2 σ u Ψ → ∀ i,
    ∀ b ∈ W.B v.V.toSubring M i, ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B v.V.toSubring M i
  off : ∀ [Fact p.Prime] σ d α β y y' u u', Invariant2 K σ → IsBoundedIsogeny D D d α → C.GaloisCompatibleData σ y y' u → C.GaloisCompatibleData σ (translateWitt α y) (translateWitt β y') u' → IsRationallyIntertwined u u' α β →
    PreservesIntegralityOnKernel v D α → PreservesIntegralityOnKernel v D β
  res : ∀ b ∈ v.V, ∃ c : AlgNumbers, v.V.valuation (b - c) < 1
def subringFilter (S : Subring W.F) (σ : ℂ ≃+* ℂ) : Prop := ∀ c : AlgNumbers, algebraMap _ _ c ∈ S → σ c = c
def PolynomialAction (O : Subring ℂ) (M : ℕ) (i : Fin (C.r 3)) (S : Subring W.F) : Prop := IsPositiveMultipleOfThree M ∧ S ≤ W.logT M ∧ ∃ h ∈ W.logT M, h ≠ 0 ∧
  h⁻¹ ∈ W.normalization4 (S ⊔ constantLift W.F O) ∧ ∀ a ∈ S, ∃ n, h ^ (n + 1) * a ∈ W.normalization4 (W.Z O i)
structure AdmissibleSubring (V : ValuationSubring ℂ) (M : ℕ) (j : Fin W.n) (S : Subring W.F) : Prop where
  le : W.S j ≤ S
  intervalProjection2 : (inclusion le).Etale
  full : W.B V.toSubring M (W.i j) ≤ S ⊔ constantLift W.F V.toSubring
  exists_finite_valuation_conditions : W.PolynomialAction V.toSubring M (W.i j) S
  preserves_pairing_of_additivity : ∀ σ, (W.subringFilter S σ → CombinedMaskIndex C σ M) ∧ (W.subringFilter S σ ∨ IsProductDecomp V σ → ∀ a ∈ S, W.HasBoundedDuplicationModel σ M 1 a a)
abbrev flattenMatrix {R : Type} [CommRing R] (x : R →+* v.V) : R →+* ℂ := v.V.subtype.comp x
structure GaussianFiltrationData (M : ℕ) (R : Type) [CommRing R] where
  j : Fin W.n
  S : Subring W.F
  hModLoc : W.AdmissibleSubring v.V M j S
  wittAdditionPullback : M.Coprime p
  lam : S →+* R
  g : SquareMatrix s.N R
  inducedMap : EtaleCoordsWithDomainQuotient p (lam.comp (inclusion hModLoc.le) ∘ (W.P j).t)
  iso : EquivariantBasisChanges (W.P j) W.𝒬 (lam.comp (inclusion hModLoc.le)) g
  pt : ∃ (x : R →+* v.V) (y : _), W.CoordinateFamily y ((flattenMatrix v x).comp lam)
variable {W v} {M M' : ℕ} {R R' : Type} [CommRing R] [CommRing R']
abbrev GaussianFiltrationData.φ (δ : W.GaussianFiltrationData v M R) : W.S δ.j →+* R := δ.lam.comp (inclusion δ.hModLoc.le)
abbrev GaussianFiltrationData.FieldInequalityAt (δ : W.GaussianFiltrationData v M R) (x : R →+* v.V) (y : Vec2 D.n ℝ) : Prop := W.CoordinateFamily y ((flattenMatrix v x).comp δ.lam)
def GaussianFiltrationData.IsTransition (δ : W.GaussianFiltrationData v M R) (δ' : W.GaussianFiltrationData v M' R') (α : SquareMatrix D.n ℚ) (η : R' →+* R) : Prop := (∃ d, IsBoundedIsogeny D D d α) ∧
  (∀ a : δ'.S, ∃ h : W.π α a ∈ δ.S, η (δ'.lam a) = δ.lam ⟨_, h⟩) ∧ ∀ a b, (W.c δ.j δ'.j α)⁻¹ a b ∈ δ.S ∧ W.c δ.j δ'.j α a b ∈ δ.S
def GaussianFiltrationData.Condition (δ : W.GaussianFiltrationData v M R) (δ' : W.GaussianFiltrationData v M' R') (η : R' →+* R) : Prop := ∃ e : δ'.j = δ.j, δ'.g.map η = δ.g ∧
  ∀ a : W.S δ'.j, η (δ'.φ a) = δ.φ ⟨a.1, e ▸ a.2⟩
variable [Fact p.Prime]
structure Has2 (a : GaussianRayAgreement v C s M) (δ : W.GaussianFiltrationData v M R) (ι : R →+* a.R) : Prop where
  cp : tailComplementSum p ι
  t : ∀ b, a.t b = ι (δ.φ ((W.P δ.j).t b)) ∧ natSmulCancels (W.P δ.j) (ι.comp δ.φ) (δ.g.map ι) (a.d b) (a.A b)
  on : ∀ x y E, a.On2 x y E ↔ δ.FieldInequalityAt (x.comp ι) y ∧ E = δ.g.map (flattenMatrix v (x.comp ι)) * W.E δ.j y
variable (W v)
def chartAlgebraFamily (M : ℕ) : Set (GaussianRayAgreement v C s M) := {a | ∃ (R : Type) (_ : CommRing R) (δ : W.GaussianFiltrationData v M R), ∃ ι, Has2 a δ ι}
structure IsEtaleChartWitness {N : ℕ} (a : GlobalChartModel C s K N) (j : Fin W.n) (φ : W.S j →+* a.R) (g : SquareMatrix s.N a.R) : Prop where
  intervalProjection2 : φ.Etale ∧ EquivariantBasisChanges (W.P j) W.𝒬 φ g
  t : ∀ b, a.t b = φ ((W.P j).t b) ∧ natSmulCancels (W.P j) φ g (a.d b) (a.A b)
  on : ∀ x y E, a.On2 x y E ↔ W.CoordinateFamily y (RingHom.comp x φ) ∧ E = g.map x * W.E j y
def isFiniteChartCover (𝒢 : Set (GlobalChartModel C s K N)) : Prop := 𝒢.Finite ∧ (∀ a ∈ 𝒢, ∃ j φ g, W.IsEtaleChartWitness a j φ g) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k]
  (x : W.S j →+* k), ∃ a ∈ 𝒢, ∃ φ g, ∃ y : a.R →+* k, W.IsEtaleChartWitness a j φ g ∧ y.comp φ = x
def decompositionFixedSubring : Subring ℂ := ⨅ σ, ⨅ _ : IsProductDecomp v.V σ, RingHom.eqLocus (σ : ℂ →+* ℂ) (.id _)
def GaloisCompatibleValues (j : Fin W.n) (𝓗 : Set (SquareMatrix D.n ℚ)) (q : 𝓗 → W.F) : Prop := ∀ β, q β ∈ W.normalization4 (W.S j ⊔ constantLift W.F ⊤) ∧ ∀ σ y y' u u' β' z, IsProductDecomp v.V σ →
  C.GaloisCompatibleData σ y y' u → C.GaloisCompatibleData σ (translateWitt β.1 y) (translateWitt β'.1 y') u' → IsRationallyIntertwined u u' β.1 β'.1 → W.consistentBlockSum y (q β) z → W.consistentBlockSum y' (q β') (σ z)
def shareChannel {T : MatrixGroup.AuxiliaryBounds} (o : MatrixGroup.TorsionExponents T D) (m : T.termModel) (e : Fin (C.r 3) → m.κ) : Prop := ∀ y (τ : T.R →ₐ[MatrixGroup.AlgNumbers] ModPFrobenius.productCoeff T ℂ),
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev y f) → ∃ τ' : W.L (o.pr y) →+* ModPFrobenius.productCoeff T ℂ, (∀ a, MvPowerSeries.constantCoeff (τ' a) =
    W.ev _ a) ∧ ∀ i, C.θ 3 (o.pr y) i ≠ 0 → T.ev y (m.z (e i)) ≠ 0 ∧ ∀ β l a, a.1 = W.ζ (o.mat β) l / W.ζ 1 i →
      τ' a * τ (m.z (e i)) = τ (T.ρ β⁻¹ (m.z (e l)))
end CompatibleTransport

end PureShimura2.extendLie
