/- Reading edition
Defines quasi-periodic differential fields, coordinate systems and jet rows, and states
their algebraicity at special points, vanishing criteria and equivariant frame
comparisons, assembled into the transformed growth statement.
-/

import P.PureShimura.D.DifferentialChartsAndFrameLifting

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2
open Matrix MvPolynomial Filter Topology Complex
open MatrixGroup (AuxiliaryBounds TorsionExponents Is AlgNumbers)
open normProduct (GradedPairingData Frame ratMatrixToComplex)
open scaleFactor5 (LocalAlgebraicChart isChartAnalyticAt)

structure DifferentialFieldModel {D : Datum2} (K : LocalAlgebraicChart D) where
  M : Type
  [kerFixedField : Field M]
  [alg : Algebra ℂ M]
  O : Vec2 D.n ℝ → Subalgebra ℂ M
  val : Vec2 D.n ℝ → M → ℂ
  ξ : Vec2 D.n ℂ →ₗ[ℂ] Derivation ℂ M M
  v : Fin K.N → M
  monoElt : ∀ x z a, ξ x (ξ z a) - ξ z (ξ x a) = -ξ (ad D.L ℂ x *ᵥ z) a
  ch : ∀ x a, ξ x a = ∑ p, ξ x (v p) * ξ (K.Bᵀ p) a
  periodVariable : ∀ x, let Z := ad D.L M (K.B.map (algebraMap ℂ M) *ᵥ v)
    (fun p => ξ x (v p)) = K.A.map (algebraMap ℂ M) *ᵥ ((1 - Z + (2 : M)⁻¹ • Z ^ 2) *ᵥ (algebraMap ℂ M ∘ x))
  hom : ∀ y ∈ D.X, (∃ ε : O y →ₐ[ℂ] ℂ, ∀ a, ε a = val y a) ∧ (∀ p, v p ∈ O y ∧ val y (v p) = K.cd y p) ∧
    (∀ a, ∃ b ∈ O y, b ≠ 0 ∧ b * a ∈ O y) ∧ ∀ a ∈ O y, (val y a ≠ 0 → a⁻¹ ∈ O y) ∧ (∀ x, ξ x a ∈ O y) ∧
      (∀ᶠ x in 𝓝[D.X] y, a ∈ O x) ∧ isChartAnalyticAt D (val · a) y ∧ ((val · a) =ᶠ[𝓝[D.X] y] 0 → a = 0) ∧
      ∀ w, fderiv ℂ (fun u => val (K.pt u) a) (K.cd y) w = val y (ξ (K.B *ᵥ w) a)
  pull : ∀ g, EntrywiseAnalyticAt.hasFamilySizeWithAdvice D g → ∃ π : M ≃ₐ[ℂ] M, ∀ a, (∀ x, ξ x (π a) = π (ξ (g.map ofReal *ᵥ x) a)) ∧
    ∀ y ∈ D.X, (π a ∈ O y ↔ a ∈ O (g *ᵥ y)) ∧ (π a ∈ O y → val y (π a) = val (g *ᵥ y) a)
  denominator_mul_inv_height_pow_le : ∀ f ∈ D.polynomialGrowthFunctions, ∀ g ∈ D.polynomialGrowthFunctions, ∃ a, ∀ y ∈ D.X, g y ≠ 0 → a ∈ O y ∧ val y a * g y = f y
  exists_ratio_of_level_invariant : ∀ N k, 0 < N → 3 ∣ N → 0 < k → ∀ y ∈ D.X, ∀ a ∈ O y,
    (∀ γ ∈ D.level2 N, ∀ x ∈ D.X, a ∈ O x → a ∈ O (act2 γ x) → val (act2 γ x) a = val x a) → ∃ j f g, D.IsAutomorphicForm N (k * j) f ∧
      D.IsAutomorphicForm N (k * j) g ∧ g y ≠ 0 ∧ ∀ x ∈ D.X, a ∈ O x → val x a * g x = f x
attribute [instance] DifferentialFieldModel.kerFixedField DifferentialFieldModel.alg
def stripRegion (D : Datum2) (x : Vec2 D.n ℂ) : Prop := ∀ y ∈ D.X, D.complexAdjoint y *ᵥ x = 0
section
variable {D : Datum2} {K : LocalAlgebraicChart D} (μ : DifferentialFieldModel K) {n N : ℕ}
def DifferentialFieldModel.IsPullback2 (g : SquareMatrix D.n ℚ) (π : μ.M ≃ₐ[ℂ] μ.M) : Prop := ∀ a, (∀ x, μ.ξ x (π a) = π (μ.ξ (ratMatrixToComplex g *ᵥ x) a)) ∧
  ∀ y ∈ D.X, (π a ∈ μ.O y ↔ a ∈ μ.O (realMatrix g *ᵥ y)) ∧ (π a ∈ μ.O y → μ.val y (π a) = μ.val (realMatrix g *ᵥ y) a)
variable (n) in
structure FiniteCoords where
  t : Fin n → μ.M
  δ : Fin n → Derivation ℂ μ.M μ.M
  dt : ∀ i j, δ i (t j) = if i = j then 1 else 0
  ch : ∀ x a, μ.ξ x a = ∑ b, μ.ξ x (t b) * δ b a
  sp : ∀ b a, δ b a = ∑ p, δ b (μ.v p) * μ.ξ (K.Bᵀ p) a
variable {μ} (c : FiniteCoords μ n)
def FiniteCoords.weightedSimplex (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ b, c.t b ∈ μ.O y ∧ ∀ a ∈ μ.O y, c.δ b a ∈ μ.O y
def FiniteCoords.row (w : List (Fin n)) (b : Fin n) : Vec2 D.n μ.M := fun k => w.foldr (c.δ · ·) (μ.ξ (Pi.single k 1) (c.t b))
def FiniteCoords.AnnihilatesRows (y : Vec2 D.n ℝ) (k : ℕ) (x : Vec2 D.n ℂ) : Prop := ∀ w b, w.length ≤ k → (μ.val y ∘ c.row w b) ⬝ᵥ x = 0
structure Real {A : Type} [CommRing A] (P : isChartPlace A N n) (φ : A →+* μ.M) (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) : Prop where
  co : ∀ b, φ (P.t b) = c.t b ∧ (∀ a, φ (P.d b a) = c.δ b (φ a)) ∧ (φ ∘ P.l b) ᵥ* 𝓔 = c.row [] b ∧
    𝓔.map (c.δ b) = (P.Γ b).map φ * 𝓔
  lie : 𝓔.rank = N ∧ ∀ x, 𝓔 * ad D.L μ.M x = P.ad φ (𝓔 *ᵥ x) * 𝓔
def EquationsCompatible {A : Type} [CommRing A] (τ : MvPolynomial (Fin N) ℤ → MvPolynomial (Fin N) A) (φ : A →+* μ.M)
    (𝓔 : Matrix (Fin N) (Fin D.n) μ.M) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) (E₀ : Matrix (Fin N) (Fin D.n) ℂ) : Prop :=
  ∀ Q ∈ 𝒬, hbStep φ 𝓔 (τ Q) = hbStep (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M)) Q
variable (μ) {T : AuxiliaryBounds} (o : TorsionExponents T D) (m : T.termModel)
structure hasSplitHeight (ψ : T.F →+* μ.M) : Prop where
  val : ∀ x a z, Val ⊥ x a z ↔ ψ a ∈ μ.O (o.pr x) ∧ μ.val (o.pr x) (ψ a) = z
  hLinIndep17 : ∀ (ι : Type) [Fintype ι] (z : ι → ℂ) (a : ι → T.F), LinearIndependent AlgNumbers z → ∑ i, z i • ψ (a i) = 0 → a = 0
  pull : ∀ g π, encodedChartWitness g π → ∃ π', μ.IsPullback2 (o.mat g) π' ∧ ∀ a, ψ (π a) = π' (ψ a)
  inv : ∀ x, ∀ a ∈ μ.O (o.pr x), (∀ γ ∈ m.Γ, ∀ π, μ.IsPullback2 (o.mat γ) π → π a = a) →
    let S := Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}); ∃ g ∈ S, μ.val (o.pr x) g ≠ 0 ∧ a * g ∈ S
  co : ∀ n (a : complementDigitSum m n), ∃ c : FiniteCoords μ n, (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) ∧ ∀ x, a.Support2 x → c.weightedSimplex (o.pr x)
  cm : ∀ x, D.IsSpecialPoint (o.pr x) → HasBoundedAnnihilatingPolynomial x
  level2 : ∀ γ ∈ m.Γ, ∃ β ∈ D.level2 3, o.mat γ = castMap2 β
end
def CompatibleData (D : Datum2) (s : GradedPairingData) (E₀ : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop :=
  s.m = complexDimension2 D.L D.y₀ ∧ Frame s D.y₀ E₀ ∧ E₀ * (-I • D.complexAdjoint D.y₀) = intervalGrading s ℂ * E₀
def ForAllEmbeddedDomainCoordinates (Q : ∀ {D : Datum2} {K : LocalAlgebraicChart D} (μ : DifferentialFieldModel K) {n : ℕ}, FiniteCoords μ n → Prop) : Prop := ∀ D K μ n c, @Q D K μ n c
def ForAllLocalData (Q : ∀ {T : AuxiliaryBounds} {D : Datum2} (_ : TorsionExponents T D) (m : T.termModel) {K : LocalAlgebraicChart D} (μ : DifferentialFieldModel K) (_ : T.F →+* μ.M) {n : ℕ} (_ : complementDigitSum m n),
    FiniteCoords μ n → T.X → Subring T.F → Prop) : Prop := ∀ T D o m K μ ψ n (a : complementDigitSum m n) (c : FiniteCoords μ n) x L, hasSplitHeight μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) → (∀ x, a.Support2 x → c.weightedSimplex (o.pr x)) → a.Support2 x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → @Q T D o m K μ ψ n a c x L

def ChartDerivations2 : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D), Nonempty (DifferentialFieldModel K)
def BoundedLocalDataPrimes : Prop := ForAllModels2 fun {_ D} o m => ∀ (K : LocalAlgebraicChart D) (μ : DifferentialFieldModel K), ∃ ψ, hasSplitHeight μ o m ψ
def SpanCongruenceBound : Prop := ∀ (D : Datum2) x, (∀ y ∈ D.X, D.pm y *ᵥ x = 0) ∨ (∀ y ∈ D.X, D.bracket2 y *ᵥ x = 0) → stripRegion D x
def EffectiveBoundStatement : Prop := ForAllEmbeddedDomainCoordinates fun {_ _} μ {n} c => (∀ i j a, c.δ i (c.δ j a) = c.δ j (c.δ i a)) ∧ ∀ n' (c' : FiniteCoords μ n') (B : Subring μ.M),
  (∀ i, (∀ a ∈ B, c.δ i a ∈ B) ∧ ∀ j, c.δ i (c'.t j) ∈ B ∧ c'.δ j (c.t i) ∈ B) → ∀ k (w : Fin k → Fin n') b,
    c'.row (List.ofFn w) b - ∑ u : Fin k → Fin n, ∑ a, ((∏ j, c'.δ (w j) (c.t (u j))) * c.δ a (c'.t b)) • c.row (List.ofFn u) a ∈
      Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a}
def DerivationFromBoundedRelations : Prop := ForAllEmbeddedDomainCoordinates fun {D _} μ {_} c => (∀ x, stripRegion D x → ∀ w b, c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) ∧ ∀ y, c.weightedSimplex y →
  (∀ x, (c.AnnihilatesRows y 0 x ↔ D.pm y *ᵥ x = 0) ∧ (c.AnnihilatesRows y 1 x ↔ stripRegion D (x - D.bracket2 y *ᵥ x)) ∧ (c.AnnihilatesRows y 2 x ↔ stripRegion D x)) ∧
    ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ permutationTags y = if i = b then -I else 0
def specialPointJetAlgebraicity : Prop := ForAllEmbeddedDomainCoordinates fun {D _} μ {n} c => ∀ y (B : Subring μ.M), D.IsSpecialPoint y → c.weightedSimplex y →
  (∀ a ∈ B, a ∈ μ.O y ∧ IsAlgebraic ℚ (μ.val y a) ∧ (μ.val y a ≠ 0 → a⁻¹ ∈ B) ∧ ∀ i, c.δ i a ∈ B) →
  (∀ α, D.EquivariantBasisChanges D α → realMatrix α *ᵥ y = y → ∃ π, μ.IsPullback2 α π ∧ ∀ b, π (c.t b) ∈ B) → ∃ (Ξ : Matrix (Fin D.n) (Fin n) ℂ)
    (G : Matrix (Fin n) (Fin D.n) ℂ), Ξ * G = D.pm y ∧ ∀ w b a, IsAlgebraic ℚ (((μ.val y ∘ c.row w b) ᵥ* Ξ) a)
def rowVanishingFromSpecialPoints : Prop := ∀ (D : Datum2) (K : LocalAlgebraicChart D) (μ : DifferentialFieldModel K) (r : Vec2 D.n μ.M), (∀ x, stripRegion D x → r ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = 0) →
  ∀ y ∈ D.X, (∀ k, r k ∈ μ.O y) → (∀ᶠ x in 𝓝[D.X] y, D.IsSpecialPoint x → (μ.val x ∘ r) ᵥ* D.pm x = 0) → r = 0
def RationalImageAndCanonicalHeightBound : Prop := ForAllLocalData fun {_ _} _ _ {_} _ ψ {n} _ c _ L => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → ℂ) (f : ι → κ → L)
  (w : κ → List (Fin n)) (b : κ → Fin n), LinearIndependent AlgNumbers z → ∑ i, z i • ∑ j, ψ (f i j) • c.row (w j) (b j) = 0 →
    ∀ i, ∑ j, ψ (f i j) • c.row (w j) (b j) = 0
def RepresentationIdentities : Prop := ForAllLocalData fun {_ D} o _ {_} μ ψ {n} _ c x L => ∀ s E₀, CompatibleData D s E₀ → ∃ (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n)
  (r : List (Fin n) → Fin n → Vec2 s.N L), ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧ ∀ u a,
    c.row u a = (fun i => ψ (r u a i)) ᵥ* (of fun i => c.row (w i) (b i)) ∧ ∀ i, u.length < (w i).length → r u a i = 0
def PrimeToPTorsionGeneration : Prop := ForAllLocalData fun {_ D} _ _ {_} _ ψ {n} a c _ L => ∀ s E₀, CompatibleData D s E₀ → ∃ (P : isChartPlace L s.N n), ∃ 𝓔,
  P.withinBounds ∧ a.Has2 P ∧ Real c P (ψ.comp L.subtype) 𝓔
def RectangleKernelExistence : Prop := ∀ D : Datum2, ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l), ∃ ν 𝒬 E₀, TaggedSlotIndex s H ν 𝒬 ∧ CompatibleData D s E₀
def ForAllPeriodSetups (Q : ∀ (D : Datum2) (s : GradedPairingData) {l : ℕ}, Transfer4.WeightedLieData s.N l → Finset (MvPolynomial (Fin s.N) ℤ) → Matrix (Fin s.N) (Fin D.n) ℂ → Prop) :
    Prop := ∀ D s l H ν 𝒬 E₀, TaggedSlotIndex s H ν 𝒬 → CompatibleData D s E₀ → @Q D s l H 𝒬 E₀
def BoundedThetaSetupExists : Prop := ForAllPeriodSetups fun D _ {_} _ 𝒬 E₀ => ∀ γ ∈ D.level2 3, ∀ Q ∈ 𝒬,
  hbStep (Int.castRingHom ℂ) (E₀ * EntrywiseAnalyticAt.domainActionMatrix D γ) Q = hbStep (Int.castRingHom ℂ) E₀ Q
def LocalStructureStatement : Prop := ForAllPeriodSetups fun D s {_} H 𝒬 E₀ => ∀ (K : LocalAlgebraicChart D) (μ : DifferentialFieldModel K) (c : FiniteCoords μ s.m) (A : Type) [CommRing A] (P : isChartPlace A s.N s.m) φ 𝓔 y
  (ε : A →+* ℂ), P.withinBounds → Real c P φ 𝓔 → c.weightedSimplex y → (∀ a, φ a ∈ μ.O y ∧ μ.val y (φ a) = ε a) → (∀ i k, 𝓔 i k ∈ μ.O y) ∧
    (∃ g, ∃ k ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), IsCompatibleGauge P ε g ∧ g * 𝓔.map (μ.val y) = k * E₀) ∧ ∀ g, IsCompatibleGauge P ε g →
      Frame s y (g * 𝓔.map (μ.val y)) ∧ (EquationsCompatible P.τ φ 𝓔 𝒬 E₀ →
        (EquivariantBasisChanges P 𝒬 ε g ↔ ∃ k ∈ FiniteGrowthAlgebra.G H ⊤ (⊤ : Subring ℂ), g * 𝓔.map (μ.val y) = k * E₀))
def SemisimpleTorsionApproximation : Prop := ForAllPeriodSetups fun D s {_} _ 𝒬 E₀ => ∀ T (o : TorsionExponents T D) m (K : LocalAlgebraicChart D) (μ : DifferentialFieldModel K) ψ (a : complementDigitSum m s.m) (c : FiniteCoords μ s.m) x
  (L : Subring T.F) (P : isChartPlace L s.N s.m) 𝓔, hasSplitHeight μ o m ψ → (∀ x, a.Support2 x → c.weightedSimplex (o.pr x)) → a.Support2 x →
    (∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z) → P.withinBounds → Real c P (ψ.comp L.subtype) 𝓔 → ∃ τ, EquationsCompatible τ (ψ.comp L.subtype) 𝓔 𝒬 E₀
def equivariantFrameComparison : Prop := ∀ T D (o : TorsionExponents T D) m (K : LocalAlgebraicChart D) (μ : DifferentialFieldModel K) ψ N n (a a' : complementDigitSum m n) (c c' : FiniteCoords μ n) (A A' : Subring T.F)
  (P : isChartPlace A N n) (P' : isChartPlace A' N n) 𝓔 ePrime g π π', hasSplitHeight μ o m ψ → P.withinBounds → P'.withinBounds → a.Has2 P → a'.Has2 P' →
    (∀ b f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → Real c P (ψ.comp A.subtype) 𝓔 →
    Real c' P' (ψ.comp A'.subtype) ePrime → encodedChartWitness g π → μ.IsPullback2 (o.mat g) π' → (∀ f, ψ (π f) = π' (ψ f)) → ∃ e,
      P.IsTransition A.subtype P' (π.comp A'.subtype) a.d e ∧ ePrime.map π' * (ratMatrixToComplex (o.mat g)).map (algebraMap ℂ μ.M) = e.map ψ * 𝓔
def transformedGrowthSumAssembly : Prop := scaleFactor5.LocalChartsExist → LinearGroup.SpecialPointFixingAutomorphism → AlgebraicRelationProperty → PolynomialBoundOfLogDescent → BoundedFrameMatrixExists → DiscreteValueAndLogHeightBounds → jetCombinationExtension → DomainPointsHaveHermitianLifts → ChartDerivations2 → BoundedLocalDataPrimes → PrimeToPTorsionGeneration → RectangleKernelExistence → LocalStructureStatement → SemisimpleTorsionApproximation → equivariantFrameComparison → ExpansionWitness

end PureShimura2.matrixSubring2
