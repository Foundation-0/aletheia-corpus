/- Reading edition
Defines propositional statements about rational arithmetic subgroups, adelic cell data,
orbit counting bounds, reduction data between Lie lattices, and lifted cell packages, used
as interfaces for a height and conductor bound argument.
-/

import P.PureShimura.R.RootSystemBlocksAndLocalBounds
import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix NumberField
open L (harm twistMatrix)
open Transfer4 (Lower2)
open E (ComplexSubfield IsMinimalFlat)
open GeometricPointStabilizers (AllIntegral FrameworkConditions IsEquivariantEmbedding DiagonalTorsion ExplicitAbc respectsWeights toFamily2 hScaledBound HasIntegralScaling IsAnalyticallyIrreducible DegreeCompatible IsTrivialModOnSubspace GradingRep absoluteConstsBounded DerivationTools CommensuratesWithLevel IsAdmissibleIsogenyFamily SymplecticGrowth)
open SubdataAndModularForms (hMem8 hPolar hasBoundedRepresentationData)
open W (isIrreducibleDatum AdmissibleExtension reindexRat CoordinateRankEmbedding realSquareMatrix)

abbrev pairConsistencyIndicator := Nat.Primes
abbrev FiniteGrowthAlgebra (n : ℕ) := GL (Fin n) ℚ
section
variable {n : ℕ}
def shiftedCoordEval (l : ℕ) [Fact l.Prime] : FiniteGrowthAlgebra n →* padicGL n l := GeneralLinearGroup.map (Rat.castHom ℚ_[l])
def std_properties : IntGL n →* FiniteGrowthAlgebra n := GeneralLinearGroup.map (Int.castRingHom ℚ)
def padicGLToComplex {l : ℕ} [Fact l.Prime] (v : Place2 l) : padicGL n l →* GL (Fin n) ℂ := GeneralLinearGroup.map v.κ
def height_mul2 {a b : Type} (R : Type) [CommRing R] (A : Matrix a b ℤ) : Matrix a b R := A.map Int.cast
def FiniteCoords (L : LieLattice2 n) (a : Vec2 n ℂ) (u : ℂ) (g : SquareMatrix n ℂ) : Prop := ∀ i, ∀ y ∈ wt L a i, g *ᵥ y = u ^ i • y
end
def Q (D : Datum2) : Subgroup (FiniteGrowthAlgebra D.n) := G D.L ℚ ⊓ .closure {g | D.Hom D g.1}
def arithmeticGroupFacts : Prop := ∀ D : Datum2, (∀ g ∈ G D.L ℚ, (∀ l : pairConsistencyIndicator, shiftedCoordEval l g ∈ G D.L ℚ_[l]) ∧ (g ∈ Q D ↔ D.EquivariantBasisChanges D g.1) ∧
    ((∃ x ∈ D.X, reindexRat g.1 x ∈ D.X) → g ∈ Q D)) ∧
  (∀ (M : ℕ) g, 0 < M → ((∀ l : pairConsistencyIndicator, Control (padicVal l) ‖(M : ℚ_[l])‖⁻¹ (shiftedCoordEval l g)) ↔ Lower2 M g.1) ∧ (3 ∣ M →
    (g ∈ (D.level2 M).map std_properties ↔ g ∈ Q D ∧ ∀ l : pairConsistencyIndicator, shiftedCoordEval l g ∈ congruenceSubgroup3 D.L (padicVal l) ‖(M : ℚ_[l])‖))) ∧
  ∀ (q : ℕ) α, D.Hom D α → q.Coprime 3 → Transfer4.Eqv q 3 α 1 → ∃ g ∈ Q D, g.1 = α
def LocalIntegrality2 : Prop := ∀ D, isIrreducibleDatum D → ∀ (T : Finset pairConsistencyIndicator) (g : ∀ l : pairConsistencyIndicator, padicGL D.n l) (M : ℕ), 0 < M → (∀ l ∈ T, g l ∈ generatedGroup D.L ℚ_[l]) →
  (∀ l ∉ T, g l = 1) → ∃ q ∈ Q D, ∀ l : pairConsistencyIndicator, (g l)⁻¹ * shiftedCoordEval l q ∈ congruenceSubgroup3 D.L (padicVal l) ‖(M : ℚ_[l])‖

structure DominatesLogIterates (D : Datum2) (M : ℕ) (δ w : FiniteGrowthAlgebra D.n) where
  (K' P : ∀ l : pairConsistencyIndicator, Subgroup (padicGL D.n l))
  t : ∀ l : pairConsistencyIndicator, padicGL D.n l
  e : ∀ l : pairConsistencyIndicator, SquareMatrix D.n ℚ_[l]
  (I J : pairConsistencyIndicator → ℕ)
  T : Finset pairConsistencyIndicator
  pos : isIrreducibleDatum D ∧ 0 < M ∧ 3 ∣ M ∧ ∀ l, l ∈ T ↔ l.1 ∣ M
  lo : ∀ l, Lower D.L (K' l) (P l) (shiftedCoordEval l δ) (shiftedCoordEval l w) (t l) (e l) (M.factorization l) (I l) (J l)
  q0 : ∃ q ∈ Q D, ∀ l, (t l)⁻¹ * shiftedCoordEval l q ∈ K' l
section
variable {D : Datum2} {M : ℕ} {δ w : FiniteGrowthAlgebra D.n} (g : DominatesLogIterates D M δ w)
def DominatesLogIterates.Γ : Subgroup (IntGL D.n) := D.level2 3 ⊓ ⨅ l, (g.K' l).comap ((shiftedCoordEval l).comp std_properties)
def DominatesLogIterates.CellAssignment : Set (FiniteGrowthAlgebra D.n) := {q | q ∈ Q D ∧ ∀ l, ∃ k ∈ g.P l, (k * g.t l)⁻¹ * shiftedCoordEval l q ∈ g.K' l}
def DominatesLogIterates.SeparatedByPoints (R : Finset (FiniteGrowthAlgebra D.n)) : Prop := ↑R ⊆ g.CellAssignment ∧ ∀ q ∈ R, ∀ q' ∈ R, (∀ l ∈ g.T, ∃ d ∈ G D.L ℚ_[l], d.1 * g.e l = g.e l ∧
  (shiftedCoordEval l q')⁻¹ * d * shiftedCoordEval l q ∈ ProductExpansionNormBounds D.L l) → q = q'
end
def cellCountingStatement : Prop := ∀ (D : Datum2) M δ w (g : DominatesLogIterates D M δ w), GradingRep D g.Γ M ∧ (∀ q ∈ g.CellAssignment, Lower2 M q.1) ∧ ∃ R R' : Finset (FiniteGrowthAlgebra D.n),
  R' ⊆ R ∧ ↑R ⊆ g.CellAssignment ∧ R.card ≤ 2 * M ^ (3 * D.n ^ 2) ∧ (∀ q ∈ g.CellAssignment, ∃ q' ∈ R, q'⁻¹ * q ∈ g.Γ.map std_properties) ∧ g.SeparatedByPoints R' ∧
    R'.card = ∏ l ∈ g.T, g.J l
def fixedPointOrbitBound : Prop := ∀ n, ∃ c : ℕ, ∀ (D : Datum2) k r (z : _ → Fin r → ℂ) (Δ N M I : ℕ) Γ (𝒢 : FiniteGrowthAlgebra D.n × FiniteGrowthAlgebra D.n → Set (FiniteGrowthAlgebra D.n)), D.n ≤ n →
  CoordinateRankEmbedding D 3 k z Δ → GradingRep D Γ M → (∀ δ, (∀ g ∈ 𝒢 δ, g ∈ Q D ∧ δ.1 ≠ 1 ∧ (∀ a ∈ [δ.1, δ.2], a ∈ Q D ∧ Lower2 N a.1) ∧
          ∀ γ ∈ (D.level2 3).map std_properties, γ * g ∈ 𝒢 (γ * δ.1 * γ⁻¹, γ * δ.2 * γ⁻¹)) ∧
    ∃ s : Finset (FiniteGrowthAlgebra D.n), s.card ≤ I ∧ ∀ g ∈ 𝒢 δ, ∃ a ∈ s, a⁻¹ * g ∈ Γ.map std_properties) →
  absoluteConstsBounded D Γ {y | ∃ δ, ∃ g ∈ 𝒢 δ, ∃ x ∈ D.X, reindexRat δ.1.1 x = x ∧ reindexRat δ.2.1 x = x ∧ y = reindexRat g⁻¹.1 x} (I * (Δ + N + 2) ^ c)
def cellOrbitBoundStatement : Prop := ∀ n, ∃ c : ℕ, ∀ (D : Datum2) k r (z : _ → Fin r → ℂ) (Δ N M : ℕ) δ w (g : DominatesLogIterates D M δ w), D.n ≤ n → CoordinateRankEmbedding D 3 k z Δ →
  δ ≠ 1 → ∀ x ∈ D.X, (∀ a ∈ [δ, w], a ∈ Q D ∧ Lower2 N a.1 ∧ reindexRat a.1 x = x) →
  absoluteConstsBounded D g.Γ {y | ∃ q ∈ g.CellAssignment, y = reindexRat q⁻¹.1 x} ((∏ l ∈ g.T, g.I l) * (Δ + N + 2) ^ c)

structure GaloisTransferData (D D₁ : Datum2) (F : ComplexSubfield) (ε : SquareMatrix D.n ℂ) (q : ℕ) where
  ι : Matrix (Fin D₁.n) (Fin D.n) ℤ
  J : Matrix (Fin D₁.n) (Fin D.n) ℂ
  J' : Matrix (Fin D.n) (Fin D₁.n) ℂ
  m : ℕ
  O : Fin m → SquareMatrix D₁.n ℤ
  X : Fin m → Matrix (Fin D.n) (Fin D₁.n) ℤ
  s : Finset (ℂ ≃+* ℂ)
  quarterMin : isIrreducibleDatum D₁ ∧ 0 < q ∧ AdmissibleExtension D D₁ (height_mul2 ℚ ι) 1 q ∧ (killingMatrix2 D₁.L ℤ).det ∣ q ∧ ∀ ω ∈ W.boundedIntegralGeneratorData D, ∃ ω' ∈ W.boundedIntegralGeneratorData D₁, height_mul2 ℚ ι * ω = ω' * height_mul2 ℚ ι
  one : ∑ i, O i * ι * X i = 1 ∧ ∀ i, E.boundedIntegralGeneratorData D₁ ⊤ (O i)
  conj_mul_eq2 : J' * J = ε ∧ J * ε = J ∧ ε * J' = J' ∧ J * J' * height_mul2 ℂ ι = J ∧ J * J' ∈ lieCenter D₁.L ℂ ∧ (∀ ω ∈ lieCenter D₁.L ℂ, ∃ z : ℂ, ω * J = z • J) ∧
    ∀ a, ad D₁.L ℂ (J *ᵥ a) = J * ad D.L ℂ a * J'
  rat : entriesInField F J ∧ entriesInField F J' ∧ IsIntegralWithDenom q J ∧ IsIntegralWithDenom q J' ∧ (∀ σ : ℂ ≃+* ℂ, (¬ IsRelated2 F σ (.refl ℂ) → J' * J.map σ = 0) ∧ ∃! τ, τ ∈ s ∧ IsRelated2 F σ τ) ∧
    ∑ σ ∈ s, (J * J').map σ = 1
def IsTotallyRealGaloisNumberField (F : ComplexSubfield) : Prop := FiniteDimensional ℚ F ∧ ∀ z ∈ F, ∀ σ : ℂ ≃+* ℂ, σ z ∈ F ∧ star z = z
def reductionExistsStatement : Prop := ∀ D, isIrreducibleDatum D → ∀ f, ∃ c : ℕ, ∀ (F : ComplexSubfield) [NumberField F] (ε : SquareMatrix D.n ℂ), IsTotallyRealGaloisNumberField F → Module.finrank ℚ F ≤ f → entriesInField F ε →
  ε * ε = ε → ε ≠ 0 → ε ∈ lieCenter D.L ℂ → (∀ ω ∈ lieCenter D.L ℂ, ∃ z : ℂ, ε * ω = z • ε) → ∃ (D₁ : Datum2) (q : ℕ), D₁.n ≤ c ∧
    q ≤ ((discr F).natAbs + 2) ^ c ∧ Nonempty (GaloisTransferData D D₁ F ε q)
section
variable {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ} (b : GaloisTransferData D D₁ F ε q)
def GaloisTransferData.ext (R : Type) [CommRing R] (k : SquareMatrix D.n R) : SquareMatrix D₁.n R := ∑ i, height_mul2 R (b.O i * b.ι) * k * height_mul2 R (b.X i)
def GaloisTransferData.Upper (A : FiniteGrowthAlgebra D₁.n) (A₀ : SquareMatrix D.n ℂ) : Prop := A ∈ G D₁.L ℚ ∧ b.J' * hMem8 A.1 = A₀ * b.J'
def GaloisTransferData.translateWitt (R : Finset (FiniteGrowthAlgebra D₁.n)) : Finset (SymplecticGrowth D D₁) := R.image fun a => a⁻¹.1 * height_mul2 ℚ b.ι
structure GaloisTransferData.shareChannel {l : ℕ} [Fact l.Prime] (v : Place2 l) (L : ComplexSubfield) (e₀ : SquareMatrix D.n ℂ) (h₀ x₀ : Vec2 D.n ℂ) (e₁ e : SquareMatrix D₁.n ℚ_[l])
    (h h' x : Vec2 D₁.n ℚ_[l]) : Prop where
  on : b.J' * e₁.map v.κ = b.J' ∧ b.J' * e.map v.κ = e₀ * b.J' ∧ b.J' *ᵥ (v.κ ∘ h) = h₀ ∧ b.J' *ᵥ (v.κ ∘ x) = x₀
  off : ∀ σ : ℂ ≃+* ℂ, (¬ ∃ ρ, v.IsProductDecomp ρ ∧ IsRelated2 F σ ρ) → b.J'.map σ * e₁.map v.κ = 0 ∧
    (IsRelated2 L σ (.refl ℂ) → b.J'.map σ *ᵥ (v.κ ∘ h') = h₀) ∧ (b.J'.map σ *ᵥ (v.κ ∘ h') = 0 ∨
      ∃ ρ, v.IsProductDecomp ρ ∧ IsRelated2 (L ⊓ F) σ ρ ∧ b.J'.map σ *ᵥ (v.κ ∘ h') = ρ ∘ h₀)
end
def ForAllLatticeBases (P : ∀ {D D₁ : Datum2} {F : ComplexSubfield} {ε : SquareMatrix D.n ℂ} {q : ℕ}, GaloisTransferData D D₁ F ε q → Prop) : Prop :=
  ∀ D D₁ F ε q (b : GaloisTransferData D D₁ F ε q), ε ∈ lieCenter D.L ℂ → P b
def ResiduePowerLifting : Prop := ForAllLatticeBases fun {D D₁ F ε _} b => (∀ (K : Type) [Field K] (κ : K →+* ℂ), ∃ Φ : G D.L K →* G D₁.L K, ∀ k,
    (Φ k).1.1 = b.ext K k.1.1 ∧ (Φ k).1.1 * height_mul2 K b.ι = height_mul2 K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ) ∧
  (∀ A₀ ∈ G D.L ℂ, entriesInField F A₀.1 → ∃ A, b.Upper A A₀.1) ∧ ∀ (σ : ℂ ≃+* ℂ), ∀ k ∈ G D₁.L ℂ, ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ

structure Support2 (D D' : Datum2) where
  (y x x' : Vec2 D.n ℝ)
  (U 𝔱 tPrime : RationalSubspace D.n)
  t : Vec2 D.n ℤ
  U' : RationalSubspace D'.n
  β : SymplecticGrowth D D'
  e : SquareMatrix D.n ℂ
  e' : SquareMatrix D'.n ℂ
  ψ : Matrix (Fin D'.n) (Fin D.n) ℂ
  (p p' N : ℕ)
  F : ComplexSubfield
structure BoundedReductionData {D D' : Datum2} (i : Support2 D D') (c q : ℕ) where
  (δ δ' : SquareMatrix D.n ℚ)
  R : RootDecomposition D.L (degreeBlock i.𝔱)
  R' : RootDecomposition D.L (degreeBlock i.tPrime)
  (L L' : ComplexSubfield)
  ε : SquareMatrix D.n ℂ
  μ : Vec2 D.n ℂ
  w : GL (Fin D.n) ℂ
  u : ℂ
  hy : isIrreducibleDatum D ∧ D.IsMinimalLie i.U i.y ∧ ExplicitAbc i.ψ i.U i.U' i.β i.e i.e' ∧ i.p.Prime ∧ i.p'.Prime ∧ (i.p * i.p').Coprime 3 ∧
    i.p * i.p' ∣ q ∧ IsAnalyticallyIrreducible D i.F i.e i.tPrime ∧ IsLeast {N | HasIntegralScaling i.ψ (i.p * i.p') N} i.N
  mem_roots_map_of_eval_eq_zero : firstRadius i.x δ R L q ∧ firstRadius i.x' δ' R' L' q ∧ Module.finrank ℚ ↥(L ⊔ L') ≤ c
  proj2 : ProjectorTorusData D i.U i.𝔱 i.t i.e ε μ w q ∧ hScaledBound D i.U i.t ≤ i.tPrime ∧ productCoeff D.L D'.L i.e i.e' i.ψ ∧ R.BoxRow i.e ∧ R'.BoxRow i.e ∧ IsIntegralWithDenom q i.e
  pd : ∀ v : Val ℂ, v.ν (i.p * i.p') = 1 → isChartPlace D'.L R v R' c (v.ν q)⁻¹ i.e i.e' i.ψ
  fl : IsTotallyRealGaloisNumberField i.F ∧ (∀ z ∈ L, star z = z → z ∈ i.F) ∧ entriesInField (L ⊓ i.F) i.e ∧ entriesInField (L ⊓ i.F) ε ∧ entriesInField (L ⊓ i.F) i.ψ ∧
    (∀ (l : pairConsistencyIndicator) (v : Place2 l), ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ c ∧ ∀ σ, v.IsProductDecomp σ → ∃ τ ∈ s, IsRelated2 i.F σ τ) ∧
    ∃ (_ : NumberField i.F) (_ : NumberField ↥(L ⊔ i.F)), (discr i.F).natAbs + (discr ↥(L ⊔ i.F)).natAbs ≤ q
  un : u ∈ L ∧ u * star u = 1 ∧ IsIntegral ℤ (q * u) ∧ ∀ k, 0 < k → k ≤ 2 * c → u ^ k ≠ 1
def boundedAbelianFrameLift : Prop := ∀ D D' : Datum2, isIrreducibleDatum D → ∃ c₀, ∀ c, c₀ ≤ c → ∀ f, ∃ n C : ℕ, ∀ P : Polynomial ℚ, ∃ (K : ComplexSubfield) (_ : NumberField K),
  Module.finrank ℚ K ≤ n ∧ f ≤ Module.finrank ℚ K ∧ ∀ y U t (E : ℕ) x 𝔱 δ, minpoly ℚ δ = P → DiagonalTorsion D y U t E x 𝔱 δ →
    (discr K).natAbs ≤ (E + 2) ^ C ∧ ∀ y' U' (B : ℕ) β e e' ψ p p' x' tPrime δ' N, FrameworkConditions D y U t B → IsMinimalFlat D' U' y' →
      (∃ N ≤ B, D'.PrimePowerOrbitLocalSpec (toFamily2 D' U') N) → ExplicitAbc ψ U U' β e e' → p.Prime → p'.Prime → (p * p').Coprime 3 → respectsWeights ψ p E δ →
      DiagonalTorsion D y U t E x' tPrime δ' → respectsWeights ψ p' E δ' → IsAnalyticallyIrreducible D K e tPrime → IsLeast {N | HasIntegralScaling ψ (p * p') N} N →
      ∃ q ≤ (B + E + p + p' + 2) ^ C, Nonempty (BoundedReductionData ⟨y, x, x', U, 𝔱, tPrime, t, U', β, e, e', ψ, p, p', N, K⟩ c q)
section
variable {D D' : Datum2} {i : Support2 D D'} {c q : ℕ}
structure SeparationBoundData (s : BoundedReductionData i c q) where
  (h x E F hw : Vec2 D.n ℂ)
  B : Prop
  𝓛 : Finset pairConsistencyIndicator
  a : pairConsistencyIndicator → ℕ
  v : ∀ l : pairConsistencyIndicator, Place2 l
  r : pairConsistencyIndicator → ℝ
  htPos2 : WeightControlled s.R (degreeBlock i.tPrime) c i.e s.μ h x E F hw B
  pl : ∀ l ∈ 𝓛, ¬ l.1 ∣ i.p * i.p' ∧ 0 < a l ∧ l.1 ^ a l ∣ i.N ∧ 0 < r l ∧ r l * l.1 ^ (2 * a l - 2) < 1 ∧
    r l ^ c ^ 3 * l.1 ^ a l ≤ 1 ∧ FieldInequalityAt D.L (v l).toVal (degreeBlock i.𝔱) c i.e i.ψ h hw (r l)
def SeparationBoundData.N {s : BoundedReductionData i c q} (τ : SeparationBoundData s) : ℕ := ∏ l ∈ τ.𝓛, l.1 ^ τ.a l
structure LiftedCellData {s : BoundedReductionData i c q} (τ : SeparationBoundData s) (c₁ C C' q₁ : ℕ) where
  D₁ : Datum2
  b : GaloisTransferData D D₁ i.F s.ε q₁
  M : ℕ
  (δ w : FiniteGrowthAlgebra D₁.n)
  g : DominatesLogIterates D₁ M δ w
  d : ∀ l ∈ τ.𝓛, SameWeightHeightLe D₁.L l c₁ (τ.a l) (q₁.factorization l) τ.B (shiftedCoordEval l δ) (shiftedCoordEval l w) (g.t l)
  num : q ∣ q₁ ∧ D₁.n + c ≤ c₁ ∧ Module.finrank ℚ i.F ≤ c₁ ∧ M.Coprime (i.p * i.p') ∧ M ∣ q₁ ^ C' * τ.N ^ 2
  saturation5 : δ ≠ 1 ∧ b.Upper w s.w.1 ∧ ∀ a ∈ [δ, w], a ∈ Q D₁ ∧ Lower2 q₁ a.1 ∧ reindexRat a.1 (reindexRat (height_mul2 ℚ b.ι) i.x) = reindexRat (height_mul2 ℚ b.ι) i.x
  on : ∀ l (m : l ∈ τ.𝓛), l ∈ g.T ∧ g.K' l = (d l m).K' ∧ g.P l = (d l m).P C ∧ g.e l = (d l m).e ∧
    g.I l * l.1 ^ τ.a l ≤ l.1 ^ (C' * q₁.factorization l) * g.J l ∧ τ.r l * l.1 ^ (τ.a l + 2 * C * q₁.factorization l) < l.1 ∧
    b.shareChannel (τ.v l) s.L i.e τ.h τ.x (d l m).e₁ (d l m).e (d l m).h (d l m).h' (d l m).x
  off : ∀ l ∉ τ.𝓛, g.K' l = ProductExpansionNormBounds D₁.L l ∧ g.P l = congruenceSubgroup3 D₁.L (padicVal l) (l.1 ^ (3 * M.factorization l))⁻¹ ∧ g.e l = 0 ∧ g.I l = 1 ∧ g.J l = 1
end
def ForAllPeriodSetups (P : ℕ → ∀ {D D' : Datum2} {i : Support2 D D'} {c q : ℕ}, BoundedReductionData i c q → Prop) : Prop := ∀ D D' : Datum2, ∃ c₀, ∀ c, c₀ ≤ c → ∃ C,
  ∀ (i : Support2 D D') q (s : BoundedReductionData i c q), P C s
def conductorBoundStatement : Prop := ForAllPeriodSetups fun C _ _ i _ q s => i.N ≤ q ^ C ∨ ∃ τ : SeparationBoundData s, i.N ≤ (q * τ.N) ^ C
def ComponentBoundsAssembly : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : Datum2) (i : Support2 D D') c q q₁ (s : BoundedReductionData i c q) (τ : SeparationBoundData s) (b : GaloisTransferData D D₁ i.F s.ε q₁) δ w δ₀,
  q * (2 * c₁).factorial * (killingMatrix2 D₁.L ℤ).det.natAbs ∣ q₁ → D₁.n + c ≤ c₁ → b.Upper w s.w.1 → b.Upper δ δ₀ → FiniteCoords D.L τ.h s.u δ₀ →
  ∀ l ∈ τ.𝓛, ∀ β, C * q₁.factorization l ≤ β → (∀ ρ, (τ.v l).IsProductDecomp ρ → IsRelated2 i.F ρ (.refl ℂ) → IsRelated2 s.L ρ (.refl ℂ)) ∧
    ∃ (t₀ : _) (d : SameWeightHeightLe D₁.L l c₁ (τ.a l) β τ.B (shiftedCoordEval l δ) (shiftedCoordEval l w) t₀), d.t₀ = t₀ ∧ b.shareChannel (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x
def heightsStatementFromUniform : Prop := ∀ c₁, ∃ C, ∀ (D D' D₁ : Datum2) (i : Support2 D D') c q q₁ (s : BoundedReductionData i c q) (τ : SeparationBoundData s) (b : GaloisTransferData D D₁ i.F s.ε q₁), q ∣ q₁ →
  D₁.n + c ≤ c₁ → Module.finrank ℚ i.F ≤ c₁ → (∀ l ∈ τ.𝓛, ∀ ρ, (τ.v l).IsProductDecomp ρ → IsRelated2 i.F ρ (.refl ℂ) → IsRelated2 s.L ρ (.refl ℂ)) →
  ∃ (δ w t : FiniteGrowthAlgebra D₁.n) (δ₀ : _) (m : ℕ), δ ≠ 1 ∧ b.Upper w s.w.1 ∧ b.Upper δ δ₀ ∧ FiniteCoords D.L τ.h s.u δ₀ ∧ 0 < m ∧ m ≤ (q₁ + 2) ^ C ∧
    (∀ a ∈ [δ, w], a ∈ Q D₁ ∧ Lower2 (q₁ ^ C) a.1 ∧ reindexRat a.1 (reindexRat (height_mul2 ℚ b.ι) i.x) = reindexRat (height_mul2 ℚ b.ι) i.x) ∧ t ∈ Q D₁ ⊓ genericFiberMap {δ.1, w.1} ∧
    ∀ l : pairConsistencyIndicator, (l.1 ∣ i.p * i.p' → Control (padicVal l) 1 (shiftedCoordEval l t)) ∧ (l ∉ τ.𝓛 → Control (padicVal l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (shiftedCoordEval l t)) ∧ (l ∈ τ.𝓛 →
      Control (padicVal l) (‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ * l.1 ^ (2 * τ.a l)) (shiftedCoordEval l t) ∧ ∀ β t₀ (d : SameWeightHeightLe D₁.L l c₁ (τ.a l) β τ.B (shiftedCoordEval l δ) (shiftedCoordEval l w) t₀),
        b.shareChannel (τ.v l) s.L i.e τ.h τ.x d.e₁ d.e d.h d.h' d.x → Control (padicVal l) ‖((q₁ * m : ℕ) : ℚ_[l]) ^ C‖⁻¹ (d.t₀⁻¹ * shiftedCoordEval l t))
def liftedCellExistsStatement : Prop := ∀ D D' : Datum2, ∀ c f, ∃ c₁ C₀, ∀ C, C₀ ≤ C → ∃ C', ∀ (i : Support2 D D') q (s : BoundedReductionData i c q) (τ : SeparationBoundData s),
  Module.finrank ℚ i.F ≤ f → ∃ (τ' : SeparationBoundData s) (q₁ : ℕ), q₁ ≤ (q + 2) ^ C' ∧ τ.N ≤ q₁ ^ C' * τ'.N ∧ Nonempty (LiftedCellData τ' c₁ C C' q₁)
def forAllGenerators (P : ℕ → ∀ {D D' : Datum2} {i : Support2 D D'} {c q : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s} {c₁ C C' q₁ : ℕ}, LiftedCellData τ c₁ C C' q₁ → Prop) : Prop :=
  ∀ c c₁, ∃ C₀, ∀ C C', C₀ ≤ C → ∃ k, ∀ (D D' : Datum2) (i : Support2 D D') q (s : BoundedReductionData i c q) (τ : SeparationBoundData s) q₁ (κ : LiftedCellData τ c₁ C C' q₁), P k κ
end PureShimura2.PadicLevelBounds
