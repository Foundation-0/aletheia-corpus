import ZilberPink.Siegel.HeightBound.Defs
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym Tot Fib IsCov UpperHalfPlaneSet₃ actF actV)
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat HasPolyHouseBound PS)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ArtinDescentOfEquations : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (K : Subfield ℂ), Countable K →
  (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → ∀ p ∈ X, ∃ p', F.Conj X θ σ p p') → F.DefOver θ K X
def ThetaRelationsFinitelyGenerated : Prop := ∀ g M, IsGoodLevelWithMarking g M → ∀ c₀ : LevelCharacteristic g M, ∃ 𝓔 : Finset (MvPolynomial (Option (LevelCharacteristic g M)) ℤ),
  (∀ τ ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    MvPolynomial.aeval (fun o : Option (LevelCharacteristic g M) => o.elim (ex (1 / (8 * M ^ 2))) (ratio M c₀ τ)) f = 0) ∧
  ∀ x : LevelCharacteristic g M → ℂ, (∀ f ∈ 𝓔, MvPolynomial.aeval (fun o : Option (LevelCharacteristic g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, Qtr T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0 ∧ ratio M c₀ τ = x
def SmallHouseOfScaledValue : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  Model S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, PS f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def ThetaRelationHeightBound : Prop := ∀ g M m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : Idx g M m) t, Model S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → IsOfThetaNullType I X S t → IsOfThetaNullType I X ξ t
def MinimalPolynomialEquations : Prop := ∀ n q : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ HasPolyHouseBound T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ ScaleAuxiliaryFunction.deg T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : AxSchanuelOnArc.SeparableEquationSystem (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    PS J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = intPolynomialToComplex (hO J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : IntegralClosureRat T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      AxSchanuelOnArc.evP (Q.P k) (cw fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[K0 T] L) k, σ (b k) ≠ b k → ∃ x ∈ IntegralClosureRat T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * intPolyEval T J) ^ i
def ModelPointsNearby : Prop := ∀ (σ κ : Type) [Fintype σ] [Fintype κ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (ξ : κ → L) (φ₀ : IntegralClosureRat T →+* ℂ), (∀ k, ξ k ∈ IntegralClosureRat T) → ∀ W ∈ 𝓝 fun k => val φ₀ (ξ k),
    ∀ᶠ w in 𝓝 fun i => val φ₀ (T i), ∃ φ : IntegralClosureRat T →+* ℂ, (∀ i, val φ (T i) = w i) ∧ (fun k => val φ (ξ k)) ∈ W
def CoveringSheetThroughPoint : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, Dat I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    Cov I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = cw (fun i => val ev (T i)) ∧ t1 p.2 = τ ∧ t2 p.2 = τ' ∧ p.2.2 = S
def ArithmeticSizeEstimate : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  Model (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → Cov I c₀ T ξ Y J 𝒮 Γ ρ → Ari c Y 𝒮
def ThetaSystemHouseBound : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : Gen g L), Model (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.Ok I c₀ l ξ →
  (∀ k, G.ζ k ∈ AZ T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ AZ T ∧ 2 ^ g * N * G.U' a ∈ AZ T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (K0 T) (Set.range x) ∧ ∀ i, HasPolyHouseBound T (x i) (X ^ c) (2 ^ X ^ c)
def ModelPointLiesUnder {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : Gen g L) (c₀ : LevelCharacteristic g M) (l : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (φ : L → ℂ) (p : TT g n m) : Prop :=
  p.1 = cw (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.SpecializesSystemTo c₀ l φ (t1 p.2) (t2 p.2)
def GenericSystemSpecialisation : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ IntegralClosureRat T) → Cov I c₀ T ξ Y J 𝒮 Γ ρ → Odd l → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 →
  ∃ G : Gen g L, G.Ok I c₀ l ξ ∧ ModelPointLiesUnder G c₀ l T ξ G.j p₀ ∧ (∀ p ∈ 𝒮, ∃ φ : IntegralClosureRat T →+* ℂ, ModelPointLiesUnder G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) ∧
    ∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[K0 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧
      ModelPointLiesUnder G c₀ l T ξ (fun a => G.j (σ a)) p
def RelationIdealOfValues : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ) (G : Gen g L),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ IntegralClosureRat T) → (∀ a, G.U a ∈ IntegralClosureRat T ∧ G.U' a ∈ IntegralClosureRat T) → Cov I c₀ T ξ Y J 𝒮 Γ ρ →
  0 < l → G.Ok I c₀ l ξ → (∀ p ∈ 𝒮, ∃ φ : IntegralClosureRat T →+* ℂ, ModelPointLiesUnder G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) →
  ∀ σ : L ≃ₐ[K0 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, ModelPointLiesUnder G c₀ l T ξ (fun a => G.j (σ a)) p
open Classical in
def DecompositionGroupFraction : Prop := ∀ (n : ℕ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (E : IntermediateField (K0 T) L) [FiniteDimensional (K0 T) E] (O : ValuationSubring L) (I₀ : Finset (E →ₐ[K0 T] L)),
  ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) O →
  (∀ ι, ι ∈ I₀ ↔ ∃ σ : L ≃ₐ[K0 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = res E σ) →
  (∀ ι : E →ₐ[K0 T] L, ∃ ι₀ ∈ I₀, ∀ a, ι a ∈ O ↔ ι₀ a ∈ O) ∧
  ∀ B, Sat O B → B.card * I₀.card = (B ∩ I₀).card * Module.finrank (K0 T) E
def IsAnalyticIntegralOnRay {d : Type} (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ) : Prop := AnalyticOnNhd ℂ f UpperHalfPlaneSet₃ ∧
  ∃ P : Polynomial (MvPolynomial (Option d) ℚ), P.Monic ∧ ∀ u ∈ UpperHalfPlaneSet₃,
    P.eval₂ (MvPolynomial.aeval (ray r y u) : MvPolynomial (Option d) ℚ →ₐ[ℚ] ℂ).toRingHom (f u) = 0
def AsymptoticExpAtImInfty (f : ℂ → ℂ) (ρ : ℚ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun u => f u / ex (ρ * u)) (comap im atTop) (𝓝 c)
def PeriodicAlgebraicAsymptotic : Prop := ∀ (d : Type) [Fintype d] (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ), IsAnalyticIntegralOnRay r y f → (∃ u ∈ UpperHalfPlaneSet₃, f u ≠ 0) →
  ∃ ρ : ℚ, 0 ≤ ρ ∧ AsymptoticExpAtImInfty f ρ
def PU2 : Prop := ∀ (n : ℕ) (r : ℝ) (y : Fin n → ℂ), 0 < r → AlgebraicIndependent ℚ y → ∃ u₀,
  AlgebraicIndependent ℚ (ray r y u₀) ∧ ∃ O : ValuationSubring ℂ,
    ScaleAuxiliaryFunction.Over (intPolyEval fun i => ray r y u₀ (finSuccEquiv n i)) (MvPolynomial.X 0) O ∧ u₀ ∈ UpperHalfPlaneSet₃ ∧
    (∀ f, IsAnalyticIntegralOnRay r y f → f u₀ = 0 → ∀ u ∈ UpperHalfPlaneSet₃, f u = 0) ∧ ∀ f f' ρ ρ', IsAnalyticIntegralOnRay r y f → IsAnalyticIntegralOnRay r y f' → AsymptoticExpAtImInfty f ρ → AsymptoticExpAtImInfty f' ρ' →
      (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def MarkingOfThetaConjugate : Prop := ∀ g M, IsGoodLevelWithMarking g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : LevelCharacteristic g M), ∀ τ ∈ siegel g, ∀ τ' ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0 →
  σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)) → (∀ c, σ (ratio M c₀ τ c) = ratio M c₀ τ' c) →
  ∃ u, Mark σ τ τ' u ∧ Cong (2 * M) (u (2 * M)) 1 ∧ ∃ k : ℕ, ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
    σ (un l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * un l c₀ τ' (u N *ᵥ a)
def EmbeddingCountDegreeBound : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : Gen g L), Model (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.Ok I c₀ l ξ →
  FiniteDimensional (K0 T) (G.K T ξ) ∧ Module.finrank (K0 T) (G.K T ξ) ≤ (X + l) ^ c
def AutFixesOfCongruent : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  Y J 𝒮 Γ ρ (l : ℕ) (G : Gen g L), Dat I c₀ t τ τ' S X Z T ξ ev N → Cov I c₀ T ξ Y J 𝒮 Γ ρ → l.Prime → Odd l →
  G.Ok I c₀ l ξ → Sep T (G.K T ξ) (T 0 * MvPolynomial.aeval T J)
def BranchCoordinates : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ r y β,
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ IntegralClosureRat T) → Cov I c₀ T ξ Y J 𝒮 Γ ρ → Branch 𝒮 r y β →
  (∀ i, IsAnalyticIntegralOnRay r y fun u => (β u).2 i) ∧ ∀ l : ℕ, 0 < l → ∀ a,
    IsAnalyticIntegralOnRay r y (fun u => un l c₀ (t1 (β u)) a) ∧ IsAnalyticIntegralOnRay r y fun u => un l c₀ (t2 (β u)) a
def LimitsAtCusp : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (Y : ℕ) J 𝒮 Γ ρ r y k β per R, Dat I c₀ t τ τ' S X Z T ξ ev N → Cov I c₀ T ξ Y J 𝒮 Γ ρ →
  PunctureBranches (intPolynomialToComplex (hO J)) 𝒮 Γ ρ Y r y k β per R → ∀ i, (∃ s, 0 < s ∧ AsymptoticExpAtImInfty (fun u => (β i u).2 I.z) s) →
  (t.isLeft → ∃ κ ∈ stab g M, Cong 32 κ.1 1 ∧ ∃ b, thetaNull₂ M (sym b) c₀ ≠ 0 ∧ Lim (fun u => prV false (β i u).1) b ∧
    Lim (fun u => prV true (β i u).1) (actV κ b)) ∧ (t.isRight → ρ false (R i) ≠ 1)
def FiniteOrbitAverage : Prop := ∀ (G Ω : Type) [Group G] [Finite Ω] (π : G → Ω) (lam : G → Prop) (B : Set Ω) (K c : ℕ)
  (H : Subgroup G) [H.Normal] [H.FiniteIndex], (∀ a b x, π a = π b → π (x * a) = π (x * b)) →
  (∀ a, ∀ h ∈ H, π (h * a) = π a) → (∀ a, π a ∈ B → lam a) → Frac K c lam →
  (B ∩ Set.range π).ncard * K ≤ c * (Set.range π).ncard
def KummerThetaBranchMonodromy : Prop := ∀ g M, IsGoodLevelWithMarking g M → ∀ (c₀ : LevelCharacteristic g M) (τ : ℂ → Pt g) (z : ℂ → ℂ) (R : Sp g) (e l : ℕ) (s₀ : ℚ) (N : Mat g ℤ)
  (s : ℤ), l.Prime → M < l → 0 < e → R ∈ stab g M → Cong 4 R.1 1 → (R.1 - 1) * (R.1 - 1) = 0 → IsSymplecticLie (R.1 - 1) →
  (∀ u ∈ UpperHalfPlaneSet₃, τ u ∈ siegel g ∧ thetaNull₂ M (τ u) c₀ ≠ 0 ∧ τ (u + e) = act R.1 (τ u) ∧ z (u + e) = z u) →
  AsymptoticExpAtImInfty z s₀ → DvdEntries l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) →
  (∀ a, ∃ (η : SymplecticIntVec g) (D k : ℕ) (q : ℚ), 0 < D ∧ AsymptoticExpAtImInfty (fun u => un l c₀ (τ u) ((4 : ℤ) • a + (2 * l : ℤ) • η)) q ∧
    D * q = k * s₀ ∧ QuadraticOrderCongruence l N s a D k) → ∃ b : ℤ, DvdEntries l (s • (R.1 - 1) - b • N)
def ThetaRationalCharAnalytic : Prop := ∀ g (y : SymplecticIndex g → ℚ), AnalyticOnNhd ℂ (fun v : SymmetricCoordinateSpace g => th (sym v) y) (AxSchanuelOnArc.HS g)
def StabiliserThetaAction : Prop := ∀ g M, IsGoodLevelWithMarking g M → ∀ (c₀ : LevelCharacteristic g M) (γ : Sp g), γ ∈ stab g M → Cong 4 γ.1 1 → Cong (2 * M) γ.1 1 ∧
  ∃ k : ℕ, ∀ τ ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0 → thetaNull₂ M (act γ.1 τ) c₀ ≠ 0 ∧ ratio M c₀ (act γ.1 τ) = ratio M c₀ τ ∧
    ∀ l : ℕ, 0 < l → (∀ a, un l c₀ τ a = ex (1 / (8 * M ^ 2)) ^ k * un l c₀ (act γ.1 τ) (γ.1 *ᵥ a)) ∧
      (Cong (32 * l ^ 2 * M ^ 2) γ.1 1 → un l c₀ (act γ.1 τ) = un l c₀ τ)
def PlaceConditionsTransport : Prop := ∀ g M (E F : Type) [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) l v v' (ω z : E)
  (U U' : SymplecticIntVec g → E) (t : ThetaNullType g M), ((O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧
  (ExistsLevelRelation ω U U' (O.comap ι) ↔ ExistsLevelRelation (ι ω) (ι ∘ U) (ι ∘ U') O) ∧
  (PP l v v' ω z U U' (O.comap ι) t ↔ PP l v v' (ι ω) (ι z) (ι ∘ U) (ι ∘ U') O t)
def Ord {n : ℕ} (r : ℝ) (y : Fin n → ℂ) (u₀ : ℂ) (O : ValuationSubring ℂ) : Prop := u₀ ∈ UpperHalfPlaneSet₃ ∧
  (∀ f, IsAnalyticIntegralOnRay r y f → f u₀ = 0 → ∀ u ∈ UpperHalfPlaneSet₃, f u = 0) ∧ ∀ f f' ρ ρ', IsAnalyticIntegralOnRay r y f → IsAnalyticIntegralOnRay r y f' → AsymptoticExpAtImInfty f ρ → AsymptoticExpAtImInfty f' ρ' →
    (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def lam {g M : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* Sp g) (l : ℕ) (v v' : MatrixTensorSquare₂ g ℤ) (κ : Sp g) (R : Γ) (γ : Γ) :
    ThetaNullType g M → Prop
  | .inl _ => DvdEntries l (AdjointTensor (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * AdjointTensor (ρ true γ * κ * (ρ false γ)⁻¹))
  | .inr _ => DvdEntries l (adT ((ρ false (γ * R * γ⁻¹)).1 - 1) * v - v * adT ((ρ false (γ * R * γ⁻¹)).1 - 1))
def PlaceAtBranch : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ t X (T : Fin (n + 1) → L) ξ
  (Y : ℕ) J 𝒮 (Γ : Subgroup (Sp (g + g))) ρ r y β (e l : ℕ) (R γ : Γ) (κ : Sp g) u₀ O v v', IsTranscendenceBasis ℚ T →
  (∀ i, ξ i ∈ IntegralClosureRat T) → IsOfThetaNullType I X ξ t → ξ I.z ≠ 0 → Cov I c₀ T ξ Y J 𝒮 Γ ρ → Branch 𝒮 r y β → Ord r y u₀ O →
  (β u₀).2 I.z ≠ 0 → l.Prime → M < l → 0 < e → (∀ u ∈ UpperHalfPlaneSet₃, β (u + e) = actF R.1 (β u)) →
  ((ρ false R).1 - 1) * ((ρ false R).1 - 1) = 0 → IsSymplecticLie ((ρ false R).1 - 1) →
  (t.isLeft → κ ∈ stab g M ∧ Cong 32 κ.1 1 ∧ ∃ b, thetaNull₂ M (sym b) c₀ ≠ 0 ∧ Lim (fun u => prV false (β u).1) b ∧
    Lim (fun u => prV true (β u).1) (actV κ b)) →
  (t.isLeft → ExistsLevelRelation ((β u₀).2 I.ζ) (un l c₀ (t1 (actF γ.1 (β u₀)))) (un l c₀ (t2 (actF γ.1 (β u₀)))) O) ∧
  (PP l v v' ((β u₀).2 I.ζ) ((β u₀).2 I.z) (un l c₀ (t1 (actF γ.1 (β u₀)))) (un l c₀ (t2 (actF γ.1 (β u₀)))) O t →
    lam ρ l v v' κ R γ t)
def FiniteOrbitUnionCount : Prop := ∀ (Ω : Type) [Finite Ω] (k K c : ℕ) (A : Fin k → Set Ω) (B : Set Ω),
  (∀ i i', A i = A i' ∨ Disjoint (A i) (A i')) → (∀ i, (B ∩ A i).ncard * K ≤ c * (A i).ncard) →
  (B ∩ ⋃ i, A i).ncard * K ≤ c * (⋃ i, A i).ncard
end SiegelZilberPink.SiegelHeightBound
