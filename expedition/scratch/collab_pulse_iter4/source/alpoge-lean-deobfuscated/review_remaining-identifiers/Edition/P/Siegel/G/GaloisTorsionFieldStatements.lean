/- Reading edition
States propositions about Galois-invariant definability, bounded generators and defining
matrices for torsion fields, and valuations along analytic curves. It also covers density
bounds on finite quotients and congruences for unipotent monodromy.
-/

import P.Siegel.G.GaloisReductionDefinitions
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def galoisClosedDescent : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (K : Subfield ℂ), Countable K →
  (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → ∀ p ∈ X, ∃ p', F.GaloisRelated X θ σ p p') → F.idealDefinedOver θ K X
def ThetaEquations : Prop := ∀ g M, logT g M → ∀ c₀ : LayeredIndex g M, ∃ 𝓔 : Finset (MvPolynomial (Option (LayeredIndex g M)) ℤ),
  (∀ τ ∈ siegelProof g, thetaConstantAtLevel M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    MvPolynomial.aeval (fun o : Option (LayeredIndex g M) => o.elim (ex (1 / (8 * M ^ 2))) (valueRatio M c₀ τ)) f = 0) ∧
  ∀ x : LayeredIndex g M → ℂ, (∀ f ∈ 𝓔, MvPolynomial.aeval (fun o : Option (LayeredIndex g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, IsCharacteristicCover T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ siegelProof g, thetaConstantAtLevel M τ c₀ ≠ 0 ∧ valueRatio M c₀ τ = x
def BoundedSeminormKernelGenerators : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  ImportedModel S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, HasPermutationExpansion f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def TypePreservedUnderSpecialization : Prop := ∀ g M m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : BoundedIndexData g M m) t, ImportedModel S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def BoundedDefiningMatrices : Prop := ∀ n q : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ diagonalEqualizer T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ FrobeniusProjectiveFiltration.indexWeight T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : AnalyticUniformization.DefiningMatrices (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    HasPermutationExpansion J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = complexify2 (shiftedRenamedPoly J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : integralClosureSubring T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      AnalyticUniformization.polyEvalAt (Q.P k) (netParams fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[baseKernel T] L) k, σ (b k) ≠ b k → ∃ x ∈ integralClosureSubring T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * intPolyEval T J) ^ i
def boundedRationalInteriorBall : Prop := ∀ (σ κ : Type) [Fintype σ] [Fintype κ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (ξ : κ → L) (φ₀ : integralClosureSubring T →+* ℂ), (∀ k, ξ k ∈ integralClosureSubring T) → ∀ W ∈ 𝓝 fun k => val φ₀ (ξ k),
    ∀ᶠ w in 𝓝 fun i => val φ₀ (T i), ∃ φ : integralClosureSubring T →+* ℂ, (∀ i, val φ (T i) = w i) ∧ (fun k => val φ (ξ k)) ∈ W
def PeriodRepresentationOfChartBounds : Prop := ∀ g M m n, logT g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, GaussianFiltrationData I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    RestrictsWithDiagonal I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = netParams (fun i => val ev (T i)) ∧ zilber_pink_main p.2 = τ ∧ symTrueBlock p.2 = τ' ∧ p.2.2 = S
def sourceThreeBounds : Prop := ∀ g M m n, logT g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  ImportedModel (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → RestrictsWithDiagonal I c₀ T ξ Y J 𝒮 Γ ρ → HasSubalgebraBound c Y 𝒮
def BoundedGeneratorsOfTorsionField : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition2 g L), ImportedModel (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.withinBounds I c₀ l ξ →
  (∀ k, G.ζ k ∈ integralHull T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ integralHull T ∧ 2 ^ g * N * G.U' a ∈ integralHull T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (baseKernel T) (Set.range x) ∧ ∀ i, diagonalEqualizer T (x i) (X ^ c) (2 ^ X ^ c)
def IsSpecialization4 {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : GeneralPosition2 g L) (c₀ : LayeredIndex g M) (l : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (φ : L → ℂ) (p : baseMultiplicity g n m) : Prop :=
  p.1 = netParams (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.IsSpecialization3 c₀ l φ (zilber_pink_main p.2) (symTrueBlock p.2)
def HomogeneousHeightComparison : Prop := ∀ g M m n, logT g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ integralClosureSubring T) → RestrictsWithDiagonal I c₀ T ξ Y J 𝒮 Γ ρ → Odd l → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 →
  ∃ G : GeneralPosition2 g L, G.withinBounds I c₀ l ξ ∧ IsSpecialization4 G c₀ l T ξ G.j p₀ ∧ (∀ p ∈ 𝒮, ∃ φ : integralClosureSubring T →+* ℂ, IsSpecialization4 G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) ∧
    ∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[baseKernel T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧
      IsSpecialization4 G c₀ l T ξ (fun a => G.j (σ a)) p
def BoundedProjectorRealization : Prop := ∀ g M m n, logT g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ) (G : GeneralPosition2 g L),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ integralClosureSubring T) → (∀ a, G.U a ∈ integralClosureSubring T ∧ G.U' a ∈ integralClosureSubring T) → RestrictsWithDiagonal I c₀ T ξ Y J 𝒮 Γ ρ →
  0 < l → G.withinBounds I c₀ l ξ → (∀ p ∈ 𝒮, ∃ φ : integralClosureSubring T →+* ℂ, IsSpecialization4 G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) →
  ∀ σ : L ≃ₐ[baseKernel T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, IsSpecialization4 G c₀ l T ξ (fun a => G.j (σ a)) p
open Classical in
def EmbeddingValuationEquidistribution : Prop := ∀ (n : ℕ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (E : IntermediateField (baseKernel T) L) [FiniteDimensional (baseKernel T) E] (O : ValuationSubring L) (I₀ : Finset (E →ₐ[baseKernel T] L)),
  FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O →
  (∀ ι, ι ∈ I₀ ↔ ∃ σ : L ≃ₐ[baseKernel T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = upper_companion E σ) →
  (∀ ι : E →ₐ[baseKernel T] L, ∃ ι₀ ∈ I₀, ∀ a, ι a ∈ O ↔ ι₀ a ∈ O) ∧
  ∀ B, IsSaturated2 O B → B.card * I₀.card = (B ∩ I₀).card * Module.finrank (baseKernel T) E
def isAlgebraicAlongCurve {d : Type} (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ) : Prop := AnalyticOnNhd ℂ f upperHalf ∧
  ∃ P : Polynomial (MvPolynomial (Option d) ℚ), P.Monic ∧ ∀ u ∈ upperHalf,
    P.eval₂ (MvPolynomial.aeval (upperRay r y u) : MvPolynomial (Option d) ℚ →ₐ[ℚ] ℂ).toRingHom (f u) = 0
def hasExpAsymptotic (f : ℂ → ℂ) (ρ : ℚ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun u => f u / ex (ρ * u)) (comap im atTop) (𝓝 c)
def AlgebraicFunctionHasExpOrder : Prop := ∀ (d : Type) [Fintype d] (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ), isAlgebraicAlongCurve r y f → (∃ u ∈ upperHalf, f u ≠ 0) →
  ∃ ρ : ℚ, 0 ≤ ρ ∧ hasExpAsymptotic f ρ
def GenericPointWithCuspValuation : Prop := ∀ (n : ℕ) (r : ℝ) (y : Fin n → ℂ), 0 < r → AlgebraicIndependent ℚ y → ∃ u₀,
  AlgebraicIndependent ℚ (upperRay r y u₀) ∧ ∃ O : ValuationSubring ℂ,
    FrobeniusProjectiveFiltration.Over (intPolyEval fun i => upperRay r y u₀ (finSuccEquiv n i)) (MvPolynomial.X 0) O ∧ u₀ ∈ upperHalf ∧
    (∀ f, isAlgebraicAlongCurve r y f → f u₀ = 0 → ∀ u ∈ upperHalf, f u = 0) ∧ ∀ f f' ρ ρ', isAlgebraicAlongCurve r y f → isAlgebraicAlongCurve r y f' → hasExpAsymptotic f ρ → hasExpAsymptotic f' ρ' →
      (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def GaloisConjugationStatement : Prop := ∀ g M, logT g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : LayeredIndex g M), ∀ τ ∈ siegelProof g, ∀ τ' ∈ siegelProof g, thetaConstantAtLevel M τ c₀ ≠ 0 →
  σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)) → (∀ c, σ (valueRatio M c₀ τ c) = valueRatio M c₀ τ' c) →
  ∃ u, GaloisCompatibleData σ τ τ' u ∧ CongruentMod (2 * M) (u (2 * M)) 1 ∧ ∃ k : ℕ, ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
    σ (modular_uniform_below_budget l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * modular_uniform_below_budget l c₀ τ' (u N *ᵥ a)
def BoundedDegreeAlgebraicRelations : Prop := ∀ g M m n, logT g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition2 g L), ImportedModel (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.withinBounds I c₀ l ξ →
  FiniteDimensional (baseKernel T) (G.K T ξ) ∧ Module.finrank (baseKernel T) (G.K T ξ) ≤ (X + l) ^ c
def AuxiliaryVanishing : Prop := ∀ g M m n, logT g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  Y J 𝒮 Γ ρ (l : ℕ) (G : GeneralPosition2 g L), GaussianFiltrationData I c₀ t τ τ' S X Z T ξ ev N → RestrictsWithDiagonal I c₀ T ξ Y J 𝒮 Γ ρ → l.Prime → Odd l →
  G.withinBounds I c₀ l ξ → SeparatedByPoints T (G.K T ξ) (T 0 * MvPolynomial.aeval T J)
def ModularDerivationStatement : Prop := ∀ g M m n, logT g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ r y β,
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ integralClosureSubring T) → RestrictsWithDiagonal I c₀ T ξ Y J 𝒮 Γ ρ → IsUpperRayLift 𝒮 r y β →
  (∀ i, isAlgebraicAlongCurve r y fun u => (β u).2 i) ∧ ∀ l : ℕ, 0 < l → ∀ a,
    isAlgebraicAlongCurve r y (fun u => modular_uniform_below_budget l c₀ (zilber_pink_main (β u)) a) ∧ isAlgebraicAlongCurve r y fun u => modular_uniform_below_budget l c₀ (symTrueBlock (β u)) a
def TaggedLimitProperty : Prop := ∀ g M m n, logT g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (Y : ℕ) J 𝒮 Γ ρ r y k β remaining_condition R, GaussianFiltrationData I c₀ t τ τ' S X Z T ξ ev N → RestrictsWithDiagonal I c₀ T ξ Y J 𝒮 Γ ρ →
  ParabolicData (complexify2 (shiftedRenamedPoly J)) 𝒮 Γ ρ Y r y k β remaining_condition R → ∀ i, (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) →
  (t.isLeft → ∃ κ ∈ diagonal_equalizer_stable g M, CongruentMod 32 κ.1 1 ∧ ∃ b, thetaConstantAtLevel M (sym b) c₀ ≠ 0 ∧ HasTaggedMatrixLimit (fun u => blockComponent3 false (β i u).1) b ∧
    HasTaggedMatrixLimit (fun u => blockComponent3 true (β i u).1) (act5 κ b)) ∧ (t.isRight → ρ false (R i) ≠ 1)
def QuotientDensityBound : Prop := ∀ (G Ω : Type) [Group G] [Finite Ω] (π : G → Ω) (lam : G → Prop) (B : Set Ω) (K c : ℕ)
  (H : Subgroup G) [H.Normal] [H.FiniteIndex], (∀ a b x, π a = π b → π (x * a) = π (x * b)) →
  (∀ a, ∀ h ∈ H, π (h * a) = π a) → (∀ a, π a ∈ B → lam a) → IsSpanQuotient K c lam →
  (B ∩ Set.range π).ncard * K ≤ c * (Set.range π).ncard
def UnipotentMonodromyCongruence : Prop := ∀ g M, logT g M → ∀ (c₀ : LayeredIndex g M) (τ : ℂ → CoordinateFamily g) (z : ℂ → ℂ) (R : SubFamily g) (e l : ℕ) (s₀ : ℚ) (N : MatrixFamily g ℤ)
  (s : ℤ), l.Prime → M < l → 0 < e → R ∈ diagonal_equalizer_stable g M → CongruentMod 4 R.1 1 → (R.1 - 1) * (R.1 - 1) = 0 → IsInfinitesimallySymplectic (R.1 - 1) →
  (∀ u ∈ upperHalf, τ u ∈ siegelProof g ∧ thetaConstantAtLevel M (τ u) c₀ ≠ 0 ∧ τ (u + e) = act2 R.1 (τ u) ∧ z (u + e) = z u) →
  hasExpAsymptotic z s₀ → placeDividesInt l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) →
  (∀ a, ∃ (η : AuxVar2 g) (D k : ℕ) (q : ℚ), 0 < D ∧ hasExpAsymptotic (fun u => modular_uniform_below_budget l c₀ (τ u) ((4 : ℤ) • a + (2 * l : ℤ) • η)) q ∧
    D * q = k * s₀ ∧ IsLevelCongruent l N s a D k) → ∃ b : ℤ, placeDividesInt l (s • (R.1 - 1) - b • N)
def jacobianIdentity : Prop := ∀ g (y : SymplecticIndex g → ℚ), AnalyticOnNhd ℂ (fun v : Point3 g => exceptionRateNNReal (sym v) y) (AnalyticUniformization.heightSubmodule g)
def BoundedThetaActionMatrices : Prop := ∀ g M, logT g M → ∀ (c₀ : LayeredIndex g M) (γ : SubFamily g), γ ∈ diagonal_equalizer_stable g M → CongruentMod 4 γ.1 1 → CongruentMod (2 * M) γ.1 1 ∧
  ∃ k : ℕ, ∀ τ ∈ siegelProof g, thetaConstantAtLevel M τ c₀ ≠ 0 → thetaConstantAtLevel M (act2 γ.1 τ) c₀ ≠ 0 ∧ valueRatio M c₀ (act2 γ.1 τ) = valueRatio M c₀ τ ∧
    ∀ l : ℕ, 0 < l → (∀ a, modular_uniform_below_budget l c₀ τ a = ex (1 / (8 * M ^ 2)) ^ k * modular_uniform_below_budget l c₀ (act2 γ.1 τ) (γ.1 *ᵥ a)) ∧
      (CongruentMod (32 * l ^ 2 * M ^ 2) γ.1 1 → modular_uniform_below_budget l c₀ (act2 γ.1 τ) = modular_uniform_below_budget l c₀ τ)
def CoordinateDenominatorBound : Prop := ∀ g M (E F : Type) [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) l v v' (ω z : E)
  (U U' : AuxVar2 g → E) (t : IsPrimrecBoundedIndex g M), ((O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧
  (liftExists4 ω U U' (O.comap ι) ↔ liftExists4 (ι ω) (ι ∘ U) (ι ∘ U') O) ∧
  (SubmoduleModel l v v' ω z U U' (O.comap ι) t ↔ SubmoduleModel l v v' (ι ω) (ι z) (ι ∘ U) (ι ∘ U') O t)
def IsAdaptedPoint {n : ℕ} (r : ℝ) (y : Fin n → ℂ) (u₀ : ℂ) (O : ValuationSubring ℂ) : Prop := u₀ ∈ upperHalf ∧
  (∀ f, isAlgebraicAlongCurve r y f → f u₀ = 0 → ∀ u ∈ upperHalf, f u = 0) ∧ ∀ f f' ρ ρ', isAlgebraicAlongCurve r y f → isAlgebraicAlongCurve r y f' → hasExpAsymptotic f ρ → hasExpAsymptotic f' ρ' →
    (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def lam {g M : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* SubFamily g) (l : ℕ) (v v' : TensorMatrix g ℤ) (κ : SubFamily g) (R : Γ) (γ : Γ) :
    IsPrimrecBoundedIndex g M → Prop
  | .inl _ => placeDividesInt l (adjointKron (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * adjointKron (ρ true γ * κ * (ρ false γ)⁻¹))
  | .inr _ => placeDividesInt l (adTensor ((ρ false (γ * R * γ⁻¹)).1 - 1) * v - v * adTensor ((ρ false (γ * R * γ⁻¹)).1 - 1))
def LocalStructure3 : Prop := ∀ g M m n, logT g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : BoundedIndexData g M m) c₀ t X (T : Fin (n + 1) → L) ξ
  (Y : ℕ) J 𝒮 (Γ : Subgroup (SubFamily (g + g))) ρ r y β (e l : ℕ) (R γ : Γ) (κ : SubFamily g) u₀ O v v', IsTranscendenceBasis ℚ T →
  (∀ i, ξ i ∈ integralClosureSubring T) → Is I X ξ t → ξ I.z ≠ 0 → RestrictsWithDiagonal I c₀ T ξ Y J 𝒮 Γ ρ → IsUpperRayLift 𝒮 r y β → IsAdaptedPoint r y u₀ O →
  (β u₀).2 I.z ≠ 0 → l.Prime → M < l → 0 < e → (∀ u ∈ upperHalf, β (u + e) = actFiber R.1 (β u)) →
  ((ρ false R).1 - 1) * ((ρ false R).1 - 1) = 0 → IsInfinitesimallySymplectic ((ρ false R).1 - 1) →
  (t.isLeft → κ ∈ diagonal_equalizer_stable g M ∧ CongruentMod 32 κ.1 1 ∧ ∃ b, thetaConstantAtLevel M (sym b) c₀ ≠ 0 ∧ HasTaggedMatrixLimit (fun u => blockComponent3 false (β u).1) b ∧
    HasTaggedMatrixLimit (fun u => blockComponent3 true (β u).1) (act5 κ b)) →
  (t.isLeft → liftExists4 ((β u₀).2 I.ζ) (modular_uniform_below_budget l c₀ (zilber_pink_main (actFiber γ.1 (β u₀)))) (modular_uniform_below_budget l c₀ (symTrueBlock (actFiber γ.1 (β u₀)))) O) ∧
  (SubmoduleModel l v v' ((β u₀).2 I.ζ) ((β u₀).2 I.z) (modular_uniform_below_budget l c₀ (zilber_pink_main (actFiber γ.1 (β u₀)))) (modular_uniform_below_budget l c₀ (symTrueBlock (actFiber γ.1 (β u₀)))) O t →
    lam ρ l v v' κ R γ t)
def UnionDensityBound : Prop := ∀ (Ω : Type) [Finite Ω] (k K c : ℕ) (A : Fin k → Set Ω) (B : Set Ω),
  (∀ i i', A i = A i' ∨ Disjoint (A i) (A i')) → (∀ i, (B ∩ A i).ncard * K ≤ c * (A i).ncard) →
  (B ∩ ⋃ i, A i).ncard * K ≤ c * (⋃ i, A i).ncard
end Siegel2.uniformHeightOrSubspace
