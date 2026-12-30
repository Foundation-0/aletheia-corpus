import ZilberPink.Siegel.HeightBound.EquationStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat HasPolyHouseBound PS)
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def FreenessAtLevelFourPrime : Prop := ∀ g (l : ℕ), l.Prime → Odd l → ∀ τ ∈ siegel g, ∀ (s κ : ℂ) (O : ValuationSubring ℂ) (a b : Mat g ℤ),
  O.valuation (2 * l : ℂ) = 1 → O.valuation κ = 1 → Good O.valuation l (fun x => s * uC (2 * l) τ x) →
  CongPlusMinusOne 32 a → CongPlusMinusOne 32 b → Cong (32 * l ^ 2) (aᵀ * J (Fin g) ℤ * a) (J (Fin g) ℤ) →
  Cong (32 * l ^ 2) (bᵀ * J (Fin g) ℤ * b) (J (Fin g) ℤ) →
  (∀ x, O.valuation (s * uC (2 * l) τ (a *ᵥ x) - κ * (s * uC (2 * l) τ (b *ᵥ x))) < 1) →
  Cong (32 * l) a b ∨ Cong (32 * l) a (-b)
def MarkingFixesProjector : Prop := ∀ g σ (τ : Pt g) u (𝔥 : Lie g) N₀ v, Mark σ τ τ u → CongPlusMinusOne 4 (u 4) → Adm' 𝔥 τ → IsProj 𝔥 N₀ v →
  ∀ N : ℕ, 0 < N → ∀ A B : Mat g ℤ, Cong N (u N * A) (B * u N) → Cong N (u N * app v A) (app v B * u N)
def MarkingConjugateProjector : Prop := ∀ g M m, IsGoodLevelWithMarking g M → ∀ (I : Idx g M m) c₀ a τ τ' (S : Fin m → ℂ) X (𝔥 : Lie g) N₀ v (l : ℕ),
  IsThetaPointOfPair I c₀ τ τ' S → IsOfThetaNullType I X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → Adm' 𝔥 τ → IsProj 𝔥 N₀ v → l.Prime → Odd l →
  ∃ v', ∀ (O : ValuationSubring ℂ) σ, O.valuation (M * l : ℂ) = 1 → (∀ i, S i ∈ O) → Ine O σ →
    (∀ c, σ (S (I.u c)) = S (I.u' c)) → MM l v v' (S I.ζ) (S I.z) (un l c₀ τ) (un l c₀ τ') O (.inl a : ThetaNullType g M)
def TameInertiaMarking : Prop := ∀ g M, IsGoodLevelWithMarking g M → ∀ (c₀ : LevelCharacteristic g M) (τ : Pt g) (k : Fld) (𝔥 : Lie g) N₀ v (l a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 → Adm' 𝔥 τ → IsProj 𝔥 N₀ v → l.Prime → M + 2 * g < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N s, ¬ (l : ℤ) ∣ s ∧ IsSkewCommutingMod l v N ∧ ∀ a η D j, HasValuationSlope l z (un l c₀ τ) O a η D j → QuadraticOrderCongruence l N s a D j
def MarkedPlaceCondition : Prop := ∀ g M m n, IsGoodLevelWithMarking g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : Idx g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : Gen g L) v v' (w : ValuationSubring ℂ) (O : ValuationSubring L), Dat I c₀ t τ τ' S X Z T ξ ev N →
  l.Prime → Odd l → G.Ok I c₀ l ξ → G.SpecializesSystemTo c₀ l (val ev) τ τ' → S I.z ≠ 0 → w.valuation (2 * N : ℂ) = 1 → (∀ i, S i ∈ w) →
  MM l v v' (S I.ζ) (S I.z) (un l c₀ τ) (un l c₀ τ') w t → ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) O →
  O.valuation (ξ I.z) < 1 → Thru T (G.K T ξ) ev w O → (t.isLeft → ExistsLevelRelation (ξ I.ζ) G.U G.U' O) →
  PP l v v' (ξ I.ζ) (ξ I.z) G.U G.U' O t
def LocalDivisionAtPlace : Prop := ∀ m n (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : Fin (n + 1) → L) ξ ev N (i₀ : Fin m) (Q : MvPolynomial (Fin m) ℤ)
  (E : IntermediateField (K0 T) L) [FiniteDimensional (K0 T) E] (O : ValuationSubring L) (w : ValuationSubring ℂ)
  (ψ : L) (M₀ : ℕ), Model S X Z T ξ ev N → T 0 = ξ i₀ * MvPolynomial.aeval ξ Q → ξ i₀ ∈ E → ψ ∈ E → ψ ∈ AZ T →
  ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) O → w.valuation (N : ℂ) = 1 → (∀ i, S i ∈ w) →
  (∀ σ : L ≃ₐ[K0 T] L, O.valuation (σ (ξ i₀)) < 1 → Thru T E ev w (pl O σ) →
    O.valuation (σ ψ) ≤ O.valuation (T 0) ^ M₀) → w.valuation (val ev ψ) ≤ w.valuation (S i₀) ^ M₀
def NormProductFormula : Prop := ∀ (k : Fld) [NumberField k] (κ : Type) [Fintype κ] (y : κ → k) (z : k) (x : ℂ) (D M₀ : ℕ) (B : ℝ)
  (𝒬 : Finset ℕ), x ≠ 0 → IsAlgebraic ℚ x → 1 ≤ B →
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (y i : ℂ) ≤ γ) → O.valuation x ≤ γ ^ D) →
  (∀ (σ : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖σ (y i)‖ ≤ ρ) → ‖σ x‖ ≤ B * ρ ^ D) →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ w.valuation z < 1 ∧
    ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → O.valuation x ≤ O.valuation (z : ℂ) ^ M₀) →
  M₀ * ∑ p ∈ 𝒬, Real.log p ≤ Module.finrank ℚ k * Real.log B + D * Height.logHeight fun o : Option κ => o.elim 1 y
def FunctionValuesHouseBound : Prop := ∀ m (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) X Z (T : σ → L) ξ ev N (ψ : L) (D : ℕ) (B : ℝ),
  Model S X Z T ξ ev N → 1 ≤ B → HasPolyHouseBound T ψ D B → ((∀ i, IsAlgebraic ℚ (S i)) → IsAlgebraic ℚ (val ev ψ)) ∧
  (∀ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 ≤ γ → (∀ i, O.valuation (S i) ≤ γ) →
    O.valuation (val ev ψ) ≤ γ ^ (X * D)) ∧
  ∀ (s : ℂ ≃+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖s (S i)‖ ≤ ρ) → ‖s (val ev ψ)‖ ≤ B * 2 ^ (X * D) * ρ ^ (X * D)
def SmallPrimeNotDividing : Prop := ∃ c : ℕ, ∀ Y Nb : ℕ, 2 ≤ Y → 0 < Nb → Nb ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ Nb
def DiscriminantRamifiedPrimesBound : Prop := ∃ c : ℕ, ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p
def RamifiedPrimeInertia : Prop := ∀ (k : Fld) [NumberField k] (p : ℕ), p.Prime → (p : ℤ) ∣ NumberField.discr k →
  ∃ O σ, O.valuation (p : ℂ) < 1 ∧ Ine O σ ∧ ∃ a ∈ k, σ a ≠ a
def ConjugateValuations : Prop := ∀ (k : Fld) [NumberField k] (O O' : ValuationSubring ℂ) σ,
  O.comap (algebraMap k ℂ) = O'.comap (algebraMap k ℂ) → Ine O σ →
  ∃ σ', Ine O' σ' ∧ ∀ a ∈ k, σ a ∈ k → σ' a = σ a
def HighVanishingPrimesBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (x : k) (A : ℕ) (𝒬 : Finset ℕ), x ≠ 0 →
  (∀ p ∈ 𝒬, p.Prime ∧ ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧
    w.valuation x ≤ w.valuation π ^ A) → A * ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight₁ x
def HeightChangeOfField : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (κ : Type) [Fintype κ]
  (y : κ → k), (∀ φ : k →+* k', Height.logHeight (φ ∘ y) ≤ Module.finrank ℚ k' * Height.logHeight y) ∧
  (∀ i j, Height.logHeight₁ (y i / y j) ≤ Height.logHeight y) ∧
  (Height.logHeight fun o : Option κ => o.elim 1 y) ≤ ∑ i, Height.logHeight₁ (y i)

def LevelFieldPlacesOfParts : Prop := SmallIdealOrFewTranslates → CoveringSheetThroughPoint → ArithmeticSizeEstimate → ThetaSystemHouseBound → GenericSystemSpecialisation → RelationIdealOfValues → DecompositionGroupFraction → PeriodicAlgebraicAsymptotic → PU2 → EmbeddingCountDegreeBound → AutFixesOfCongruent → BranchCoordinates → LimitsAtCusp → FiniteOrbitAverage → FiniteOrbitUnionCount →
  StabiliserThetaAction → PlaceConditionsTransport → PlaceAtBranch → AxSchanuelOnArc.J2 → AxSchanuelOnArc.J2g → AxSchanuelOnArc.C2b → LevelFieldPlaceProportion
def ClassesOfParts : Prop := ScaleAuxiliaryFunction.ScaleBaseChange → ScaleAuxiliaryFunction.AuxiliaryFunctionExists → ScaleAuxiliaryFunction.MinpolyConstantTermBound → ThetaRelationHeightBound → LevelFieldPlaceProportion → ThetaSystemHouseBound → EmbeddingCountDegreeBound → MarkedPlaceCondition → LocalDivisionAtPlace → FunctionValuesHouseBound → NormProductFormula → SmallPrimeNotDividing → OneClassBound
def RadicalBoundOfParts : Prop := OneClassBound → MarkingConjugateProjector → TameInertiaMarking → ConjugateValuations → HighVanishingPrimesBound → HeightChangeOfField → T0 → L5 → SiegelNullsSystem → FewRamifiedPrimesOrSmallIdeal
def HT_of : Prop := ExistsLevelQuarterTransversals → GaloisMarkingExists → MumfordTateComplexityBound.EST → ThetaHeightInequality → DiscriminantRamifiedPrimesBound → RamifiedPrimeInertia → FewRamifiedPrimesOrSmallIdeal → MumfordTateComplexity.F3 → TightHullExists → MumfordTateComplexityBound.ThetaHouseBound
end SiegelZilberPink.SiegelHeightBound
