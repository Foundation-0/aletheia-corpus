/- Reading edition
States the propositions used in the finiteness argument, including analytic disc charts,
chains, period-domain equivalences, unipotent monodromy, lattice and bracket dichotomies,
and the implications that assemble them into the final height statement.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart2
import P.Siegel.R.ReductionDependencyStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates
open Matrix Complex PureShimura2.Datum2 PureShimura2.H Filter Topology Metric
open MvPolynomial (eval)
open Siegel2.uniformHeightOrSubspace (Control RelChain IsWellSeparated hPrimeCase valuation_condition_algebraic_iff IsMaximalFiber IsHeightBounded3 complexify2 upperRay IsShortProduct IsSpanQuotient IsAffineModFour placeDividesInt)
open Siegel2.AnalyticUniformization (upperHalf)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
variable {g : ActionDatum} {D : Datum2}
structure SubmoduleReindexing (g : ActionDatum) where
  c : ℂ
  R : ℝ
  β : ℂ → Point3 g
def SubmoduleReindexing.IsAnalyticDisc (a : SubmoduleReindexing g) : Prop := 0 < a.R ∧ AnalyticOnNhd ℂ a.β (ball a.c a.R) ∧ Set.MapsTo a.β (ball a.c a.R) g.X
def SubmoduleReindexing.modularAction (γ : SubFamily g) (a : SubmoduleReindexing g) : SubmoduleReindexing g := ⟨a.c, a.R, act5 γ ∘ a.β⟩
def IntegralAdjoints (a b : SubmoduleReindexing g) : Prop := a.IsAnalyticDisc ∧ b.IsAnalyticDisc ∧ ‖a.c - b.c‖ ≤ min a.R b.R / 10 ∧ |a.R - b.R| ≤ ‖a.c - b.c‖ ∧
  Set.EqOn a.β b.β (ball a.c a.R ∩ ball b.c b.R)
def AnalyticDiscChainCover : Prop := ∃ C : ℕ, ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h Δ : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)) (b o : d → ℂ) (ρ Y : ℝ), IsEquivariantSheetCover h S Γ → IsPreconnected S → (∀ o, eval o Δ ≠ 0 → IsMaximalFiber h b o) → eval o Δ ≠ 0 →
  (hPrimeCase h b o).Finite → (hPrimeCase h b o).Nonempty → IsWellSeparated (hPrimeCase h b o) ρ → 1 ≤ Y → ((hPrimeCase h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  IsFiniteUpToGroup Y S Γ → (∃ q, (b, q) ∈ S) → ∃ (a : SubmoduleReindexing g) (k : ℕ), a.IsAnalyticDisc ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧ Submonoid.closure {γ : Γ | RelChain IntegralAdjoints k a (a.modularAction γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', RelChain IntegralAdjoints k a a' ∧ a'.β a'.c = act5 γ q.1
def algebraicPeriodicity : Prop := ∀ (g : ActionDatum) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (ParameterFiberPair g (Option d) e))
  (Γ : Subgroup (SubFamily g)) (X r : ℝ) (y : d → ℂ), IsEquivariantSheetCover h S Γ → IsFiniteUpToGroup X S Γ → (∀ u ∈ upperHalf, eval (upperRay r y u) h ≠ 0) →
  (∀ u ∈ upperHalf, ∀ q, (upperRay r y u, q) ∈ S → ∃ β, IsUpperRayLift S r y β ∧ β u = q) ∧
    ∀ β, IsUpperRayLift S r y β → (∀ β', IsUpperRayLift S r y β' → ∀ γ ∈ Γ, β' I = actFiber γ (β I) → ∀ u ∈ upperHalf, β' u = actFiber γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ upperHalf, β (u + m) = actFiber T (β u)
def heightComparison3 : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ y ∈ D.X, (D.twistedKillingForm y).PosDef ∧ ∀ y' ∈ D.X, (ad D.L ℝ y *ᵥ y' = 0 → y = y') ∧
  ∀ κ, Eqv D κ y y' → (∀ γ ∈ D.level2 3, Eqv D κ (act2 γ y) (act2 γ y')) ∧ ∀ B, 2 ≤ B → κ ≤ B → ‖y‖ ≤ B → ‖y'‖ ≤ B ^ c ∧
    ∀ γ ∈ D.level2 3, y' = act2 γ y → Control (B ^ c) γ.1 ∧ Control (B ^ c) (γ⁻¹).1
def PolyGrowthCongruentIsUnipotent : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ) (c : ℕ), placeDividesInt 4 (T - 1) →
  (∀ n : ℕ, Control (C * (n + 1) ^ c) (T ^ n)) → IsNilpotent (T - 1) ∧ (c = 0 → T = 1)
def periodicCurveStatement : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ (m : ℕ) (β : ℂ → Vec2 D.n ℝ) (T : D.level2 3), Set.MapsTo β upperHalf D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) upperHalf → 0 < m → sameValueAt 4 T.1.1 1 → (∀ u ∈ upperHalf, β (u + m) = act2 T.1 (β u)) →
  IsNilpotent (T.1.1 - 1) ∧ (T = 1 → ∃ b, HasTaggedMatrixLimit D β b) ∧ (SourceCodeIndex D β → T = 1) ∧ Eqv D ((m + 2) ^ c) (β I) (act2 T.1 (β I)) ∧
    ∀ b, HasTaggedMatrixLimit D β b → Eqv D ((m + 2) ^ c) (β I) b
def periodicCurveChain : Prop := F.CanonicalHeights2 → FunctionalTranscendence.PeriodCoordinateTopology → AnalyticDiscDistortionBound → heightComparison3 → PolyGrowthCongruentIsUnipotent → periodicCurveStatement
def toReal2 {n : ℕ} (y : SquareMatrix n ℤ) : SquareMatrix n ℝ := y.map Int.cast
def realSpan3 {n : ℕ} (Λ : Set (SquareMatrix n ℤ)) : Submodule ℝ (SquareMatrix n ℝ) := Submodule.span ℝ (toReal2 '' Λ)
def DomainSizeBound (a b : Vec2 D.n ℝ) : Module.End ℝ (SquareMatrix D.n ℝ) := LinearMap.mulLeft ℝ (ad D.L ℝ a) - LinearMap.mulRight ℝ (ad D.L ℝ b)
def Stab {n : ℕ} (φ : Module.End ℝ (SquareMatrix n ℝ)) (Λ : Set (SquareMatrix n ℤ)) : Prop := ∀ y ∈ realSpan3 Λ, φ y ∈ realSpan3 Λ
section
variable {G : Type} [Group G]
def IsInvariant3 (σ σ' : G →* D.level2 3) (Λ : Set (SquareMatrix D.n ℤ)) : Prop := ∀ γ, ∀ y ∈ Λ, (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 ∈ Λ
structure StructuralData (ρ : Bool → G →* D.level2 3) (𝒯 : Set (Bool → Vec2 D.n ℝ)) : Prop where
  mem : ∀ τ ∈ 𝒯, (∀ j, τ j ∈ D.X) ∧ ∀ γ, (fun j => act2 (ρ j γ).1 (τ j)) ∈ 𝒯
  conn : IsPreconnected 𝒯
  four : ∀ j γ, sameValueAt 4 (ρ j γ).1.1 1
  key : ∀ i j Λ, IsInvariant3 (ρ j) (ρ i) Λ → ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, Stab (DomainSizeBound (τ j - τ' j) (τ i - τ' i)) Λ
  split : ∃ Z, (∀ γ, act2 (ρ false γ).1 Z = Z) ∧ ∀ Λ, IsInvariant3 (ρ false) (ρ false) Λ → ∀ τ ∈ 𝒯, Stab (DomainSizeBound (τ false - Z) (τ false - Z)) Λ
def Core (σ : G →* D.level2 3) (v : SquareMatrix D.n ℤ) (y : Vec2 D.n ℝ) : Prop :=
  ∃ x, (∀ γ, DomainSizeBound (act2 (σ γ).1 x) (act2 (σ γ).1 x) (toReal2 v) = 0) ∧ ad D.L ℝ y *ᵥ x ≠ 0
def TaggedSlotIndex (σ : G →* D.level2 3) (A : Set G) (B : ℝ) : Prop := ∀ a ∈ A, Control B (σ a).1.1 ∧ Control B (σ a)⁻¹.1.1
end
def weightPairs {d e : Type} (R : pairConsistencyIndicator D g) (S : Set (ParameterFiberPair g d e)) : Set (Bool → Vec2 D.n ℝ) :=
  closure ((fun p j => R.pt j p.2.1) '' S) ∩ {τ | ∀ j, τ j ∈ D.X}
def taggedConsistencyRows (R : pairConsistencyIndicator D g) (Γ : Subgroup (SubFamily g)) (j : Bool) : Γ →* D.level2 3 := (R.ρ j).comp Γ.subtype
def GradedFamilyAuxiliaryData : Prop := ∀ (D : Datum2) (g : ActionDatum) (R : pairConsistencyIndicator D g) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e)) Γ,
  IsEquivariantSheetCover h S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, sameValueAt 4 (R.ρ j γ).1.1 1) → StructuralData (taggedConsistencyRows R Γ) (weightPairs R S)
def mainChain : Prop := F.CanonicalHeights2 → F.SpecialLieStructure → F.MinimalLieDomainProperties → F.LieDomainTransportByIsomorphism → F.hTwoLeC → FunctionalTranscendence.PeriodCoordinateTopology → EntrywiseAnalyticAt.polynomialGrowthOfAnalyticDiscs → FunctionalTranscendence.KeyVanishingStatement → ConnectedCoverTranscendence → GradedFamilyAuxiliaryData
def ForAllGradedFamilies (P : ∀ (D : Datum2) (_ : ℕ) (G : Type) [Group G], (Bool → G →* D.level2 3) → Set (Bool → Vec2 D.n ℝ) → Set G → ℝ → Prop) : Prop :=
  ∀ D : Datum2, ∃ c : ℕ, ∀ (G : Type) [Group G] ρ 𝒯 A B, StructuralData ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → P D c G ρ 𝒯 A B
def QuadraticFieldExtensionBound : Prop := ∀ n, ∃ c : ℕ, ∀ (G : Type) [Group G] (y : G → SquareMatrix n ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → IsAffineModFour y → 2 ≤ B → (∀ k γ, IsShortProduct A k γ → Control (B ^ (k + 1)) (y γ)) →
  ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∀ φ : SquareMatrix n ℤ →+ SquareMatrix n (ZMod l),
    (∀ γ, φ (y γ) = 0) ∨ IsSpanQuotient K c fun γ => φ (y γ) = 0
def SpanCongruenceBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* D.level2 3) (A : Set G) (y : SquareMatrix D.n ℤ) (B : ℝ), 2 ≤ B →
  Control B y → TaggedSlotIndex σ A B → TaggedSlotIndex σ' A B → let o := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1
  (∀ k γ, IsShortProduct A k γ → Control ((B ^ c) ^ (k + 1)) (o γ) ∧ TaggedSlotIndex σ {γ} ((B ^ c) ^ (k + 1))) ∧ ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧
    (∀ i, IsShortProduct A c (w i)) ∧ LinearIndependent ℝ (fun i => toReal2 (o (w i))) ∧ ∀ γ ∈ Submonoid.closure A, toReal2 (o γ) ∈ realSpan3 (Set.range (o ∘ w))
def BoundedInvariantProjector : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ U y N v, D.TorsionMatrixCompatibility U y → D.IsCellProjection U N v → (∀ B, 2 ≤ B → ‖y‖ ≤ B → Control (N * B ^ c) v) ∧
  (∀ x, DomainSizeBound x x (toReal2 v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat a ∈ project2 U) ∧
  ∀ γ ∈ D.level2 3, D.IsCellProjection (U.map (castMap2 γ).mulVecLin) N (γ.1 * v * (γ⁻¹).1)
def LatticeCommutantBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → SquareMatrix D.n ℤ) (B : ℝ), D.TorsionMatrixCompatibility U y → D.IsCellProjection U N v → 2 ≤ B →
  (N : ℝ) ≤ B → (∀ i, Control B (x i)) → LinearIndependent ℝ (fun i => toReal2 (x i)) → Stab (DomainSizeBound y y) (Set.range x) →
  (∀ z ∈ realSpan3 (Set.range x), Commute z (toReal2 v)) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, Commute (gatherAt l (x i)) (gatherAt l v)) → l ∣ m
def periodBound : Prop := ForAllGradedFamilies fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.TorsionMatrixCompatibility U (s false) → D.IsCellProjection U N v → (N : ℝ) ≤ B → TaggedSlotIndex (ρ false) A B →
  (TaggedSlotIndex (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l v', (∀ γ, gatherAt l (ρ true γ * (ρ false γ)⁻¹).1.1 * gatherAt l v = v' * gatherAt l (ρ true γ * (ρ false γ)⁻¹).1.1) → l ∣ m) ∧
  ∀ T, Control B (ρ false T).1.1 → ρ false T ≠ 1 → Core (ρ false) v (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l, (∀ γ, Commute (gatherAt l (ρ false (γ * T * γ⁻¹)).1.1) (gatherAt l v)) → l ∣ m
def CoreDichotomyReduction : Prop := F.CanonicalHeights2 → heightComparison3 → PolyGrowthCongruentIsUnipotent → SpanCongruenceBound → LatticeCommutantBound → periodBound
def LieEnvelopeDimensionCondition : Prop := ForAllGradedFamilies fun D c _ _ ρ 𝒯 _ B => ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯, ∀ U N v U' (N' : ℕ), IsSubalgebraAdmissible D U (s false) → D.IsCellProjection U N v →
  Core (ρ false) v (s false) → IsSubalgebraAdmissible D U' (τ false) → D.PrimePowerOrbitLocalSpec U' N' → (N' : ℝ) ≤ B → D.TorsionMatrixCompatibility U' (s false) → Small2 D (s false) (B ^ c)
def LieEnvelopeReduction : Prop := F.CanonicalHeights2 → F.SpecialLieStructure → F.SubvarietyBasicProperties → F.MinimalLieDomainProperties → F.BlockLieProducts → BoundedInvariantProjector → LatticeIndexBound → LieEnvelopeDimensionCondition
def gramFH2 : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ z : SquareMatrix D.n ℝ, ∃ F : Bool → SquareMatrix D.n (MvPolynomial (Fin D.n) ℂ), ∀ y ∈ D.X,
  let f := fun b => (F b).map (eval (D.co D.y₀ y))
  (DomainSizeBound y y z = 0 → f = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → (Control μ z → ∀ b, Control (B ^ c * μ) (f b)) ∧
    (‖y‖ ≤ B → (∀ b, Control μ (f b)) → Control (B ^ c * μ) (DomainSizeBound y y z))
def VanishingPropagation : Prop := ForAllGradedFamilies fun _ c _ _ ρ 𝒯 A B => ∀ (η : ℝ) v, TaggedSlotIndex (ρ false) A B → Control B v → ∀ τ ∈ 𝒯, ‖τ false‖ ≤ B →
  DomainSizeBound (τ false) (τ false) (toReal2 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, IsShortProduct A c γ →
    Control η (DomainSizeBound (act2 (ρ false γ).1 (τ false)) (act2 (ρ false γ).1 (τ false)) (toReal2 v))) → ∀ τ' ∈ 𝒯, DomainSizeBound (τ' false) (τ' false) (toReal2 v) = 0
def VanishingReduction : Prop := F.CanonicalHeights2 → Siegel2.uniformHeightOrSubspace.LatticeSpanDenominatorBound → SpanCongruenceBound → VanishingPropagation
structure TaggedIndex (c₀ : ℕ) (R : pairConsistencyIndicator D g) (Γ : Subgroup (SubFamily g)) (𝒯 : Set (Bool → Vec2 D.n ℝ)) (A : Set Γ) (a : SubmoduleReindexing g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  weightedColumnBlocks : StructuralData (taggedConsistencyRows R Γ) 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.IsAnalyticDisc ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, (R.pt · (a.β t)) ∈ 𝒯
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, RelChain IntegralAdjoints k a (a.modularAction γ.1)
  exists_scheme_bound_of_orthogonality : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.KernelTestBounds (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def BoundedFrobeniusPrime : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ (g : ActionDatum) (R : pairConsistencyIndicator D g) k (a : SubmoduleReindexing g), a.IsAnalyticDisc →
  (∀ b, RelChain IntegralAdjoints k a b → b.IsAnalyticDisc ∧ ∀ t ∈ closedBall b.c (b.R / 2), ∀ j, Eqv D (2 ^ (c * (k + 1))) (R.pt j (a.β a.c)) (R.pt j (b.β t))) ∧
  ∀ (Γ : Subgroup (SubFamily g)) (A : Set Γ) m γ, (∀ δ ∈ A, RelChain IntegralAdjoints k a (a.modularAction δ.1)) → IsShortProduct A m γ → RelChain IntegralAdjoints (m * (k + 1) + 1) a (a.modularAction γ.1)
def boundedPrimeChain : Prop := AnalyticDiscDistortionBound → heightComparison3 → BoundedFrobeniusPrime
def MainReduction3 : Prop := ∀ (D : Datum2) c₀, ∃ c : ℕ, ∀ (g : ActionDatum) (R : pairConsistencyIndicator D g) Γ 𝒯 A a (Y : ℝ), TaggedIndex c₀ R Γ 𝒯 A a Y →
  ‖R.pt false (a.β 0)‖ ≤ Real.exp Y → ∃ τ ∈ 𝒯, ∃ (U : _) (N : ℕ), IsSubalgebraAdmissible D U (τ false) ∧ D.PrimePowerOrbitLocalSpec U N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, D.TorsionMatrixCompatibility U (τ' false)
def ReductionToMain : Prop := F.SpecialLieStructure → Siegel2.uniformHeightOrSubspace.ThreeCirclesBound → heightComparison3 → BoundedFrobeniusPrime → BoundedInvariantProjector → gramFH2 → VanishingPropagation → MainReduction3
def MainAssemblyReduction : Prop := F.CanonicalHeights2 → F.SpecialLieStructure → F.LieDomainTransportByIsomorphism → FunctionalTranscendence.recursive_bound_spec → Siegel2.uniformHeightOrSubspace.UniformStatement → Siegel2.uniformHeightOrSubspace.InducedHomFamilyExists → AnalyticDiscDistortionBound → AnalyticDiscChainCover → algebraicPeriodicity → heightComparison3 → periodicCurveStatement → GradedFamilyAuxiliaryData → QuadraticFieldExtensionBound → SpanCongruenceBound → BoundedInvariantProjector →
  periodBound → LieEnvelopeDimensionCondition → BoundedFrobeniusPrime → MainReduction3 → FinitenessStatement2
theorem hFourLe4 (ht : FinalTheoremReduction) (sz : ∀ S, ThetaRatioHeightBound S) (radius2 : SchemeConclusionFromPrimeFamilies) (overflow_le_bucket_capacity : F.SpecialLieStructure) (x_of_ground_relation_and_m : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (cls : SchemeClassFromZeroBound) (s1 : ResidueSubspaceFamily true) (s2 : ResidueSubspaceFamily false)
    (isActiveSlot : CellCommutationForAllSchemes) (powAct : GaloisTransportOfLieDomains) (commutatorPreimage_eq : StabilizerFixesCentralizerModLevel) (scaleChain : ∀ S, uniformCoordinateSystemBound S) (S : Scheme2) (e : uniformKernelLevelBound S) : uniformHeightOrSubspace S :=
  ht S (sz S) (radius2 overflow_le_bucket_capacity x_of_ground_relation_and_m cls s1 s2 S (isActiveSlot overflow_le_bucket_capacity powAct commutatorPreimage_eq S) (scaleChain S) e)
end PureShimura2.FinitenessEstimates
