/- Reading edition
States path lifting, local section, generic direction and fiber connectivity properties
for covering sets over polynomial complements, plus assembly implications yielding bounded
chains of overlapping analytic discs generating monodromy.
-/

import P.Siegel.S.SiegelChainAndBlockDefinitions
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
abbrev UnitInterval := unitInterval

def LiftUniqueness : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → StepFiber g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def AnalyticLiftStatement : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → StepFiber g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def ReductionImplication3 : Prop := AnalyticUniformization.AnalyticLiftingUpperHalfPlane → AnalyticLiftStatement
def tracedHeight : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ)),
  ApproximableFamily h S → (∀ (f : C(UnitInterval, d → ℂ)) q, (∀ t, eval (f t) h ≠ 0) → (f 0, q) ∈ S →
      ∃ c : C(UnitInterval, Φ), c 0 = q ∧ ∀ t, (f t, c t) ∈ S) ∧
    ∀ (H : C(UnitInterval × UnitInterval, d → ℂ)) (a c : C(UnitInterval, Φ)), (∀ x, eval (H x) h ≠ 0) → (∀ s, H (s, 1) = H (0, 1)) →
      a 0 = c 0 → (∀ s, (H (s, 0), a s) ∈ S) → (∀ t, (H (0, t), c t) ∈ S) →
      ∃ c' : C(UnitInterval, Φ), c' 0 = a 1 ∧ c' 1 = c 1 ∧ ∀ t, (H (1, t), c' t) ∈ S
def LiftingStatement5 : Prop := ∀ (P : Set ℂ) (ρ : ℝ), P.Finite → IsWellSeparated P ρ → ∃ r : ℂ → ℂ, ContinuousOn r Pᶜ ∧ r 0 = 0 ∧
  ∀ t, t ∉ P → r t ∈ squareThickening P ρ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s : ℝ) * t + s * r t ∉ P
def boundedWeightRealization : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b o o' : d → ℂ) (ρ : ℝ) (q q' : Φ), ApproximableFamily h S → (hPrimeCase h b o).Finite → IsWellSeparated (hPrimeCase h b o) ρ →
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ squareThickening (hPrimeCase h b o) ρ, t ∉ hPrimeCase h b ((1 - s) • o + s • o')) →
  JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q') → JoinedIn (valuation_condition_algebraic_iff S b o' (squareThickening (hPrimeCase h b o) ρ)) (0, q) (0, q')
def TracedHeightImplication : Prop := tracedHeight → LiftingStatement5 → boundedWeightRealization
def OrderDiscriminantBound : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b : d → ℂ), eval b h ≠ 0 →
  (∀ o, (hPrimeCase h b o).Finite ∧ (hPrimeCase h b o).ncard ≤ h.totalDegree) ∧ ∃ D : MvPolynomial d ℂ, D ≠ 0 ∧
    D.totalDegree ≤ 4 * (h.totalDegree + 1) ^ 2 ∧ ∀ o, eval o D ≠ 0 → IsMaximalFiber h b o
def TranscendenceStatement : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℂ) (b o₁ : d → ℂ), eval b h ≠ 0 →
  (∀ o, (hPrimeCase h b o).Finite) → IsMaximalFiber h b o₁ → ∃ ρ : ℝ, ∃ ε > 0, ∀ o ∈ ball o₁ ε, IsWellSeparated (hPrimeCase h b o) ρ ∧
    ∀ o' ∈ ball o₁ ε, ∀ t ∈ squareThickening (hPrimeCase h b o) ρ, t ∉ hPrimeCase h b o'
def GenericDirectionJoinedTransfer : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h D : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b : d → ℂ) (q q' : Φ), ApproximableFamily h S → eval b h ≠ 0 → (∀ o, eval o D ≠ 0 → IsMaximalFiber h b o) →
  ∀ o o', eval o D ≠ 0 → eval o' D ≠ 0 →
    JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q') → JoinedIn (valuation_condition_algebraic_iff S b o' Set.univ) (0, q) (0, q')
def GenericJoinedTransferAssembly : Prop := AnalyticUniformization.PolynomialComplementConnected → OrderDiscriminantBound → TranscendenceStatement → boundedWeightRealization → GenericDirectionJoinedTransfer
def BallComplementPreconnectedDense : Prop := ∀ (d : Type) [Fintype d] (D : MvPolynomial d ℂ) (b w : d → ℂ) (r : ℝ), D ≠ 0 →
  IsPreconnected (ball w r ∩ {x | eval (x - b) D ≠ 0}) ∧ Dense {x : d → ℂ | eval (x - b) D ≠ 0}
def LocalSectionJoinsBaseFiber : Prop := ∀ (d Φ : Type) [Fintype d] [TopologicalSpace Φ] (h : MvPolynomial d ℂ) (S : Set ((d → ℂ) × Φ))
  (b w : d → ℂ) (r : ℝ) (σ : (d → ℂ) → Φ), ApproximableFamily h S → eval b h ≠ 0 → 0 < r → ContinuousOn σ (ball w r) →
  (∀ x ∈ ball w r, (x, σ x) ∈ S) → ∃ q, ∀ᶠ x in 𝓝 w, JoinedIn (valuation_condition_algebraic_iff S b (x - b) Set.univ) (1, σ x) (0, q)
def LocalSectionJoinAssembly : Prop := tracedHeight → OrderDiscriminantBound → LocalSectionJoinsBaseFiber
def preservesIntegerVectors : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)) (b o : d → ℂ), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → IsPreconnected S → (∀ o, eval o D ≠ 0 → IsMaximalFiber h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q')
def FiberConnectivityAssembly : Prop := AnalyticUniformization.hJCube → AnalyticUniformization.CoverIsCoveringMap → GenericDirectionJoinedTransfer → BallComplementPreconnectedDense → LocalSectionJoinsBaseFiber → preservesIntegerVectors

def ZeroEstimates : Prop := ∀ (X Y : Type) (r : X → X → Prop) (r' : Y → Y → Prop) (k m : ℕ) (a b c : X),
  (k ≤ m → r b b → RelChain r k a b → RelChain r m a b) ∧ (RelChain r k a b → RelChain r m b c → RelChain r (k + m) a c) ∧
  ((∀ x y, r x y → r y x) → RelChain r k a b → RelChain r k b a) ∧ (r a b ↔ RelChain r 1 a b) ∧
  (∀ f : X → Y, (∀ x y, r x y → r' (f x) (f y)) → RelChain r k a b → RelChain r' k (f a) (f b)) ∧
  (RelChain (RelChain r k) m a b → RelChain r (m * k) a b)
def ProductModelCriterion : Prop := ∀ (P : Set ℂ) (a u : ℂ) (η L x : ℝ) (k : ℕ), P.Finite → P.Nonempty → ‖u‖ = 1 → 0 < η →
  (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im| ∧ ‖p - a‖ ≤ L) → 0 ≤ x → x ≤ L →
  100 * P.ncard * Real.log (2 + L / η) ≤ k → RelChain (IsNearPair P) k a (a + x * u)
def ProductCompatibility4 : Prop := ∃ C : ℕ, ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → IsWellSeparated P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ squareThickening P ρ → C * Y ^ 2 ≤ k → RelChain (IsNearPair P) k t 0
def principalModelReductionFromInputs : Prop := ZeroEstimates → ProductModelCriterion → ProductCompatibility4
def BlockStatementFamily : Prop := ∀ (G X : Type) [Group G] [MulAction G X] (r : X → X → Prop) (F thetaChar : Set X) (T : Finset X) (k : ℕ)
  (f₀ : X), (∀ x, r x x) → (∀ x y, r x y → r y x) → (∀ (γ : G) x y, r x y → r (γ • x) (γ • y)) →
  (∀ γ : G, ∀ f ∈ F, γ • f ∈ F) → (∀ x ∈ thetaChar, ∃ f ∈ F, RelChain r k x f) →
  (∀ f ∈ F, ∀ f' ∈ F, Relation.ReflTransGen (fun x y => r x y ∧ x ∈ thetaChar ∧ y ∈ thetaChar) f f') →
  (∀ f ∈ F, ∃ γ : G, γ • f ∈ T) → f₀ ∈ F →
  Submonoid.closure {γ : G | RelChain r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f₀)} = ⊤ ∧
    ∀ f ∈ F, ∃ γ : G, RelChain r ((2 * T.card + 1) * (2 * k + 1)) f₀ (γ • f)
def mainImplication : Prop := ZeroEstimates → BlockStatementFamily
def PathChainDecomposition : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)) (b o : d → ℂ), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → (hPrimeCase h b o).Finite → (hPrimeCase h b o).Nonempty →
  ∃ σ : ℂ × StepFiber g e → ℂ → StepFiber g e, let P := hPrimeCase h b o
    let el : ℂ × StepFiber g e → SubmoduleReindexing g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × StepFiber g e → ℂ × StepFiber g e → Prop := fun p q => IsNearPair P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ valuation_condition_algebraic_iff S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ IntegralAdjoints (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, actFiber γ p.2) (q.1, actFiber γ q.2)) ∧
      ∀ γ ∈ Γ, IntegralAdjoints (el (p.1, actFiber γ p.2)) ((el p).map (act5 γ))) ∧
    ∀ A p q, JoinedIn (valuation_condition_algebraic_iff S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ valuation_condition_algebraic_iff S b o A ∧ y ∈ valuation_condition_algebraic_iff S b o A) p q
def DiscChainEncodingAssembly : Prop := AnalyticUniformization.hLambdaBounds → AnalyticUniformization.hJCube → LiftUniqueness → AnalyticLiftStatement → PathChainDecomposition
def BoundedChartGeneration : Prop := ∃ C : ℕ, ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)) (b o : d → ℂ) (ρ Y : ℝ), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → (hPrimeCase h b o).Finite →
  (hPrimeCase h b o).Nonempty → IsWellSeparated (hPrimeCase h b o) ρ → 1 ≤ Y → ((hPrimeCase h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  IsFiniteUpToGroup Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (valuation_condition_algebraic_iff S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : SubmoduleReindexing g) (k : ℕ), a.IsAnalyticDisc ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | RelChain IntegralAdjoints k a (a.map (act5 γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', RelChain IntegralAdjoints k a a' ∧ a'.β a'.c = act5 γ q.1
def MonodromyBoundedChainAssembly : Prop := AnalyticUniformization.hLambdaBounds → AnalyticUniformization.CoverIsCoveringMap → ZeroEstimates → boundedWeightRealization → ProductCompatibility4 → BlockStatementFamily → PathChainDecomposition → BoundedChartGeneration
end Siegel2.uniformHeightOrSubspace
