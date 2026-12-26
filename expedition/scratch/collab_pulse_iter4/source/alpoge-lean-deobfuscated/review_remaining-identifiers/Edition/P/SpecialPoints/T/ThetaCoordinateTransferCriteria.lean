/- Reading edition
Defines analytic lifting, homogeneous coordinate changes, and quantitative conditions for
transferring bounds on optimal subvarieties between theta models.
-/

import P.SpecialPoints.A.AutomorphicReductionInputs
import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.PureShimura.C.CoreStatementsAndTheirImplications

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Closure3
open PureShimura2 PureShimura2.Datum2 MvPolynomial Filter Topology Metric
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm)
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)

def natSmulCancels {B μ : Type} (X : Set B) (p : B → μ → ℂ) : Set (μ → ℂ) := {x | ∃ y ∈ X, ∃ s : ℂ, s ≠ 0 ∧ x = s • p y}
def evalFamily4 {κ μ : Type} (a : μ → MvPolynomial κ ℂ) (x : κ → ℂ) : μ → ℂ := fun m => eval x (a m)
section
variable {B κ μ : Type} (X : Set B) (θ : B → κ → ℂ)
def IsAdmissible14 (p : B → μ → ℂ) : Prop := ∀ x ∈ X, p x ≠ 0 ∧ ∃ (t : κ) (e : ℕ) (P : κ → MvPolynomial μ ℂ), (∀ i, (P i).IsHomogeneous e) ∧
  eval (p x) (P t) ≠ 0 ∧ ∀ y ∈ X, (∀ i, θ y i * eval (p y) (P t) = θ y t * eval (p y) (P i)) ∧ (eval (p y) (P t) ≠ 0 → θ y t ≠ 0)
def CoordinateConstraint (K : Set ℂ) (w ω : ℕ) (W : Set B) : Prop := ∀ c : Fin (w + 2) → κ, ∃ Q, Q ≠ 0 ∧ CoordDual K ω Q ∧ ∀ y ∈ W, eval (θ y ∘ c) Q = 0
end
structure Good {κ μ : Type} [Fintype κ] (Y : Set (κ → ℂ)) (Y' : Set (μ → ℂ)) (k : ℕ) (a : μ → MvPolynomial κ ℂ) : Prop where
  hom : ∀ m, (a m).IsHomogeneous k
  im : evalFamily4 a '' Y = Y'
  inj : ∀ x ∈ Y, ∀ x' ∈ Y, NonzeroScalarProportional (evalFamily4 a x) (evalFamily4 a x') → NonzeroScalarProportional x x'
  theta_tangent_eq_zero_of_proportional : ∀ x ∈ Y, ∀ w : κ → ℂ, (∀ G ∈ vanishingIdeal ℂ Y, ∑ i, eval x (pderiv i G) * w i = 0) →
    (∀ m, ∑ i, eval x (pderiv i (a m)) * w i = 0) → w = 0
section
variable {N : ℕ} {μ : Type} [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ)
def hasLocalProjectiveInverse : Prop := ∀ v ∈ Ω, ∀ q₀, NonzeroScalarProportional (p v) q₀ → ∃ Ψ : (μ → ℂ) → Fin N → ℂ, AnalyticAt ℂ Ψ q₀ ∧
  (∀ᶠ q in 𝓝 q₀, q ∈ natSmulCancels Ω p → NonzeroScalarProportional (p (Ψ q)) q) ∧ ∀ᶠ z in 𝓝 (v, q₀), NonzeroScalarProportional (p z.1) z.2 → Ψ z.2 = z.1
def hasAnalyticFiberTransitions : Prop := ∀ v ∈ Ω, ∀ v' ∈ Ω, NonzeroScalarProportional (p v) (p v') → ∃ g, AnalyticOnNhd ℂ g Ω ∧ g v = v' ∧ ∀ w ∈ Ω, g w ∈ Ω ∧ NonzeroScalarProportional (p w) (p (g w))
def hasHolomorphicDiscLifts : Prop := ∀ u : ℂ → μ → ℂ, DifferentiableOn ℂ u (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, u t ∈ natSmulCancels Ω p) → ∀ v ∈ Ω,
  NonzeroScalarProportional (p v) (u 0) → ∃ y : ℂ → Fin N → ℂ, y 0 = v ∧ DifferentiableOn ℂ y (ball 0 1) ∧ ∀ t ∈ ball (0 : ℂ) 1, y t ∈ Ω ∧ NonzeroScalarProportional (p (y t)) (u t)
end
def ForAllHomogeneousCoordinateMaps (P : ∀ (D : Datum2) (_ : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ], (Vec2 D.n ℝ → κ → ℂ) → ℕ → (μ → MvPolynomial κ ℂ) → Prop) : Prop :=
  ForAllThetaBases fun D M κ _ θ => ∀ (μ : Type) [Fintype μ] k (a₀ : μ → MvPolynomial κ ℂ), 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
    IsAdmissible14 D.X θ (fun y => evalFamily4 a₀ (θ y)) → P D M κ μ θ k a₀

def thetaChartInverseConditions : Prop := ForAllThetaBases fun D _ _ _ θ => ∀ c : FunctionalTranscendence.ThetaCoordinateChange D, AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω ∧ hasLocalProjectiveInverse c.Ω (fun v => θ (c.pt v)) ∧
  hasAnalyticFiberTransitions c.Ω fun v => θ (c.pt v)
def homogeneousMapInverseTransfer : Prop := ∀ N (κ μ : Type) [Fintype κ] [Fintype μ] (Ω : Set (Fin N → ℂ)) (θ : (Fin N → ℂ) → κ → ℂ) k
  (a₀ : μ → MvPolynomial κ ℂ), IsOpen Ω → AnalyticOnNhd ℂ θ Ω → hasLocalProjectiveInverse Ω θ → 0 < k → (∀ m, (a₀ m).IsHomogeneous k) →
  IsAdmissible14 Ω θ (fun v => evalFamily4 a₀ (θ v)) → Good (natSmulCancels Ω θ) (natSmulCancels Ω fun v => evalFamily4 a₀ (θ v)) k a₀ ∧
    ∀ a, Good (natSmulCancels Ω θ) (natSmulCancels Ω fun v => evalFamily4 a₀ (θ v)) k a → hasLocalProjectiveInverse Ω fun v => evalFamily4 a (θ v)
def discLiftingCriterion : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (p : (Fin N → ℂ) → μ → ℂ), IsOpen Ω → hasLocalProjectiveInverse Ω p → hasAnalyticFiberTransitions Ω p → hasHolomorphicDiscLifts Ω p
def LogDerivativeStatement : Prop := ∀ N (μ : Type) [Fintype μ] (Ω : Set (Fin N → ℂ)) (f : ℂ × (Fin N → ℂ) → μ → ℂ), IsOpen Ω → Bornology.IsBounded Ω →
  DifferentiableOn ℂ f (ball 0 1 ×ˢ Ω) → hasHolomorphicDiscLifts Ω (fun v => f (0, v)) →
  (∀ v ∈ Ω, f (0, v) ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, f (t, v) ∈ natSmulCancels Ω fun v => f (0, v)) →
    ∀ v ∈ Ω, ∃ c : ℂ, deriv (fun t => f (t, v)) 0 = c • f (0, v)
def transcendentalRatioDiscVariation : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) b (P Q : MvPolynomial σ ℂ), coeffBound2 R S → S b →
  (∀ m, IsAlgebraic ℚ (P.coeff m) ∧ IsAlgebraic ℚ (Q.coeff m)) → Transcendental ℚ (eval b P / eval b Q) →
  ∃ c : ℂ → σ → ℂ, c 0 = b ∧ DifferentiableOn ℂ c (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, S (c t)) ∧
    deriv (fun t => eval (c t) P / eval (c t) Q) 0 ≠ 0
def boundedPointVanishingCriterion : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) (P : MvPolynomial σ ℂ), ScaleAtLeast65536 R → Fintype.card σ ≤ R → coeffBound2 R S →
  P.totalDegree ≤ R → (∀ x, S x → hasBoundedCoords ℂ (A 9 R) x → eval x P = 0) → ∀ x, S x → eval x P = 0
def BoundedHomogeneousRepresentatives : Prop := ForAllHomogeneousCoordinateMaps fun D _ κ μ _ _ θ k a₀ => ∀ R, ScaleAtLeast65536 R → Fintype.card κ ≤ R → Fintype.card μ ≤ R → k ≤ R →
  coeffBound2 R (· ∈ natSmulCancels D.X θ) → coeffBound2 R (· ∈ natSmulCancels D.X fun y => evalFamily4 a₀ (θ y)) → ∃ a : μ → MvPolynomial κ ℂ,
    (∀ m, (a m).IsHomogeneous k ∧ productCoeff (A 90 R) (a m)) ∧ ∀ y ∈ D.X, NonzeroScalarProportional (evalFamily4 a₀ (θ y)) (evalFamily4 a (θ y))
structure ThetaCoordinateChange (D : Datum2) {κ : Type} {r : ℕ} (θ : Vec2 D.n ℝ → κ → ℂ) (θ' : Fin r → Frame2 D.L D.y₀ → ℂ) (Θ : Vec2 D.n ℝ → Fin r → ℂ) (k l : ℕ)
    (a : Fin r × Fin r → MvPolynomial κ ℂ) : Prop where
  cone : ∀ y ∈ D.X, cone2 D.L D.y₀ θ' {y} = natSmulCancels {y} Θ
  hom : 0 < k ∧ ∀ m, (a m).IsHomogeneous k
  par : ∀ y ∈ D.X, NonzeroScalarProportional (fun m : Fin r × Fin r => Θ y m.1 * Θ y m.2 ^ l) (evalFamily4 a (θ y))
  inv : IsAdmissible14 D.X θ Θ
def InvariantsSeparateCartanOrbits : Prop := ∀ (D : Datum2) M k₀ n (θ : Vec2 D.n ℝ → Fin n → ℂ) r θ' R ζ, 0 < M → 3 ∣ M → scaleFactor5.ExpansionTermIndex M k₀ θ → ScaleAtLeast65536 R → k₀ ≤ R →
  ImportedModel D.L D.y₀ (r := r) θ' M R ζ → ∃ Θ k a, k ≤ R ∧ ThetaCoordinateChange D θ θ' Θ k (k₀ - 1) a ∧ IsAdmissible14 D.X θ (fun y => evalFamily4 a (θ y)) ∧
    coeffBound2 (A 9 R) (· ∈ natSmulCancels D.X fun y => evalFamily4 a (θ y))
def UniformHomogeneousDependence : Prop := ∀ (B κ ν : Type) [Fintype κ] [Fintype ν] (θ : B → κ → ℂ) (K K' : IntermediateField ℚ ℂ) (w ω k b : ℕ) (W : Set B)
  (g : ν → Fin (w + 2) → MvPolynomial κ ℂ), K ≤ K' → K.relrank K' ≤ b → Fintype.card κ ≤ b → Fintype.card ν ≤ b → w ≤ b → k ≤ b →
  16 ≤ b → CoordinateConstraint θ K' w ω W → (∀ j i, (g j i).IsHomogeneous k ∧ ∀ m, (g j i).coeff m ∈ K') →
    ∃ P, P ≠ 0 ∧ CoordDual K (slotDegree 2 b * (ω + 1) ^ b) P ∧ ∀ y ∈ W, ∀ j, eval (evalFamily4 (g j) (θ y)) P = 0
def coordinateDependenceTransfer : Prop := ∀ (D : Datum2) (κ : Type) [Fintype κ] r θ θ' Θ k l a, ThetaCoordinateChange D (κ := κ) (r := r) θ θ' Θ k l a → ∀ Y w ω,
  Siegel2.F.Subvariety2 D.X (coordForm θ) Y → CoordinateConstraint Θ Set.univ w ω Y → ∃ ω', CoordinateConstraint θ Set.univ w ω' Y
def optimalSubvarietyCoordinateBounds (D : Datum2) (M : ℕ) {κ : Type} [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ Γ, D.level2 M ≤ Γ → Γ ≤ D.level2 1 → ∀ V, Closed2 D.L D.y₀ Γ V → (∃ δ, IsCutOutByHomogeneousEquations D.X θ Set.univ δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree2 d K → ζ ∈ K → IsCutOutByHomogeneousEquations D.X θ K δ V →
    {W | Optimal2 D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | Optimal2 D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, Optimal2 D.L D.y₀ Γ V W →
        (∃ w ≤ Fintype.card κ, W ⊆ D.X ∧ CoordinateConstraint θ K w ω W ∧ ∀ Z, W ⊆ Z →
          (∀ Y ⊆ Z, Siegel2.F.Subvariety2 D.X (coordForm θ) Y → ∃ ω', CoordinateConstraint θ Set.univ w ω' Y) → Comp2 D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | IsSpecialSet D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ ComplexityAtMost2 D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def optimalBoundsFromThetaInputs : Prop := ForAllThetaBases fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → Siegel2.F.Spec D.X θ (F.isSpecialSet D M) (F.specialClosure D M) (F.hasComplexity D M) ζ →
  F.GaussianFiltrationData D M θ b C → F.polyTorsionLevelBound D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    optimalSubvarietyCoordinateBounds D M θ ζ (fun δ e => (slotDegree 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def UniformBoundsOfThetaCoordinateChange : Prop := ∀ (D : Datum2) M (κ : Type) [Fintype κ] r θ θ' Θ k l a (ζ ζ' : ℂ) b C C' auxBound13, ThetaCoordinateChange D (κ := κ) (r := r) θ θ' Θ k l a →
  16 ≤ b → Fintype.card κ ≤ b → r ≤ b → k ≤ b → flagWeightsSatisfy b ζ → IsAlgebraic ℚ ζ' → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ζ}) →
  optimalSubvarietyCoordinateBounds D M θ ζ C auxBound13 → (∀ δ e, slotDegree 3 b * (C (k * δ) (b * e) + C (k * δ) 1 + 1) ^ b ≤ C' δ e) → UniformCoordinateBounds D.L D.y₀ θ' M ζ' C' auxBound13
def importedModelBasepointTransfer : Prop := ∀ n (L : LieLattice2 n), ∀ J ∈ periodPoints2 L, ∀ J' ∈ hermitianDomain2 L J, ∀ M R r (θ : Fin r → Frame2 L J → ℂ) ζ, ImportedModel L J θ M R ζ →
  ∃ θ' : Fin r → Frame2 L J' → ℂ, ImportedModel L J' θ' M R ζ ∧ ∀ c k, UniformCoordinateBounds L J' θ' M ζ c k → UniformCoordinateBounds L J θ M ζ c k
def uniformFromCore : Prop := F.SpecialStructureSpec → K.boundedPrimitiveElementStatement → K.complexEquivalenceExtension → optimalBoundsFromThetaInputs → importedModelBasepointTransfer → InvariantsSeparateCartanOrbits → BoundedHomogeneousRepresentatives → UniformBoundsOfThetaCoordinateChange → ∀ F, ReductionInputs F → UniformExplicitBoundsForm

end PureShimuraBounds2.Closure3
