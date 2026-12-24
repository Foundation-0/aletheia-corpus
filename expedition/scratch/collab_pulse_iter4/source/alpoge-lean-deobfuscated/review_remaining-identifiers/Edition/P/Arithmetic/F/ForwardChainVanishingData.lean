/- Reading edition
Defines the polynomial data, localized Witt families, relation spaces, stage bounds and
inductive containment condition used in the forward chain vanishing reduction.
-/

import P.Arithmetic.W.WittStageChainsAndArithmeticReductions
import P.Vojta.W.WeightedProductsModuloSubmodules
import P.Arithmetic.W.WeightFiltrationNullLevelLemmas
import P.Vojta.W.WeightedChartProductsAndLifts

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

structure Data2 (p : ℕ) [Fact p.Prime] (α β κ : Type) [Fintype α] [Fintype β] [Fintype κ] where
  n : ℕ
  N : ℕ
  k : ℕ
  H : ℕ
  len : ℕ
  t : ℕ
  c : ℕ
  k' : ℕ
  den : MvPolynomial α (ResidueClosureWittVectors p)
  num : β → MvPolynomial α (ResidueClosureWittVectors p)
  ρ : κ → MvPolynomial α (ResidueClosureWittVectors p)
  u : ℕ → α
  τ : (α ⊕ β) ⊕ Bool → ℝ
  γ : ℕ → ℝ
  bitsBound : 0 < n
  derivation_X_recursion : c = ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10
  cubeLe : c ^ 3 ≤ k'
  denLe : den.totalDegree ≤ N
  num_le : ∀ l, (num l).totalDegree ≤ N
  deg_le : ∀ i, (ρ i).totalDegree ≤ N
  tauBounds : ∀ l, 0 ≤ τ l ∧ τ l ≤ t
  denNeZero : denominatorFrobeniusPower p (PrimeFieldClosure p) n (β := β) den ≠ 0
  T : UniformCoordPolynomial (PrimeFieldClosure p) n (α ⊕ β) →ₗ[PrimeFieldClosure p] UniformCoordPolynomial (PrimeFieldClosure p) n (α ⊕ β)
  pullCommute : ∀ F A, T (pull p (PrimeFieldClosure p) n .inl F * A) = pull p (PrimeFieldClosure p) n .inl F * T A
  T_one : T 1 = denominatorFrobeniusPower p (PrimeFieldClosure p) n (β := β) den ^ n
  weightBound8 : ∀ (ω : α ⊕ β → ℝ) (t₀ δ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ ω l ∧ ω l ≤ t₀) → A ∈ weightAtMost p _ (PrimeFieldClosure p) ω δ →
    T A ∈ weightAtMost p _ (PrimeFieldClosure p) ω (δ + t₀ * (n * N + N + 1 : ℕ))
  transfer_bound2 : ∀ (b : ℕ) A, 1 ≤ b → A ∈ weightAtMost p _ (PrimeFieldClosure p) 1 b → VanishesOnGraph p (PrimeFieldClosure p) n den num A →
    denominatorFrobeniusPower p (PrimeFieldClosure p) n (β := β) den ^ (n * (b - 1)) * T A ∈
      relationSpace p (PrimeFieldClosure p) n b (rel p (PrimeFieldClosure p) n den num) * weightAtMost p _ (PrimeFieldClosure p) 1 (b + n * N * b : ℕ)
  split_gadget_property_all_levels : HasInjectivePullbackProperties p (PrimeFieldClosure p) n
  localData18 : ArithmeticCore.V.PeriodRepresentation.weightedSpanLawsStatement
  generic2 : VanishingAtPolesCriterion

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

def denominatorFrobeniusPower2 : UniformCoordPolynomial (PrimeFieldClosure p) D.n α := (evalWittPolynomial p (PrimeFieldClosure p) (wittVariables p _ (PrimeFieldClosure p)) D.den).coeff 0 ^ p ^ (D.n - 1)

abbrev Field : Type := FractionRing (UniformCoordPolynomial (PrimeFieldClosure p) D.n α)

def localizedUniversal : CoordinateFamily p α D.Field := fun a =>
  WittVector.map (algebraMap (UniformCoordPolynomial (PrimeFieldClosure p) D.n α) D.Field) (wittVariables p (fun _ : α => D.n) (PrimeFieldClosure p) a)

def inverseDenominator : WittVector p D.Field := Ring.inverse (evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal D.den)

def trivialAbelianVariety : CoordinateFamily p (α ⊕ β) D.Field := Sum.elim D.localizedUniversal fun l => D.inverseDenominator * evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal (D.num l)

def graphEval2 : UniformCoordPolynomial (PrimeFieldClosure p) D.n (α ⊕ β) →ₐ[PrimeFieldClosure p] D.Field := ev (PrimeFieldClosure p) _ D.trivialAbelianVariety

def localizedEvalSpace (b : ℝ) : Submodule (PrimeFieldClosure p) D.Field := evalSpace p (PrimeFieldClosure p) D.n (fun o : Option α => o.elim D.inverseDenominator D.localizedUniversal) b

def differenceChartEquations : Submodule (PrimeFieldClosure p) D.Field := positiveFilteredSpan p (PrimeFieldClosure p) D.n D.k fun i => evalWittPolynomial p (PrimeFieldClosure p) D.localizedUniversal (D.ρ i)

def IsForwardChain (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) : Prop :=
  𝒞 0 = ⊥ ∧ (∀ a < D.len, 𝒞 (a + 1) ≤ D.localizedEvalSpace D.k ∧ ∀ q ∈ 𝒞 (a + 1),
    ∃ P R : UniformCoordPolynomial (PrimeFieldClosure p) D.n (α ⊕ β), P ∈ weightAtMost p _ _ (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weightAtMost p _ _ 1 D.k ∧ R ∈ weightAtMost p _ _ 1 D.k ∧
      q ∈ Submodule.span (PrimeFieldClosure p) {D.graphEval2 P} * D.localizedEvalSpace D.k ⊔ (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k ∧
      D.graphEval2 (P - leftVariableFrobeniusPower p (PrimeFieldClosure p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k) ∧
  (1 : D.Field) ∈ (𝒞 D.len ⊔ D.differenceChartEquations) * D.localizedEvalSpace D.k

def auxiliaryPolys : CoordinateFamily p (Option (β ⊕ κ)) (UniformCoordPolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) := fun i =>
  eval₂ (WittVector.map C) (wittVariables p _ (PrimeFieldClosure p)) (augmentedGraphEquations D.den D.num D.ρ i)

def stageFactor (j : ℕ) : (α ⊕ β) ⊕ Bool := if j % 3 = 1 then .inl (.inl (D.u (j / 3))) else .inr true

def to_exp_poly (j : ℕ) : ℕ := if j % 3 = 1 then D.H * (D.H + 2) ^ (j / 3) else D.c + 1

def bound (j : ℕ) : ℝ :=
  if j % 3 = 1 then ((D.H + 1) * (D.H + 2) ^ (j / 3) : ℕ) * D.γ (j / 3) + (D.t * (D.n * D.N + D.N + 1) : ℕ) else D.c

def scaledGermValuation (j : ℕ) : Submodule (PrimeFieldClosure p) (UniformCoordPolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) :=
  wittNullSpace p D.n D.k' (augmentedGraphEquations D.den D.num D.ρ) D.stageFactor D.to_exp_poly D.τ D.bound j

def relationSubmodule3 : Submodule (PrimeFieldClosure p) (UniformCoordPolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) := relationSpace p (PrimeFieldClosure p) D.n D.k' D.auxiliaryPolys

def pullLeft : UniformCoordPolynomial (PrimeFieldClosure p) D.n α →ₐ[PrimeFieldClosure p] UniformCoordPolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool) := pull p (PrimeFieldClosure p) D.n fun a => .inl (.inl a)

def liftGraphVars : UniformCoordPolynomial (PrimeFieldClosure p) D.n (α ⊕ β) →ₐ[PrimeFieldClosure p] UniformCoordPolynomial (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool) := pull p (PrimeFieldClosure p) D.n .inl

def baseWeight : ℕ := (D.N + 2) * (D.k + 1)

def spanLevel (a : ℕ) : ℕ := D.baseWeight * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.baseWeight * (D.H + 2) ^ D.len

def globalWeightBound : ℕ := 2 * D.baseWeight * (D.H + 2) ^ (2 * D.len)

def denominatorExponent3 : ℕ := D.n * D.globalWeightBound

def CoverStage (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (a : ℕ) : Prop :=
  ∀ y ∈ (𝒞 a ⊔ D.differenceChartEquations) ^ ((D.H + 2) ^ a) * D.localizedEvalSpace (D.spanLevel a), ∀ Q : UniformCoordPolynomial (PrimeFieldClosure p) D.n α,
    algebraMap _ D.Field Q = algebraMap _ D.Field D.denominatorFrobeniusPower2 ^ D.denominatorExponent3 * y →
    D.pullLeft Q ∈ (D.scaledGermValuation (3 * a) ⊔ D.relationSubmodule3) * weightAtMost p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ)

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
