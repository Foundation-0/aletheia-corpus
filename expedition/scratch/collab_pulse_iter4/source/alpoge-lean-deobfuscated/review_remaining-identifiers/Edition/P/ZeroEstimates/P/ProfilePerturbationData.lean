/- Reading edition
Defines approximation at most good primes, packages profiles and integer lifts into
perturbation data, and formulates a local distance bound for perturbed inputs.
-/

module
public import P.ZeroEstimates.V.VanishingWeightFamilies
public import P.ZeroEstimates.V.VanishingLiftScaleWitnesses
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.C.CombinedPointStabilityAndProfileMass
public import P.ZeroEstimates.S.ShearMatrixAndLocalFiberInfimum

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Setup2
variable (w : Setup2 L)

def GaloisConeSumApproximation {ν : Type} [Fintype ν] (ω : PrimeWeights2) (n : ℕ) (ε e τ : ℝ) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (V : ν → SampleDomain → 𝓞 L) (x : w.W.M.F) : Prop :=
  ω.ForMostGoodPrimes ε fun P => ∀ E : ν × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n), w.conjugatesNearResidues P n τ E V →
    dist (w.reduce2 P x) (w.toBase5.coneSum2 P n a E) ≤ e

end Setup2

structure ProfilePerturbationData (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (c : ℕ) (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
    (N : ℕ) [NeZero N] (AlgNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgNumbers γ)] where
  j : σ₁
  τ : L ≃ₐ[ℚ] L
  card : (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T
  a : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  toBoundedStep : ∀ i, IsDecreasingProfile sc.n (a i)
  nonneg6 : ∀ i, g.IsBandConstant (a i)
  le_one : ∀ i m μ, a i m μ ≤ 1
  betaScale2 : ℝ
  betaLower : g.β ≤ betaScale2
  betaUpper : betaScale2 ≤ g.β * sc.T ^ 2
  int : ∀ m μ, a (some (.inr j), τ) m μ ≤ a (none, τ) m μ ∧ a (none, τ) (m + 1) μ ≤ a (some (.inr j), τ) m μ
  scaledGapBounds : ∀ m μ, (a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ ≠ 0 →
    g.β / sc.T ^ 2 ≤ betaScale2 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ∧
    betaScale2 * ((a (none, τ) m μ : ℝ) - a (some (.inr j), τ) m μ) ≤ μ
  eq : ∀ τ', τ' ≠ τ → a (none, τ') = a (some (.inr j), τ')
  X : SampleDomain → ResidueVector w.D N
  T₀ : SampleDomain → bound12
  T₁ : SampleDomain → indexType2
  firstBound : (Fintype.card bound12 : ℝ) ≤ Real.exp sc.T
  firstLower : (Fintype.card indexType2 : ℝ) ≤ Real.exp sc.T
  exists_uniform_multiplier_of_lifts : Uniform2 fun o => (X o, T₀ o, T₁ o)
  U : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)
  uniformBound2 : ∀ γ, Uniform2 (U γ)
  baseCondition2 : ∀ a, determinedBy (U (.inl a)) T₀
  factorsThrough : ∀ b, determinedBy (U (.inr b)) T₁
  qBounds : ∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgNumbers γ ∧ (Fintype.card w.D : ℝ) * Real.log (AlgNumbers γ) ≤ sc.T
  errorBound5 : ∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
    w.conjugatesNearResidues P sc.n (sc.τ / 4) E (fun γ => w.galoisIntegerLift 1 (U γ))
  cardBounds : (AlgNumbers (.inr j) : ℝ) * sc.T ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T

namespace ProfilePerturbationData
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
  (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers)

def V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L := fun α => α.elim (w.galoisIntegerLift 1 transfer16.X) fun γ => w.galoisIntegerLift 1 (transfer16.U γ)

def b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun i m μ => transfer16.betaScale2.toNNReal * transfer16.a i m μ

def UnitIntervalModel (lo hi : ℝ) : Prop :=
  ∀ m μ, (transfer16.a (none, transfer16.τ) m μ : ℝ) - transfer16.a (some (.inr transfer16.j), transfer16.τ) m μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi

end ProfilePerturbationData

def ProfilePerturbationBound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
      (N : ℕ) [NeZero N] (AlgNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers)
      (p : Place2 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (lo hi : ℝ), g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 → hi / lo ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      transfer16.UnitIntervalModel lo hi →
    ∀ (u u' : 𝓞 L), p.1.ι (transfer16.τ • u) = 0 → p.1.ι (transfer16.τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : SampleDomain → 𝓞 L), Loc V₀ → Loc V₀' →
      prob (fun o => V₀ o ≠ w.galoisIntegerLift 1 transfer16.X o + u * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o) ≤ sc.τ / 4 →
      prob (fun o => V₀' o ≠ w.galoisIntegerLift 1 transfer16.X o + u' * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.IsGoodCombinedPoint sc transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (transfer16.U γ)) x →
      w.IsGoodCombinedPoint sc transfer16.a (fun α => α.elim V₀' fun γ => w.galoisIntegerLift 1 (transfer16.U γ)) x' →
      dist ((w.stageFactor p).nu2 (transfer16.betaScale2.toNNReal • x)) ((w.stageFactor p).nu2 (transfer16.betaScale2.toNNReal • x')) ≤ g.β / sc.T

end ZeroEstimates.Field.Quantitative2
