/- Reading edition
Defines a stability assertion for scaled local images of combined points, a modular
coordinate shear and profile mass and difference expressions over two integration domains.
-/

module

public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps
public import P.ZeroEstimates.W.WeightPairingNormEstimates

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

def ProfilePerturbationBound : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0), (∀ α, IsDecreasingProfile sc.n (a α)) → (∀ α, g.IsBandConstant (a α)) →
      (∀ α m μ, a α m μ ≤ 1) →
    ∀ (betaScale2 lo hi : ℝ), g.β ≤ betaScale2 → betaScale2 ≤ g.β * sc.T ^ 2 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * sc.T ^ 2 →
      hi / lo ≤ q₀ * (1 - 1 / sc.T) →
      (∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ) →
      (∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
        g.β / sc.T ^ 2 ≤ betaScale2 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
        betaScale2 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ) →
    ∀ (N : ℕ) [NeZero N] (bound12 indexType2 : Type) [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
      (X : SampleDomain → ZMod N) (T₀ : SampleDomain → bound12) (T₁ : SampleDomain → indexType2),
      (Fintype.card bound12 : ℝ) ≤ Real.exp sc.T → (Fintype.card indexType2 : ℝ) ≤ Real.exp sc.T →
      Uniform2 (fun ω => (X ω, T₀ ω, T₁ ω)) →
    ∀ (AlgNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ β, NeZero (AlgNumbers β)] (U : ∀ β, SampleDomain → ZMod (AlgNumbers β)),
      (∀ β, Uniform2 (U β)) → (∀ a, determinedBy (U (.inl a)) T₀) → (∀ b, determinedBy (U (.inr b)) T₁) →
      (∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgNumbers β ∧ (AlgNumbers β : ℝ) ≤ Real.exp sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω β => E β ω) ∧
        ∀ β, prob (fun ω => E β ω ≠ project2 _ (lift2 (U β)) ω) ≤ sc.τ / 4) →
      (AlgNumbers (.inr j) : ℝ) * sc.T ^ c ≤ N → (N : ℝ) ≤ Real.exp sc.T →
    ∀ (u u' : ℤ), u ≡ u' [ZMOD (q₀ : ℕ)] → Real.log (1 + |u|) ≤ sc.T → Real.log (1 + |u'|) ≤ sc.T →
    ∀ (V₀ V₀' : SampleDomain → ℤ), Loc V₀ → Loc V₀' →
      prob (fun ω => V₀ ω ≠ lift2 X ω + u * lift2 (U (.inr j)) ω) ≤ sc.τ / 4 →
      prob (fun ω => V₀' ω ≠ lift2 X ω + u' * lift2 (U (.inr j)) ω) ≤ sc.τ / 4 →
    ∀ x x' : w.A.M.F,
      w.IsGoodCombinedPoint sc a (fun α => α.elim V₀ fun β => lift2 (U β)) x →
      w.IsGoodCombinedPoint sc a (fun α => α.elim V₀' fun β => lift2 (U β)) x' →
      dist ((w.A.pl q₀).nu2 (betaScale2.toNNReal • x)) ((w.A.pl q₀).nu2 (betaScale2.toNNReal • x')) ≤ g.β / sc.T

namespace Setup2
variable (w : Setup2) {σ : Type} [Fintype σ] [DecidableEq σ]

def HasPrimeConeSumApproximation (ω : PrimeWeights2) (n : ℕ) (ε e τ : ℝ) (a : σ → ℕ → ℝ → ℝ≥0) (V : σ → SampleDomain → ℤ) (x : w.A.M.F) : Prop :=
  ω.ForMostGoodPrimes ε fun P => ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 (fun ω α => E α ω) →
    (∀ α, prob (fun ω => E α ω ≠ project2 _ (V α) ω) ≤ τ) → dist (w.A.restrictValue P x) (w.coneSum2 P n a E) ≤ e

end Setup2

def rowShear2 {σ : Type} [DecidableEq σ] {m : ℕ} (E : σ → SampleDomain → ZMod m) (i j : σ) (s : ZMod m) :
    σ → SampleDomain → ZMod m :=
  Function.update E i fun ω => E i ω + s * E j ω

def sumConeSelfPairings (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.blockMinGram p n (b α) (b α)

def coneMassSum (p n : ℕ) [Fact p.Prime] {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ α, Cone.mass2 p n (b α)

def windowedProfileGap (p n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in AuxiliaryTheory.CoordinateModels.admissibleWindow p, ((a m μ : ℝ) - c m μ)

def selfPairingSum (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, crossEnergy n (b α) (b α)

def profileMassSum (n : ℕ) {σ : Type} [Fintype σ] (b : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, totalWeight5 n (b α)

def positiveProfileGap (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), ((a m μ : ℝ) - c m μ)

end ZeroEstimates
