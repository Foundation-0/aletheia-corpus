/- Reading edition
Formulates the main quantitative hypotheses, including band-constant weights, existence of
band approximants, combined height estimates, perturbation distance bounds and the
inductive depth step, assembled into the final implication.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.ZeroEstimates.Q.QuarticKernelPrimeSumGaps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def ExtendedGridPoint.IsBandConstant (g : ExtendedGridPoint) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, ∀ i < g.K, ∀ μ ∈ g.windowBand i, ∀ μ' ∈ g.windowBand i, a m μ = a m μ') ∧
    ∀ m μ, (∀ i < g.K, μ ∉ g.windowBand i) → a m μ = 0

def RectangleRepresentation.cappedRectangleSumAboveCutoff {g : ExtendedGridPoint} (S : RectangleRepresentation g) (hi s : ℝ) (P : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range g.K).filter (fun i : ℕ => 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)),
    g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s

def IntervalApproximantExists : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2) (T : ℝ), 2 ≤ T → ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : PrimeWeights2) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ c ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.SupportedIn (lam ^ c) Y → ω.InDyadicRange Y₀ (T ^ c)⁻¹ → Real.log Y ≤ T → lam ^ c ≤ ω.Λ → Y ^ n * lam ^ c ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.RationalApproximantFamily ω q n (glue2 j (Set.Ioc lo hi)) (T ^ c) (lam * T ^ c) T⁻¹ (T ^ 4)⁻¹ T⁻¹)

def BandApproximantExists : Prop :=
  ∀ c₁ : ℕ, ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), GridSizeBounds c sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n a → g.IsBandConstant a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.RationalApproximantFamily sc.ω q sc.n a (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

def CombinedHeightEstimate : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScalingGridBounds c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → RectangleRepresentation g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).ImportedBelow (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep) (R D ε : ℝ), w.CombinedApproxBound J R D ε → 1 ≤ R → R ≤ sc.G → D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (radius7 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ radius7 P) → (∀ P, 0 ≤ radius7 P) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (v : σ → ℕ) [∀ α, NeZero (v α)], (∀ α, Real.log (v α) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, SampleDomain → ZMod (q k.1)) (Rx : ∀ k : σ × Fin N, SampleDomain → Fin (v k.1)),
      Uniform2 (fun ω k => (X k ω, Rx k ω)) →
    ∀ ν : ArithmeticModel.LocalPointData w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).nu2 (coneSum Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • partitionValue w.A.toEquivariantModel
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1, Rx k ω)))) →
    ∃ y : w.A.M.F, IsRat w.d y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.combinedApproximant (fun k : σ × Fin N => J k.1) X) ≤ 2 * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.d.adjustedD ν y ≤ N * (D - ∑ P ∈ Ps, Real.log P * ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α P) P - g.β / sc.T -
          100 * ε * radius7 P * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def PerturbationDistanceBound : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScalingGridBounds c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T →
    ∀ (S : Option (σ₀ ⊕ σ₁) → RectangleRepresentation g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l L : ℕ), (∀ i, l ≤ i → i < l + L → (S none).f i = (S (some (.inr j))).f i + 1) →
      (∀ i, (i < l ∨ l + L ≤ i) → (S none).f i = (S (some (.inr j))).f i) →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (N : ℕ) [NeZero N] (Nodes Grid : Type) [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
      (X : SampleDomain → ZMod N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid),
      (Fintype.card Nodes : ℝ) ≤ Real.exp sc.T → (Fintype.card Grid : ℝ) ≤ Real.exp sc.T →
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
      w.IsGoodCombinedPoint sc (fun α => (S α).toBoundedStep) (fun α => α.elim V₀ fun β => lift2 (U β)) x →
      w.IsGoodCombinedPoint sc (fun α => (S α).toBoundedStep) (fun α => α.elim V₀' fun β => lift2 (U β)) x' →
      dist ((w.A.pl q₀).nu2 (g.β.toNNReal • x)) ((w.A.pl q₀).nu2 (g.β.toNNReal • x')) ≤ g.β / sc.T

def InductiveDepthStep : Prop :=
  ∃ c c' : ℕ, 1 ≤ c ∧ ∀ (w : Setup2) (m : ℕ) (ℓ : ℝ) (sc sc₁ : InfiniteDepthScaling) (g : ExtendedGridPoint) (L : ℕ),
    c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ →
    sc₁.G = sc.G → sc₁.lo = sc.lo → sc₁.Y = sc.Y → sc.Y ≤ 4 * sc.lo → ScalingGridBounds c' sc g →
    Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
    let vr := Real.exp (L * g.η)
    let j₀ := g.β * vr
    let wd := j₀ * (m : ℝ) ^ c
    let M := m * wd
    let a := (m : ℝ) ^ 2 * wd
    (m : ℝ) ^ c' ≤ vr → 4 * a ≤ g.β * Real.exp (g.K * g.η) → (m : ℝ) ^ c' ≤ sc.T →
    ∃ (k : ℕ) (r : Fin k → ℝ) (hConstants2 : Fin k → TowerConstants2 g L) (iA tA : Fin k → ℕ) (F : Fin k → ℝ → ℝ) (integerShift : ℝ),
      0 < k ∧ (k : ℝ) ≤ (m : ℝ) ^ c' ∧ (m : ℝ) / ℓ ^ c ≤ integerShift ∧ integerShift ≤ m ∧
      (∀ α, 1 / 2 ≤ r α ∧ r α ≤ 2 ∧ (hConstants2 α).n ≤ 2 * m ∧ L ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K) ∧
      (∀ α, r α * a = g.β * Real.exp (tA α * g.η)) ∧
      (∀ α i, iA α ≤ i → i < tA α → (hConstants2 α).hConstants2 i = 1) ∧ (∀ α i, tA α ≤ i → (hConstants2 α).hConstants2 i = 0) ∧
      (∀ α, M / c ≤ g.β * Real.exp (iA α * g.η) ∧ g.β * Real.exp (iA α * g.η) ≤ c * M) ∧
      (∀ α, Measurable (F α)) ∧
      (∀ α μ, j₀ ≤ μ → 0 ≤ F α μ ∧ F α μ ≤ min (m : ℝ) (c * M / μ)) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → F α μ' ≤ F α μ + 10) ∧
      (∀ α μ μ', j₀ ≤ μ → μ ≤ μ' → μ * F α μ ≤ μ' * F α μ') ∧
      (∀ α μ, j₀ ≤ μ → μ ≤ r α * a → F α μ ≤ (hConstants2 α).depthProfile μ) ∧
      (∀ μ, 2 * j₀ ≤ μ →
        (∑ α, r α) * integerShift * quarticKernel (μ / wd) - k * ℓ ^ c ≤ ∑ α, r α * F α (r α * μ) ∧
        ∑ α, r α * (hConstants2 α).depthProfile (r α * μ) ≤ (∑ α, r α) * integerShift * quarticKernel (μ / wd) + k * ℓ ^ c) ∧
      ∑ α, r α * (hConstants2 α).n ≤ 4 * (∑ α, r α) * integerShift + k * ℓ ^ c ∧
      ∀ (commonModulus : ℕ) [NeZero commonModulus] (degreeBound18 : ℕ → ℕ),
        sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ commonModulus → Real.log commonModulus ≤ m * ℓ ^ 2 →
        (∀ α, sc.Y * (g.β * sc.T) ^ c' ≤ degreeBound18 (hConstants2 α).n + 1 ∧ degreeBound18 (hConstants2 α).n + 1 ≤ commonModulus ∧
          Real.exp (ℓ ^ c) ≤ degreeBound18 (hConstants2 α).n + 1) →
        ∀ (weightsA : ∀ α, w.VanishingWeights sc₁ (degreeBound18 (hConstants2 α).n + 1) (g.bandIndicatorProfile (iA α) (tA α)))
          (JB : ∀ α, w.VanishingWeights sc commonModulus ((hConstants2 α).truncatedDifferenceProfile (iA α))),
          w.CombinedApproxBound weightsA ((m : ℝ) ^ c') (∑ α, r α * a * Real.log (degreeBound18 (hConstants2 α).n + 1) + k * a * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹ ∧
          w.CombinedApproxBound JB ((m : ℝ) ^ c') (k * m * M * ℓ ^ c) ((m : ℝ) ^ 2)⁻¹

def ComponentsImplyMainBound : Prop :=
  Nonempty Setup2 → BandApproximantExists → InductiveDepthStep → CombinedHeightEstimate → PerturbationDistanceBound →
    ∀ δ : ℝ, δ < 1 / 2 → boxKernelGapTruncated δ

end ZeroEstimates
