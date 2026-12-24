/- Reading edition
Defines several quantitative hypotheses on heights, perturbation distances, and local
costs, and packages them into an implication yielding a final statement for every δ in (0,
1/2).
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.AuxiliaryBounds.U.UnboundedGaloisLimitData
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

def CombinedHeightEstimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g → ∀ (component2 : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → RectangleRepresentation g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).ImportedBelow (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep) (R D ε : ℝ), w.CombinedApproxBound J R D ε → 1 ≤ R → R ≤ sc.G →
      D ≤ sc.G → 0 ≤ ε → ε ≤ 1 →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset (Place2 L)), (∀ p ∈ Ps, ((p.1.P : ℕ) : ℝ) ≤ sc.T) →
    ∀ (π : Place2 L → 𝓞 L) (𝔫 : Place2 L → Ideal (𝓞 L)), (∀ p ∈ Ps, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ sc.T ∧ NumberField.house ((π p : L)⁻¹) ≤ sc.T ∧ 𝔫 p ≠ ⊥ ∧
      𝔫 p ≤ Ideal.span {π p} ∧
      ∀ α, sc.T ^ c * ((Ideal.absNorm (𝔫 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → Place2 L → ℝ) (radius7 : Place2 L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ radius7 p) →
      (∀ p, 0 ≤ radius7 p) →
    ∀ (N : ℕ), sc.T ^ c ≤ N → (N : ℝ) ≤ g.β →
    ∀ (fiber3 : σ → Type) [∀ α, Fintype (fiber3 α)] [∀ α, Nonempty (fiber3 α)] [∀ α, DecidableEq (fiber3 α)],
      (∀ α, Real.log (Fintype.card (fiber3 α)) ≤ z) →
    ∀ (X : ∀ k : σ × Fin N, SampleDomain → ResidueVector w.D (q k.1)) (Rx : ∀ k : σ × Fin N, SampleDomain → fiber3 k.1),
      Uniform2 (fun o k => (X k o, Rx k o)) →
    ∀ ν : w.LocalPointData, ν.supp = Ps →
      (∀ p ∈ Ps, ν.n p = (w.stageFactor p).nu2 (coneSum Finset.univ fun k : σ × Fin N =>
        (s k.1 p).toNNReal • partitionValue w.W
          (fun o => (Ideal.Quotient.mk (𝔫 p) (w.galoisIntegerLift component2 (X k) o), coordinateQuotient2 (Ω k.1) (X k o), Rx k o)))) →
    ∃ y : w.W.M.F, w.IsRat y ((N * R * sc.T) ^ c) (N * D + (N * R * sc.T) ^ c) ∧
      dist y (w.combinedApproximant (fun k : σ × Fin N => J k.1) X) ≤
        4 * w.supportedSet * (ε + 1 / sc.T) * Real.sqrt (Fintype.card σ * N) ∧
      w.adjustedD ν y ≤ N * (D - ∑ p ∈ Ps, w.logPrimeWeight p * ∑ α, ((S α).cappedRectangleSumAboveCutoff (hi α) (s α p) (p.1.P : ℕ) - g.β / sc.T -
          400 * w.supportedSet * ε * radius7 p * Real.sqrt z)) + (N * R * sc.T * Real.log (g.β * sc.G)) ^ c

def PerturbationDistanceBound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g →
    ∀ (p : Place2 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁),
      (Fintype.card w.D : ℝ) * Fintype.card (Option (σ₀ ⊕ σ₁)) ≤ sc.T →
    ∀ (τ : L ≃ₐ[ℚ] L) (S : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → RectangleRepresentation g), (∀ α i, (S α).φ i = 1) →
      (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (l Lw : ℕ), (∀ i, l ≤ i → i < l + Lw → (S (none, τ)).f i = (S (some (.inr j), τ)).f i + 1) →
      (∀ i, (i < l ∨ l + Lw ≤ i) → (S (none, τ)).f i = (S (some (.inr j), τ)).f i) →
      Real.exp (Lw * g.η) ≤ (p.1.P : ℕ) * (1 - 1 / sc.T) →
      (∀ τ', τ' ≠ τ → ∀ i, (S (none, τ')).f i = (S (some (.inr j), τ')).f i) →
    ∀ (N : ℕ) [NeZero N] (Nodes Grid : Type) [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
      (X : SampleDomain → ResidueVector w.D N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid),
      (Fintype.card Nodes : ℝ) ≤ Real.exp sc.T → (Fintype.card Grid : ℝ) ≤ Real.exp sc.T →
      Uniform2 (fun o => (X o, T₀ o, T₁ o)) →
    ∀ (AlgNumbers : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (AlgNumbers γ)] (U : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)),
      (∀ γ, Uniform2 (U γ)) → (∀ a, determinedBy (U (.inl a)) T₀) → (∀ b, determinedBy (U (.inr b)) T₁) →
      (∀ γ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgNumbers γ ∧ (Fintype.card w.D : ℝ) * Real.log (AlgNumbers γ) ≤ sc.T) →
      (∀ P ∈ sc.ω.S, ∃ E : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
        w.conjugatesNearResidues P sc.n (sc.τ / 4) E (fun γ => w.galoisIntegerLift 1 (U γ))) →
      (AlgNumbers (.inr j) : ℝ) * sc.T ^ c ≤ N → (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T →
    ∀ (u u' : 𝓞 L), p.1.ι (τ • u) = 0 → p.1.ι (τ • u') = 0 →
      Real.log (1 + NumberField.house (u : L)) ≤ sc.T → Real.log (1 + NumberField.house (u' : L)) ≤ sc.T →
    ∀ (V₀ V₀' : SampleDomain → 𝓞 L), Loc V₀ → Loc V₀' →
      prob (fun o => V₀ o ≠ w.galoisIntegerLift 1 X o + u * w.galoisIntegerLift 1 (U (.inr j)) o) ≤ sc.τ / 4 →
      prob (fun o => V₀' o ≠ w.galoisIntegerLift 1 X o + u' * w.galoisIntegerLift 1 (U (.inr j)) o) ≤ sc.τ / 4 →
    ∀ x x' : w.W.M.F,
      w.IsGoodCombinedPoint sc (fun i => (S i).toBoundedStep) (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (U γ)) x →
      w.IsGoodCombinedPoint sc (fun i => (S i).toBoundedStep) (fun α => α.elim V₀' fun γ => w.galoisIntegerLift 1 (U γ)) x' →
      dist ((w.stageFactor p).nu2 (g.β.toNNReal • x)) ((w.stageFactor p).nu2 (g.β.toNNReal • x')) ≤ g.β / sc.T

def TruncatedRectangleEstimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (iA tA : κ → ℕ), (∀ α, iA α ≤ tA α ∧ tA α ≤ g.K) →
    ∀ (S : κ → RectangleRepresentation g), (∀ α i, (S α).φ i = 1) → (∀ α i, (S α).f i ≤ sc.n) →
      (∀ α i, iA α ≤ i → (S α).f i = 0) →
    ∀ (q : κ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α) →
    ∀ (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep)),
    ∀ (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)],
      (∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T) →
    ∀ (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α), Uniform2 (fun o α => (X α o, V α o)) →
    ∀ (Ps : Finset (Place2 L)), (∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
      w.supportedSet < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
      ∀ α, 16 * Real.exp ((tA α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)) →
    ∀ (s : κ → Place2 L → ℝ), (∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T) →
    ∃ (targetType : Type) (_ : Fintype targetType) (_ : DecidableEq targetType) (Z : SampleDomain → targetType) (basePoint6 : w.W.M.F),
      Uniform2 (fun o => ((fun α => (X α o, V α o)), Z o)) ∧ InFixedPolar basePoint6 ∧ Invariant2 Z basePoint6 ∧ norm2 basePoint6 ≤ sc.T ^ 4 ∧
      w.PathApproximation basePoint6 (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹ ∧
      ∀ p ∈ Ps, (w.stageFactor p).b ((w.combinedConjugateBoxSum J X ⊞₂ basePoint6) ⊞₂ partitionValue w.W (fun o α => V α o))
          ((w.stageFactor p).nu2 (mixRows w.W (fun α o => (p.1.ι (w.galoisIntegerLift 1 (X α) o), V α o))
            (fun α => (s α p).toNNReal))) ≤
        ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
          200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def ComponentsImplyMainBound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  HasUnboundedLimitData L → BandApproximantExists L → InductiveDepthStep L → CombinedHeightEstimate L → PerturbationDistanceBound L → TruncatedRectangleEstimate L →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shareTruncatedKernelBound (frobeniusShare L) (splitPrimes L) δ

end ZeroEstimates.Field.Quantitative2
