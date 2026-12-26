/- Reading edition
Defines a scale index from β·T² and T, auxiliary thresholds, and a structure packaging
injective bounded integer shifts with Gram lower bounds and uniform logarithmic house
approximations.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.ZeroEstimates.S.ShearMatrixAndLocalFiberInfimum
public import P.AuxiliaryBounds.S.ShearGramLowerBoundBudget
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def betaScaleIndex (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) : ℕ := shearGridSize (g.β * sc.T ^ 2) sc.T

namespace ProfilePerturbationData
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
  (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers)

def R₀ : ℕ := ⌈2 * frame4.betaScale2 * sc.T ^ 4⌉₊ + 4

def weightScale3 : ℝ := selfPairingSum sc.n frame4.b

def D₁ : ℝ := positiveProfileGap sc.n (frame4.b (none, frame4.τ)) (frame4.b (some (.inr frame4.j), frame4.τ))

def profileTransferCost (t : ℝ) (A₀ : Finset (σ₀ ⊕ σ₁)) : ℝ :=
  t * ∑ τ', totalWeight5 sc.n (frame4.b (some (.inr frame4.j), τ')) +
    ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((frame4.b (none, frame4.τ) m μ : ℝ) - frame4.b (some (.inr frame4.j), frame4.τ) m μ) * min t μ / μ) +
    t * ∑ γ ∈ A₀, ∑ τ', totalWeight5 sc.n (frame4.b (some γ, τ'))

end ProfilePerturbationData

structure IntegerShiftWitness {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
    {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
    (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers) (F : Finset (𝓞 L)) where
  k : ℕ
  hk : k = ⌈sc.T ^ 60⌉₊
  cN : Fin k → ℤ
  cNInjective : Function.Injective cN
  cN_bounds : ∀ v, -((k : ℤ) + 2) ≤ cN v ∧ cN v ≤ -1
  cN_not_mem : ∀ v, ((cN v : 𝓞 L)) ∉ F
  D : LocalModels.Data2 w.W.M k
  hg : ∀ v, D.g v = toF (upperShear2 ((cN v : 𝓞 L)))
  hR : ∀ v, D.R v = frame4.R₀
  err : ℝ
  hErrNonneg6 : 0 ≤ err
  graded_piece_map_le : err ≤ g.β ^ 2 * sc.T ^ 30
  scaled_norm_sq_le : ∀ v, (k : ℝ) ^ 2 * norm2 (D.z v) ^ 2 ≤ (k : ℝ) ^ 2 * frame4.weightScale3 + err
  generic_fiber_norm_sq_ge : (k : ℝ) ^ 2 * frame4.weightScale3 - 2 * k * frame4.D₁ - err ≤ norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2
  degree_le2 : D.supportFiltration.degree4 ≤ k * frame4.D₁ + err
  hTripleNormLeErr : 3 * norm2 (D.supportFiltration.eval2 (0, 1)) ≤ err
  sqrt_bound : Real.sqrt frame4.weightScale3 ≤ g.β * sc.T ^ 3
  neg : ∀ hSignedDigits : SignedDigitExpansion, norm2 (hSignedDigits.top w.W) ^ 2 ≤ 3 * sc.T →
    -(k * profileMassSum sc.n frame4.b) - err / (g.β * sc.T ^ 2) ≤ ∑ v, pairing2 (D.z v) (hSignedDigits.neg2 w.W)
  hUniformEstimate4 : ∀ u : 𝓞 L, (∀ v, frame4.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : SampleDomain → Θ), Uniform2 Z → ∀ κ : Θ → 𝓞 L,
      prob (fun o => κ (Z o) ≠ frame4.V none o + u * frame4.V (some (.inr frame4.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr frame4.j ∉ A₀ → (∀ γ ∈ A₀, determinedBy (frame4.U γ) Z) →
      ∃ y : w.W.M.F, IsIntegerStep y (betaScaleIndex sc g) ∧ dist y (t.toNNReal • partitionValue w.W Z) ≤ 3 ∧
        k * frame4.profileTransferCost t A₀ - 2 * err ≤ D.supportFiltration.truncatedLocalPairing (toF (upperShear2 (frame4.τ • u))) y (betaScaleIndex sc g)
  hUniformEstimate3 : ∀ t : ℝ, 1 ≤ t → t ≤ g.β * sc.T ^ 2 →
    ∀ (Θ : Type) [Fintype Θ] [DecidableEq Θ], (Fintype.card Θ : ℝ) ≤ Real.exp (2 * sc.T) →
    ∀ (Z : SampleDomain → Θ), Uniform2 Z → ∀ κ : Θ → 𝓞 L,
      prob (fun o => κ (Z o) ≠ frame4.V (some (.inr frame4.j)) o) ≤ (sc.T ^ 901)⁻¹ →
    ∀ A₀ : Finset (σ₀ ⊕ σ₁), Sum.inr frame4.j ∉ A₀ → (∀ γ ∈ A₀, determinedBy (frame4.U γ) Z) →
      ∃ y : w.W.M.F, IsIntegerStep y (betaScaleIndex sc g) ∧ dist y (t.toNNReal • partitionValue w.W Z) ≤ 3 ∧
        k * frame4.profileTransferCost t A₀ - 2 * err ≤ D.supportFiltration.truncatedLocalPairing (chartMatrix (OnePoint.infty : OnePoint L)) y (betaScaleIndex sc g)
  projection_of_avoidance : ∀ u : 𝓞 L, (∀ v, frame4.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : SampleDomain → 𝓞 L, Loc V₀ → prob (fun o => V₀ o ≠ frame4.V none o + u * frame4.V (some (.inr frame4.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.IsGoodCombinedPoint sc frame4.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (frame4.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.supportFiltration.eval2 ((((frame4.τ • u : 𝓞 L)) : L), 1)).center2) (frame4.betaScale2.toNNReal • x) ≤
        g.β / sc.T ^ 9
  hSwapInvariant : ∀ x : w.W.M.F,
    w.IsGoodCombinedPoint sc (frame4.a ∘ @Equiv.swap _ (Classical.decEq _) (none, frame4.τ) (some (.inr frame4.j), frame4.τ)) frame4.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.supportFiltration.eval2 (1, 0)).center2) (frame4.betaScale2.toNNReal • x) ≤ g.β / sc.T ^ 9
  mean : ∀ q : L × L, q ≠ 0 → |(D.supportFiltration.eval2 q).mean2| ≤ k * g.β / sc.T ^ 100

end ZeroEstimates.Field.Quantitative2
