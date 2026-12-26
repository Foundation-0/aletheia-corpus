/- Reading edition
Defines the hypothesis bundle for a level induction step, recording a prime bound, depth
and profile conditions, tiling and support constraints, interlacing, scale gaps, and size
limits on H and the index set.
-/

module

public import P.Zeta.S.ShearedBoxFamilies
public import P.Zeta.C.CellStableGradedFamily
public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

structure LevelInductionData (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) {Pl Rest σ : Type} [Fintype σ] (e : PairDecomposition Pl Rest σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) (H : ℝ) : Prop where
  prime : q₀.Prime
  baseLeT : (q₀ : ℝ) ≤ sc.T
  parameter_bounds : l + L ≤ g.K
  expLeScaledBase : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  depth : m ≤ sc.n
  toBoundedStep : ∀ α, IsDecreasingProfile m (st α)
  le_one : ∀ α j μ, st α j μ ≤ 1
  tiles : ∀ α, g.IsBandConstant (st α)
  supp : ∀ α j μ, st α j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i
  interlacedProfile : isInterlacedProfile e st
  alphaSizeBound : ∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α
  alphaProductBound : ∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α
  alphaBound2 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α
  hLogQLe6 : ∀ α, Real.log (Q α) ≤ sc.T / 100
  piBound : scaleGap e Q (H * (g.β * sc.T) ^ c) 1
  one_le_height_of_totalRadius_pos : 1 ≤ H
  hLogHLe2 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)
  card_le : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)

end ZetaTheory.IsAdmissibleZeta
