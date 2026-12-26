/- Reading edition
Defines the two-element coordinate embedding for each pair index, proves its injectivity,
constructs a glued indicator profile over a band range, and restricts the model parameter
predicate to a single pair.
-/

module
public import P.Zeta.L.LevelInductionHypotheses

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

def singlePairEquiv : PairDecomposition Unit Empty (Fin 2) := (Equiv.sumEmpty _ _).trans (Equiv.punitProd _)

variable {Pl Rest σ : Type} (e : PairDecomposition Pl Rest σ)

def pairCoord3 (π : Pl) (i : Fin 2) : σ := e (Sum.inl (π, i))

theorem pairCoord_injective (π : Pl) : Function.Injective (pairCoord3 e π) := fun i j hij => by
  have h := e.injective hij
  simpa using h

def bandUnionProfile (g : ExtendedGridPoint) (m l L : ℕ) : ℕ → ℝ → ℝ≥0 := ZeroEstimates.glue2 m (⋃ i ∈ Finset.Ico l (l + L), g.schemeTensor i)

theorem modelParams_restrict_pair [Fintype σ] {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ}
    {N Q : σ → ℕ} {H : ℝ} (h : LevelInductionData c sc g e st m l L q₀ N Q H) (π : Pl) :
    LevelInductionData c sc g singlePairEquiv (fun i => st (pairCoord3 e π i)) m l L q₀ (fun i => N (pairCoord3 e π i))
      (fun i => Q (pairCoord3 e π i)) H where
  prime := h.prime
  baseLeT := h.baseLeT
  parameter_bounds := h.parameter_bounds
  expLeScaledBase := h.expLeScaledBase
  depth := h.depth
  toBoundedStep := fun _ => h.toBoundedStep _
  le_one := fun _ => h.le_one _
  tiles := fun _ => h.tiles _
  supp := fun _ => h.supp _
  interlacedProfile := fun _ m μ => h.interlacedProfile π m μ
  alphaSizeBound := fun _ => h.alphaSizeBound _
  alphaProductBound := fun _ => h.alphaProductBound _
  hLogQLe6 := fun _ => h.hLogQLe6 _
  piBound := fun _ => h.piBound π
  alphaBound2 := fun _ => h.alphaBound2 _
  one_le_height_of_totalRadius_pos := h.one_le_height_of_totalRadius_pos
  hLogHLe2 := h.hLogHLe2
  card_le := by
    have hc := Fintype.card_le_of_injective _ (pairCoord_injective e π)
    calc (Fintype.card (Fin 2) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hc
      _ ≤ _ := h.card_le

end ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound
