/- Reading edition
Given a good configuration, bounds the distance between a scaled mixture and a target,
both joined with the top element, by an entropy expression, and shows the gram pairing is
nonnegative.
-/

module
public import P.AuxiliaryBounds.T.TopDecompositionGramBound
public import P.AuxiliaryBounds.T.TopDecompositionCancellation
public import P.AuxiliaryBounds.S.ScaledMixtureEntropyDistance
public import P.AuxiliaryBounds.G.GoodConfigurationGramNonnegativity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_mixture_dist_and_gram_nonneg {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) {k : RenamingGroup} {blockX blockW : SignedDigitExpansion}
    (hk : ∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) (hRenameW2 : ∀ α, rename2 k (W α) = W α)
    (hBX : blockX.Is (fun o α => X (pos α) o)) (hBlockW2 : blockW.Is (fun o α => W α o))
    (hLocalW : blockW.isLocalOffBlock (fun o γ => X γ o))
    (hLocalX2 : blockX.isLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    k • blockW.top (w.A.res p.1.P) = blockW.top (w.A.res p.1.P) ∧
    ∃ scaledHeight2 C : (w.A.res p.1.P).M.F, IsPartitionMixture w p W C ∧ scaledHeight2 ⊞₂ C = blockW.top (w.A.res p.1.P) ∧
      norm2 (blockW.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        pairing2 (blockW.top (w.A.res p.1.P)) C ∧
      Filtration2.CancelsOnSteps (blockX.top (w.A.res p.1.P)) (blockX.neg2 (w.A.res p.1.P)) scaledHeight2 ∧ Filtration2.CancelsOnSteps (blockX.top (w.A.res p.1.P)) (blockX.neg2 (w.A.res p.1.P)) (blockW.top (w.A.res p.1.P)) ∧
      dist (k • reducedResidueMixture w p X pos t ⊞₂ blockX.top (w.A.res p.1.P)) (scaledHeight2 ⊞₂ blockX.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * entropyScale (sc.τ / 4) sc.T) ∧
      0 ≤ pairing2 (blockW.top (w.A.res p.1.P)) (reducedResidueMixture w p X pos t) := by
  have hWr : blockW.top (w.A.res p.1.P) = partitionValue (w.A.res p.1.P) (fun o α => W α o) := by
    unfold SignedDigitExpansion.top partitionValue
    rw [show Setoid.ker (fun o α => W α o) = blockW.coord3 from hBlockW2]
  obtain ⟨C, hC, hCCondition, hCEstimate⟩ := TopDecomposition.top_decomposition_gram_bound hG hk hRenameW2 hBX hBlockW2 hLocalW hLocalX2 t ht
  obtain ⟨h₁, h₂⟩ := TopDecomposition.good_configuration_cancels_on_steps hG hk hRenameW2 hBX hBlockW2 hLocalW hLocalX2 t ht
  refine ⟨?_, _, C, hC, hCCondition, hCEstimate, h₁, h₂, TopDecomposition.scaled_mixture_dist_le_entropy hG hk hRenameW2 hBX hBlockW2 hLocalW hLocalX2 t ht,
    TopDecomposition.gram_top_weighted_combination_nonneg hG hk hRenameW2 hBX hBlockW2 hLocalW hLocalX2 t ht⟩
  rw [hWr, smul_partitionElement k hBlockW2.compare_of_coordinate_dependence]
  congr 1
  funext o α
  exact congrFun (hRenameW2 α) o

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates
