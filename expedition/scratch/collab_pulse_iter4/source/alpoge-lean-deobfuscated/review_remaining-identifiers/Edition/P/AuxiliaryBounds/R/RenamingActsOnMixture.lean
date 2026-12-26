/- Reading edition
Shows that a renaming sending each original row to its transvected row carries the reduced
residue mixture to the mixture of transvected residue lifts, for a good configuration.
-/

module

public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReducedMixing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem rename_smul_mixture_eq {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) {k : RenamingGroup}
    (hk : ∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) (t : κ → ℝ≥0) :
    k • reducedResidueMixture w p X pos t = mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (transvectSelectedRows w X pos W (pos α))) t := by
  unfold reducedResidueMixture mixRows
  rw [smul_finset_box_sum]
  congr 1
  funext α
  have hloc : Loc (residueLiftMap p (X (pos α))) := by
    obtain ⟨I, hI⟩ := hG.hNondegenerate.1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (lift2 (w.galoisConjugateBasis 1) z)) (congrFun (hI h) (pos α))⟩
  rw [smul_comm, smul_partitionElement k hloc]
  beta_reduce
  rw [← hk (pos α)]
  rfl

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReducedMixing
