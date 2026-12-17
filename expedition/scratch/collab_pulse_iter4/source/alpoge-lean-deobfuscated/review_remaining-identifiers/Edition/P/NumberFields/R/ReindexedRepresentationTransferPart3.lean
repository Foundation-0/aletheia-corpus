/- Reading edition
Establishes a zero error comparison for reindexed tuples and combines pointwise and
representation hypotheses to obtain the reindexing result.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace LocalFactorNetworkZeroExtension

private theorem adapted_prod_reindex_zero {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → IntegerObservable) (p : ℝ) :
    IsAdapted (renameFamily2 1 (Z ∘ Prod.map f id)) (map_mem2 (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, renameFamily2 1 (Z ∘ Prod.map f id) x ω ≠ map_mem2 (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [renameFamily2, map_mem2, PrimeCoordinates.rename_eq_self_iff.mpr (one_mem _)]
    rfl
  simp only [IsAdapted, Nat.cast_zero, zero_mul]
  exact (PrimeCoordinates.Locality.prob_eq_zero h).le

end LocalFactorNetworkZeroExtension

theorem paired_representation_reduction : transferChainReduction := by
  intro hSlopeInput hSlopeBase hFirstConsequence hStageInput A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c hFibreInput hf hint hab
    hZeroTerm hrep
  have hrows := (hStageInput K).1 σ
  have hsub : K.WittRepresentable Z (K.indexedBlockRow σ ∘ f) b y e i c := by
    have h := (hFirstConsequence K hK (Z ∘ Prod.map f id) (K.indexedBlockRow τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.indexedBlockRow σ ∘ f) 1 b y e i 0 c (fun _ => hFibreInput _) (LocalFactorNetworkZeroExtension.adapted_prod_reindex_zero f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (hSlopeInput K.S).mono hsub.2 le_rfl fun P hP hPExtra => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((hSlopeBase K.S P (K.indexedBlockRow σ) E hP (hrows.frame P) hE.1).sub f a b hf hab hZeroTerm).2]
  exact hPExtra.2 E hE

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
