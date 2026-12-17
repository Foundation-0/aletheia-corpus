/- Reading edition
Combines the period data of two representations over the
same field to construct a Siegel model for their direct sum.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.AdditionalResults.R.ReindexedBlockDiagonalMatrices
set_option autoImplicit false

namespace TorsionPoints2.P
open Matrix Siegel2 BlockDiagonalSum
theorem left_auxiliary_condition_proof : CompatibleSumClosed := by
  rintro k ι κ _ _ _ _ L L' ⟨g, τ, E, φ, d, s, a, j, c, m⟩ ⟨g', τ', E', φ', d', s', a', j', c', m'⟩
  have z : ∀ (R : Type) [CommRing R] i, intMatrixCast4 R (reindexedBlockDiag (.refl _) (hIdem4 finSumFinEquiv) (φ i) (φ' i)) = reindexedBlockDiag _ _ (intMatrixCast4 R (φ i)) (intMatrixCast4 R (φ' i)) :=
    fun R _ i => map_reindexedBlockDiag _ _ _ _ Int.cast_zero
  refine ⟨g + g', reindexedBlockDiag finSumFinEquiv finSumFinEquiv τ τ', reindexedBlockDiag (.refl _) (.refl _) E E', fun i => reindexedBlockDiag (.refl _) (hIdem4 finSumFinEquiv) (φ i) (φ' i),
    by rw [Fintype.card_sum, mul_add, d, d'], signMatrix _ s s', by rw [transpose_eq, a, a', neg_eq2], ?_, fun i => ?_, fun σ => ?_⟩
  · simp only [symplectic_form_eq (finSumFinEquiv (m := g) (n := g')), ← j, ← j', z, transpose_eq, reindexedBlockDiag_mul, Fin.sum_univ_eight, add_eq2]
  · rw [z, apply_reindexedBlockDiag _ s s', neg_eq2, reindexedBlockDiag_mul, c, c', ← reindexedBlockDiag_mul _ (.refl _)]; rfl
  obtain ⟨⟨u, ⟨w, p, q⟩, r⟩, u', ⟨w', p', q'⟩, r'⟩ := And.intro (m σ) (m' σ)
  exact ⟨reindexedBlockDiag (hIdem4 finSumFinEquiv) (hIdem4 finSumFinEquiv) u u', ⟨_, galoisCompatibleData_reindexedBlockDiag _ p p', fun N => (map_reindexedBlockDiag _ _ _ _ rfl).trans
    ((congrArg₂ _ (q N) (q' N)).trans (map_reindexedBlockDiag _ _ _ _ Int.cast_zero).symm)⟩, fun i => by rw [z, reindexedBlockDiag_mul, r, r', ← reindexedBlockDiag_mul _ (.refl _)]; rfl⟩
end TorsionPoints2.P
