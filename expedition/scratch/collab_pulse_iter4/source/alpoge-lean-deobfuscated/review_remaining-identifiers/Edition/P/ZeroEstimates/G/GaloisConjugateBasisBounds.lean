/- Reading edition
Derives integral basis bounds with the same constant for every Galois conjugate of the
integral basis of a Galois number-field local expansion structure satisfying box estimate
hypotheses.
-/

module
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.ZeroEstimates.B.BoxEstimateHypotheses

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field

theorem BoxEstimates.conjugate_basis_bound {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {supportedSet : ℝ} {m0 : ℕ}
    (hL : BoxEstimates h supportedSet m0) (τ : L ≃ₐ[ℚ] L) : IntegralBasisBounds2 (h.galoisConjugateBasis τ) supportedSet := by
  exact
    { one_le := le_trans (by norm_num) hL.hundred
      card_le := hL.filtrationScore_le_genericInner
      cover := hL.cover τ
      hCoordBound9 := fun a j => (hL.house τ a).1 j
      houseBound3 := fun a => (hL.house τ a).2 }

end ZeroEstimates.Field
