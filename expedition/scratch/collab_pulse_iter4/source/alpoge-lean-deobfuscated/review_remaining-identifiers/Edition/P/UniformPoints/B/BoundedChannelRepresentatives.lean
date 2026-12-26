/- Reading edition
Combines irreducible cover and relation bounds with supplementary hypotheses to obtain a
bounded set of representatives for equality or shared channels.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.G.GenericPointsAndFiniteFibers
set_option autoImplicit false

namespace UniformPoints2.EffectiveSectionComparisons.W
open UniformPoints2.W (Control E)
theorem representative_count_le_ack {b c : ℕ → ℕ} {p q σ : ℕ} (hbBound8 : b σ ≤ E p σ) (cc : ∀ s, c s ≤ E q s) : Control 7 (q + (p + 1 + 1) + 1 + 1 + 1) σ (b σ * (c (b σ + σ + 1) + 1) ^ σ) :=
  Control.mul (Control.mono hbBound8 (by omega)) (Control.pow (Control.succ_of_scale_by_q (Control.map_mem2 (cc _) (Control.succ_of_scale_by_q (Control.add hbBound8 Control.pairSub)))) Control.pairSub)
theorem localPairing (cmp : UniformPoints2.W.BoundedIrreducibleCover) (rel : UniformPoints2.W.UniformRelationDegreeForRatios) (noetherNormalization2 : UniformPoints2.heightNoetherNormalization) (projectionSpec : UniformPoints2.linearProjectionSpecialization) : UniformPoints2.W.boundedRepresentatives := by
  obtain ⟨b, hbBound8, cmp⟩ := cmp
  obtain ⟨c, cc, rel⟩ := rel
  exact ⟨fun σ => b σ * (c (b σ + σ + 1) + 1) ^ σ, fun σ => Control.mono (representative_count_le_ack (hbBound8 σ) cc) (by norm_num),
    fun σ k _ _ _ un N le X cut => CoefficientValuation.exists_bounded_translate_cover noetherNormalization2 projectionSpec le (cmp σ k un N le X cut) (rel (b σ + σ + 1) k N (by omega))⟩
end UniformPoints2.EffectiveSectionComparisons.W
