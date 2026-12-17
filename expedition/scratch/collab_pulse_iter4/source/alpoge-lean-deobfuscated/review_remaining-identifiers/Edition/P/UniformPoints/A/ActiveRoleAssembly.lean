/- Reading edition
Combines a cast-value input, uniform decomposition and projection bounds, and a right
intermediate consequence into a further downstream statement about active roles.
-/

import P.UniformPoints.E.EffectivePointBoundStatements
import P.UniformPoints.C.CutOutSetsDescentAndProjection
import P.AdditionalResults.G.GeneralTypeDescentAndProducts
set_option autoImplicit false
namespace UniformPoints2.ValuationDerivation.Y
open UniformPoints2.W
theorem field_setup_consequence (bounded_nondominating_cover_of_ratio_generation : UniformPoints2.Y.BoundedNondominatingIrreducibleCover) (decomposition_projection_bounds : UniformPoints2.Y.ComponentAndLinearImageBounds) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) : UniformPoints2.Y.PointBoundsFromFieldInputs := fun va wp => by
  obtain ⟨C, c, hC⟩ := bounded_nondominating_cover_of_ratio_generation va wp
  obtain ⟨D, d, hD⟩ := decomposition_projection_bounds
  have key : UniformPoints2.PointBounds2.Uniformly2 fun B K X => ∃ a b, a * b + a + b ≤ B ∧ ApproximableFamily a b (UniformBounds2.GeneralPosition2.points2 K X) X := fun k _ _ _ σ N l t i K r X x => by
    have m := Nat.mul_le_mul_right σ l
    have s : Control 21 2 σ (σ * σ + σ) := .add (.mul .pairSub .pairSub) .pairSub
    have a := Control.map_mem2 (c _) s
    have b := Control.map_mem2 (d _) (Control.add a s.mono)
    exact ⟨_, _, (Control.add (j := 1000200) (.add (.mul a.mono b.mono) a.mono) b.mono).trans (ackIterate_le_ack (by omega) (by omega)), push (fun _ _ _ _ _ _ j g => UniformBounds2.GeneralTypeDescentAndProducts.valuation_det_le_pow_finrank sub j g) K r x
      (fun Y y => hC _ k _ (by omega) t i Y (cut_out_mono y (by omega))) fun Z z f => (hD _ k _ (by omega) Z (cut_out_mono z (by omega))).2 N (by omega) f⟩
  refine ⟨fun k _ _ _ σ N l t i K r X x g => ?_, fun k _ _ _ σ N l t i K r X x => ?_, fun k _ _ _ σ N l t i K r X x g => ?_⟩ <;> obtain ⟨a, b, e, h⟩ := key k σ N l t i K r X x
  · exact (exists_vanishing_polynomial2 h g).imp fun _ p => ⟨p.1.trans (le_trans (by omega) e), p.2⟩
  · exact h.imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 (le_trans (by omega) e)), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, cut_out_mono (p.2.2 Z z).2.1 (le_trans (by omega) e), (p.2.2 Z z).2.2⟩⟩
  · exact (count2 h g).trans (Nat.cast_le.2 (le_trans (by omega) e))
end UniformPoints2.ValuationDerivation.Y
