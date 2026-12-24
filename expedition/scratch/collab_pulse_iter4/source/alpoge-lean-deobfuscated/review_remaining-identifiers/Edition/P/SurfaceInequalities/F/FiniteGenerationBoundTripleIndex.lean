/- Reading edition
Combines box estimates, bounded fibres, an off-diagonal height bound, tangent data and
specialization inputs to obtain the triple-index finiteness property through a finite
generation bound over basis cases.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem global_lower_bound_of_local_estimates : GlobalLowerBoundOfLocalEstimates := by
  intro tendstoCoeffSum sp heightBoundOffdiag ta interp rationalPhaseFinite I U K _ _ _ φ κ _ a hφ halg S F _ _ _ D n' p A hD hn htan hmem
  refine tendstoCoeffSum.transfer I U K φ κ a hφ halg A _ ((heightBoundOffdiag K A).2 S D.toAuxiliaryCoordinates hmem).2 fun L Ω _ _ _ t hB i => ?_
  have := hB.closed
  obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend K F).1 Ω i
  obtain ⟨X, hX⟩ := sp.frames _ _ K F Ω _ _ _ hl D.X
  obtain ⟨σ, hσ⟩ := sp.slot_optional_label_card_le _ _ K F Ω _ _ _ hl
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := ((rationalPhaseFinite _ _ K F Ω _ _ _ hl D.X X σ hX hσ S D rfl hD).and
    ((ta K S.s S.r n' p D.b D.u).2 _ Ω _ _ hl.const)).exists
  have h4 := interp S Ω F' _ h1 L t n' p hB hn (h3.mpr htan)
  rw [h2] at h4
  exact h4 ((tendstoCoeffSum.area_mean_value_inequalities2 K L Ω t hB i).1 A _ ((heightBoundOffdiag K A).2 S D.toAuxiliaryCoordinates hmem).1)

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
