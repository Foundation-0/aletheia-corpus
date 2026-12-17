/- Reading edition
Verifies the dualising smoothness criterion for homogeneous ideals, deriving the required
closure containment from a tower combination system for the generating polynomials.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.L.LocalCompleteIntersectionCriterion

open MvPolynomial

namespace ProjectiveVarieties2.E
open NormalizedEvaluationBound

theorem dualising_smoothness_criterion_holds : DirectionsIncluded → ArithmeticToolkit → SmoothnessJacobianCriterion := by
  intro o _ N d k J _ _ _ _ G hG c
  refine ⟨fun s e x hx => ?_, fun h => isLocalCompleteIntersection_of_local_minors fun x x0 hx => exists_local_minor_of_bounded o.spanningFamily hx fun e => ?_⟩
  · obtain ⟨ι, κ, h, a, b⟩ := s k (RingHom.id k) x ⟨hx.1, fun f hf =>
      (show gen G ≤ RingHom.ker (eval x) from Ideal.span_le.2 (Set.range_subset_iff.2 hx.2)) hf⟩
    have b : eval x h * eval x (jacobianMinor G ι κ) ≠ 0 := (map_mul (eval x) h _).symm.trans_ne b
    refine ⟨ι, κ, right_ne_zero_of_mul b, fun j => ?_⟩
    obtain ⟨q, p, z⟩ := exists_bounded_decomposition_translates e x (fun i => (hG (ι i)).totalDegree_le) (hG j).totalDegree_le (a j) (left_ne_zero_of_mul b)
    exact ⟨q, fun i => ⟨p i, fun _ => trivial⟩, z⟩
  · obtain ⟨ι, κ, a, b⟩ := h e x ⟨x0, hx⟩
    exact ⟨ι, κ, a, fun j => (b j).imp fun _ => And.right⟩

end ProjectiveVarieties2.E
