/- Reading edition
Constructs the computable bound 4(s! + 4) for the projective variety conclusion under the
auxiliary and discriminant hypotheses.
-/

import P.Varieties.F.FinitenessReductionRoadmap
import P.Varieties.U.UnramifiedDiscriminantEstimate

theorem ProjectiveVarieties2.L.computable_factorial_bound : ProjectiveVarieties2.C.CoreFoundations → ProjectiveVarieties2.L.unramifiedDiscriminantBound → ProjectiveVarieties2.L.boundedFieldExtensionCount := fun o _ =>
  ⟨fun s => (1 + s.factorial + 2 + 1) * 4, ((o.addClosure _ _).2 (Computable.succ.comp ((o.addClosure _ _).2 ((o.addClosure _ _).2
    (Computable.const 1) ((o.addClosure _ _).2 Computable.id Computable.id).2.2.2).1 (Computable.const 2)).1)
      (Computable.const 4)).2.1, fun s _ _ _ _ _ _ _ _ p => ProjectiveVarieties2.L.UnramifiedIntegrality.finite_bounded_discriminant_fields o.hull s p⟩
