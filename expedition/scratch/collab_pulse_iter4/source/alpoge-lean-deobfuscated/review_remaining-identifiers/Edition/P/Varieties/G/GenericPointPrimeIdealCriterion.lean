/- Reading edition
Shows from the equation laws that a prime ideal over a perfect field containing all
relations of a point whose derivation Jacobian is independent equals the full ideal of
relations of that point.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.D.DerivationsAndTranscendenceDegree

namespace ProjectiveVarieties2

theorem prime_contains_relations_of_smooth : EquationLaws → PrimeIdealOfGenericPoint := by
  intro _ N n k E _ _ _ _ P x D p h hx li f hf
  exact AlgebraicIndependenceAndDerivations.mem_prime_of_tangent_independent P x D (fun K _ _ y a b => (h K (algebraMap k K) y ⟨a, b⟩).imp fun w q v m => q.2.ge m) hx li f hf

end ProjectiveVarieties2
