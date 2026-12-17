/- Reading edition
Assembles previously established structural results to prove that multiplication by any
nonzero natural number on the geometric points of an abelian variety over a complex
subfield is surjective with kernel cardinality n^(2 dim A).
-/

import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.U.UniformizationAndLatticeConsequences
import P.AdditionalResults.T.TorsionDescentBySpecialization

namespace Torsion5

open NumberField AbelianVarietyArithmetic Hypotheses
variable {K : ComplexSubfield} [NumberField K]

theorem geometric_divisibility_and_torsion : GeometricDivisibilityAndTorsion := by
  exact geometric_torsion_of_uniformization exists_uniformization_coordinates exponential_kernel_is_lattice

end Torsion5
