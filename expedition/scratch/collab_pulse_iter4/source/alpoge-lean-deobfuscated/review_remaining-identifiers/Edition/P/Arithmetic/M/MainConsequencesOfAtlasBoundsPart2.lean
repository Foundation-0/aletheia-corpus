/- Reading edition
Extracts the main height inequalities, including versions with discriminant terms,
proximity terms, counting terms and sums of Weil functions over places, from the explicit
atlas bounds and their verified inequalities.
-/

import P.Arithmetic.E.ExplicitInequalitiesAssemblyPart2
import P.Arithmetic.P.PreliminariesBundle

namespace ArithmeticCore.Complete2

theorem explicit_inequalities_hold : ExplicitInequalities2 := explicit_inequalities_of_preliminaries basicSubs

theorem main_height_inequality : boundedDegreeLocalHeightBound :=
    (main_consequences_of_atlas_bounds counting_prerequisites basicSubs explicit_inequalities_hold).1

theorem main_inequality_with_discriminant : uniformExceptionalLocalHeightBound :=
    (main_consequences_of_atlas_bounds counting_prerequisites basicSubs explicit_inequalities_hold).2.1

theorem proximity_height_inequality : boundedDegreeProximityBound :=
    (main_consequences_of_atlas_bounds counting_prerequisites basicSubs explicit_inequalities_hold).2.2.1

theorem counting_height_inequality : boundedDegreeTruncatedCountBound :=
    (main_consequences_of_atlas_bounds counting_prerequisites basicSubs explicit_inequalities_hold).2.2.2.1

theorem weil_sum_over_places_inequality : fixedFieldProximityBound :=
    (main_consequences_of_atlas_bounds counting_prerequisites basicSubs explicit_inequalities_hold).2.2.2.2

end ArithmeticCore.Complete2
