/- Reading edition
A height dichotomy follows from the specialization argument. Applying it to the ratio
and level bounds gives the input for the vanishing polynomial, cover and point count.
-/

import P.UniformPoints.U.UniformLangAndCountingAssembly
import P.UniformPoints.E.ExceptionalOrBoundedSpecialization
import P.Arithmetic.L.LogarithmicBoundsFromUniformPoints
set_option autoImplicit false
namespace UniformPoints2.PointBoundAssembly
theorem height_dichotomy_from_recursion : UniformPoints2.Y.HeightDichotomyFromRecursion := UniformPoints2.EffectiveHeightBounds.Y.specialization_height_dichotomy UniformBounds2.Top.analytic_frame_coordinates2 UniformBounds2.Top.adapted_basis_properties UniformBounds2.Top.dense_period_subspace_is_top3
theorem vanishing_cover_and_count : UniformPoints2.PointBounds2.Uniform3 ∧ UniformPoints2.PointBounds2.Lang2 ∧ UniformPoints2.PointBounds2.Count2 := uniform_lang_and_count_bounds (height_dichotomy_from_recursion ratio_generation_certificate ArithmeticCore.ProjectiveHeights2.recursive_step_holds)
end UniformPoints2.PointBoundAssembly
