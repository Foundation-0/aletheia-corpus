/- Reading edition
Combines a relation condition, uniform bound supplements and auxiliary arithmetic
hypotheses to establish the required chart data conclusion.
-/

import P.UniformPoints.B.BoundedIntegerExpressions
set_option autoImplicit false

namespace UniformPoints2.ArithmeticFrameBounds

theorem chartData2 (rel : UniformPoints2.ComputableRelationDegreeForRatios) (sections_in_bounded_span : UniformPoints2.sectionsInBoundedSpan) (chart_exponents_obstruct_sections : UniformPoints2.chartExponentsObstructSections) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAnalytic53 : UniformBounds2.localJacobianBoundProperties) (wd : SmoothHypersurfaces2.Vojta.WordPolynomialBounds) : UniformPoints2.existsAdmissibleSetup :=
  BoundedIntegerExpressions.chartData2 rel sections_in_bounded_span chart_exponents_obstruct_sections hDualDerivations hAnalytic53 wd

end UniformPoints2.ArithmeticFrameBounds
