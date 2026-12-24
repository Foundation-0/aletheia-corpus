/- Reading edition
Derives the period representation statement for curve models by applying a chain of
arithmetic results that hold for every function field satisfying the curve model
hypothesis.
-/

module
public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants
public import P.Arithmetic.D.DifferentialChartTestFunctions
public import P.Arithmetic.D.DerivationIntegralityAssembly
public import P.Arithmetic.V.ValuationSubringUltrafilterLimits
public import P.Arithmetic.U.UniformizerExistenceProof
public import P.Arithmetic.U.UniformizerDifferentialSpan
public import P.Arithmetic.R.RegularDifferentialViaUniformizer
public import P.Arithmetic.C.CurveIsFunctionField

@[expose] public section

namespace ArithmeticResults.Curves2

theorem embedInterval : PeriodRepresentation := by
  intro k K _ _ _ _ D t hK hD A _ s hs
  exact ArithmeticCore.HankelDeterminantsAndCurves.construct_differential_charts
    (ArithmeticCore.HankelDeterminantsAndCurves.derivation_integrality_assembly ArithmeticCore.HankelDeterminantsAndCurves.uniformizer_exists ArithmeticCore.HankelDeterminantsAndCurves.d_mem_uniformizer_span
      ArithmeticCore.HankelDeterminantsAndCurves.regular_differential_criterion ArithmeticCore.HankelDeterminantsAndCurves.curve_is_function_field)
    ArithmeticCore.HankelDeterminantsAndCurves.valuation_cover_reduction k K hK D t hD A s hs

end ArithmeticResults.Curves2
