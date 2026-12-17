/- Reading edition
Assembles imported ingredients into the core input bundle, a Riemann–Roch dimension
formula for curves with prescribed singular data, and an existence statement for
derivation-adapted charts from transcendence bases.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore
import P.GeometricBounds.L.LaurentPlaneModelInterface
import P.GeometricBounds.I.ImportedLogFormsProof

namespace ArithmeticCore.MilnorWood2
open ArithmeticModel

theorem LaurentBasics.field_arithmetic_inputs : LaurentBasics.FieldArithmeticInputs :=
  ⟨Count2.section_counting_steps.separationBound2 additionLawsExistIff closing_condition.separation Count2.section_counting_steps.boundedness2, Count2.section_counting_steps.finiteness5⟩

theorem Count2.riemann_roch_dimension_formula : Count2.CurveSectionDimension :=
  have s := Count2.section_counting_steps
  s.riemann_roch_dimension_formula additionLawsExistIff (s.pointEstimate additionLawsExistIff independent_differential_extension (s.saturation s.generation2) (s.step8 additionLawsExistIff)
    (s.sliceMass additionLawsExistIff s.stability) (s.saturated2 additionLawsExistIff)) (s.pointCount additionLawsExistIff) (s.levelGeometry additionLawsExistIff)
    (s.combinedEstimate2 additionLawsExistIff s.finiteness5 LaurentBasics.field_arithmetic_inputs.separationBound2)

theorem ArithmeticModel.exists_derivation_adapted_chart : ArithmeticModel.GoodModelExistence :=
  have hCover := finite_cover_and_regular_evaluations cone_reduction_inputs.exists_local_sheets_of_covering localized_chart_point_facts
  realization_from_affine_cover additionLawsExistIff cone_reduction_inputs.cover localized_chart_point_facts hCover (derivation_compatibility_of_cover localized_chart_point_facts hCover)
    (affine_point_bounds_reduction cone_reduction_inputs.bounded localized_chart_point_facts)
    (affine_cover_condition_reduction cone_reduction_inputs.card_weightLevel_sqrt_growth cone_reduction_inputs.bound32 localized_chart_point_facts)

theorem Core.field_arithmetic_inputs : Core.FieldArithmeticInputs := by
  have s := Normalization2.volume_estimate_steps
  have ratio_input := s.ratio_input additionLawsExistIff
  have lawExists := s.lawExists additionLawsExistIff
  have normBound3 := s.normBound3 additionLawsExistIff ratio_input
  have slopeLower := s.slopeLower additionLawsExistIff ratio_input lawExists normBound3
  have slopeUpper := s.slopeUpper additionLawsExistIff ratio_input lawExists normBound3 slopeLower
  have closing_estimate := s.closing_estimate additionLawsExistIff closing_condition s.ratioData
  have slope_gap_input := s.slope_gap_input additionLawsExistIff closing_condition ratio_input normBound3 closing_estimate
  have slopeGap := s.slopeGap additionLawsExistIff slopeLower slopeUpper slope_gap_input
  have ratioBound := s.ratioBound additionLawsExistIff ratio_input normBound3 slopeLower slope_gap_input (s.lower_estimate additionLawsExistIff)
    (s.evaluation_bound2 additionLawsExistIff l2_extension_estimate (s.evaluation additionLawsExistIff))
  have finalBound2 := s.finalBound2 additionLawsExistIff slopeLower closing_estimate slopeGap ratioBound s.base_estimate s.derivEstimate
  exact ⟨ratio_input, lawExists, normBound3, slopeLower, slopeUpper, s.common additionLawsExistIff, s.local_estimates additionLawsExistIff closing_condition normBound3 slopeLower, closing_estimate,
    slope_gap_input, slopeGap, s.evaluation additionLawsExistIff, s.lower_estimate additionLawsExistIff, ratioBound, s.derivEstimate, finalBound2,
    s.dual additionLawsExistIff slopeLower closing_estimate slope_gap_input finalBound2, s.lowerBound additionLawsExistIff normBound3 (s.diamond additionLawsExistIff closing_condition independent_differential_extension),
    s.limit s.ratioData, ChartCover2.analytic_chart_steps.localVariation, Count2.section_counting_steps.levelGeometry additionLawsExistIff, Count2.riemann_roch_dimension_formula, ArithmeticModel.exists_derivation_adapted_chart,
    bounded_derivation_facts2⟩

end ArithmeticCore.MilnorWood2
