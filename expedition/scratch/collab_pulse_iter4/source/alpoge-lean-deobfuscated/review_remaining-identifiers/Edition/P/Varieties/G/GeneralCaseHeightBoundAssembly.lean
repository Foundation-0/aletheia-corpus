/- Reading edition
Packages auxiliary hypotheses and combines them with general type estimates and chart data
to establish the imported general case height bound.
-/

import P.Varieties.P.ProjectionHeightPrimaryStep
import P.Varieties.C.ConductorHeightJacobianStep
import P.Varieties.G.GoodReductionHeightLiftStep
import P.Varieties.D.DescentToBirationalFiniteness
import P.Varieties.A.AutomorphismCountStep
import P.AdditionalResults.G.GaloisDiscriminantBound
import P.AdditionalResults.C.ComputableFactorialBound
import P.Varieties.B.BirationalCountAssemblyStep
import P.Varieties.G.GeneralCaseFromSpecializations
import P.Varieties.E.ExplicitHeightAndCoordinateBounds

namespace ProjectiveVarieties2.L

theorem general_case_auxiliary_input : RoadmapSteps where
  primaryStep := projection_height_bound_of_foundations
  jacobianStep := conductor_height_bound_of_inputs
  liftStep2 := good_reduction_bound_of_conductor_bound
  descentStep := birational_finiteness_of_height_bound
  countStep := automorphism_count_of_foundations
  galoisDiscBound := galois_discriminant_bound
  factorialBound2 := computable_factorial_bound
  countP := base_field_finiteness_of_counts
  importedLogarithmicGeneralBound := general_case_of_specialization_inputs

end ProjectiveVarieties2.L

theorem ProjectiveVarieties2.GeneralCaseStatement.importedLogarithmicGeneralBound : ProjectiveVarieties2.GeneralCaseStatement.ImportedGeneralCase :=
  have o := ProjectiveVarieties2.K.general_type_estimate_input
  have q := ProjectiveVarieties2.K.general_type_chart_input
  have l := q.basePoint o
  have c := q.chartAt o l
  ProjectiveVarieties2.L.general_case_of_all_inputs ProjectiveVarieties2.K.core_foundations_hold ProjectiveVarieties2.K.search_foundations_hold ProjectiveVarieties2.K.proof_roadmap ProjectiveVarieties2.L.general_case_auxiliary_input (ProjectiveVarieties2.E.height_constants_input.search ProjectiveVarieties2.E.definability_toolkit_holds) ProjectiveVarieties2.B.integral_log_tensor_expansion ProjectiveVarieties2.K.rational_frame_integrality
    ProjectiveVarieties2.K.height_tail_compactness_consequence ProjectiveVarieties2.K.point_bound_consequence ProjectiveVarieties2.F.good_reduction_main (q.chartMap o l c (q.chartData5 o l c))
    (q.assembleChart o l c (q.chartData5 o l c) (q.residue2 o) (q.ambientData o)) (q.pointData3 o l) (q.pick o)
