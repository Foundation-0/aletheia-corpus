/- Reading edition
Derives monodromy semisimplicity from the finiteness branch hypotheses,
then supplies those hypotheses from the combined analytic input.
-/

import P.SpecialSubvarieties.A.AuxiliaryEncodingForIntertwinerLifting
import P.SpecialSubvarieties.F.FinitenessStatementAssembly
import P.SpecialSubvarieties.A.AnalyticInputObligationDischarge

open FinitenessBranchBridge in
theorem FinitenessBranchBridge.monodromy_semisimplicity_of_auxiliary_input (o : Hypotheses) : PureShimura2.MonodromySemisimplicity :=
  PureShimura2.baseMultiplicity.monodromy_semisimplicity_of_auxiliary_input (preliminary_consequence_input o) (prelim_auxiliary_hypothesis o) (prelim_reduction_hypothesis o) (prelim_reduction_input o) ZilberPinkAssembly2.norm_sq_variation_bounds (aux_final_consequence o) (bridge_domain_step_input o) (bridge_level_step_input o) (number_field_height_props o)
    (size_bound o) (rank_structure o) fun S => aux_flag_consequence o S (uniform_kernel_level_bound o S) (companion_branch_scheme o S) (effective_companion_assembly o S)
theorem FinitenessBranchBridge.monodromy_semisimplicity_of_combined_input : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds → PureShimura2.MonodromySemisimplicity := fun h => FinitenessBranchBridge.monodromy_semisimplicity_of_auxiliary_input ⟨h.zeroFreeRegion, h.ch⟩
