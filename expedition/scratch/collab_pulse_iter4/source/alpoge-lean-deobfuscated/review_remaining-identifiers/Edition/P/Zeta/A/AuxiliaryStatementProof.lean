/- Reading edition
Establishes an auxiliary statement by composing several previously proved filter and
weight constructions into a single term proof.
-/

module

public import P.Zeta.P.ProfileFamilyConstructionAssembly
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.D.DepthOnePlateauApproximation
public import P.Zeta.S.SegmentOutputsAssembly
public import P.Zeta.I.IterationTheoremAssembly
public import P.Zeta.D.DyadicRefinementAndDominanceTransfer
public import P.Zeta.F.FilterTheoremAssembly
public import P.Zeta.M.MainApproximationStatement

@[expose] public section

noncomputable section

namespace ZetaTheory

theorem auxiliary_statement_proof : profileFamilyStatement :=
  ProfileFamilyConstruction.profile_family_of_stage_inputs bandApproximant_exists
    (SieveParams.towerOutputBound.depth_one_plateau_of_main_approx bandApproximant_exists (BlockIndex3.mainApproximation_of_hypotheses (Filter.filter' bandApproximant_exists) bandApproximant_exists))
    (MatrixExpBound.iteration_statement_holds bandApproximant_exists (WeightedStepFiberCompatibility.dyadic_refinement_transfer_of_band_approximant bandApproximant_exists))
    (SieveParams.IndexSize.segment_outputs_assembly bandApproximant_exists (BlockIndex3.mainApproximation_of_hypotheses (Filter.filter' bandApproximant_exists) bandApproximant_exists)
      (Filter.filter' bandApproximant_exists))

end ZetaTheory
