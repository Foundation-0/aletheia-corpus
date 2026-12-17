/- Reading edition
Combines analytic, Lie-theoretic, modular and finiteness inputs with a growth function to
conclude the projective image bound statement for that growth function.
-/

import P.SpecialPoints.C.CompactRealizationOfClosurePoints
import P.SpecialPoints.W.WittFamilyMonotoneBounds
import P.SpecialPoints.I.IsolatedDefinablePointBounds
import P.SpecialPoints.P.ProportionalAutomorphicFamilies
import P.SpecialPoints.P.PackagedSlashAndHeightStatements

set_option autoImplicit false
namespace PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
open PureShimura2
theorem projective_image_bounds_main (lv : F.CanonicalHeights2) (hDistLe6 : ThetaBaseExistence) (it : HasLocalProductExpansion.AlgebraicRelationProperty) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (hc : Lie.Comparison2) (tensor2 : SubdataAndModularForms.ModelDimensionFormula) (tr : SubdataAndModularForms.HasPairedFlagTransfer) (gp : SubdataAndModularForms.QuadraticFieldExtensionBound) (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge)
    (down2 : ModelValuationsAndHeights.PrimeZeroLocusOpenDense) (f1 : ModularFunctionBounds.LinearProjectiveEmbedding) (hIL : HomogeneousEquationDegreeCutoff) (bounded_contracting_stabilizers : BoundedContractingStabilizers (A 20)) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : RankEmbeddingsFromSampling F :=
  projectiveImage_main monoElt gp Morphism3.first_joint_of_inputs (Morphism3.eval_homogeneous_scaling lv hDistLe6 it ho) (controlledTensor hDistLe6 down2 monoElt f1) (bounded_projective_closure_reduction monoElt hIL) (IndexBound.slash_lift_statement tensor2 tr)
    (projective_image_core_assembly monoElt gp (controlledTensor hDistLe6 down2 monoElt f1) (IndexBound.local_free_action_statement hc)) bounded_contracting_stabilizers F g
end PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
