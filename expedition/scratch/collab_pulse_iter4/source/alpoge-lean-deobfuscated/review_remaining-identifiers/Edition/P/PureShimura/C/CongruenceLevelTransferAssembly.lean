/- Reading edition
Derives a uniform congruence-level statement over all dimensions by applying the
congruence level transfer and discharging its constant-dependent implication.
-/

import P.PureShimura.A.AutomorphyFactorTransfer
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitModularApproximationStatements
import P.PureShimura.L.LevelCongruenceCompatibilityBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.logDisc
open Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A
open W (FrameworkConditions isIrreducibleDatum AdmissibleExtension reindexRat CoordinateRankEmbedding Int)
open EntrywiseAnalyticAt (ProjectiveThetaImageInvariance domainActionMatrix ActiveKeysBounded)
open EntrywiseAnalyticAt.P (base_point_mem_domain)
open N (isAutomorphismMatrix movesTo)
open Z.Lattice5 (realAut_of_intAut map_ofReal movesTo_map_ofReal)
variable {H D : Datum2} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
variable (s' : isIrreducibleDatum H) (s : isIrreducibleDatum D) (b : AdmissibleExtension H D φ N X)
include s' s b
omit s' s b
variable (cn : ProjectiveThetaImageInvariance) (k : ModelDimensionFormula) (inner_frame_apply_eq_matrix_sum : BoundedThetaSetupExists) (red : AdaptedPolynomialBasis) (periodLinearMap : F.FiniteTranslatesMeetingReducedSet) (homogeneous4 : EntrywiseAnalyticAt.automorphicFormsClosure) (bp : EntrywiseAnalyticAt.finiteCover) (sl : EntrywiseAnalyticAt.localSliceParametrization) (guardedPhi : EntrywiseAnalyticAt.SideFactorFamily)
  (fg : ProjectiveEmbeddingFromForms) (congruence_level_transfer : LevelCongruenceExplicitStatement)
include cn k inner_frame_apply_eq_matrix_sum red periodLinearMap homogeneous4 bp sl guardedPhi fg congruence_level_transfer
theorem congruence_transfer_consequence : cutOutWeightBoundExplicit := fun n => (congruence_level_transfer n).imp_of_const fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, hQAux, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, hFirstCond, hSum, hCubic, hEstimate⟩ := exists_automorphy_factor2 cn k inner_frame_apply_eq_matrix_sum red periodLinearMap homogeneous4 bp sl guardedPhi fg congruence_level_transfer D H φ N N s s' b
  exact ⟨q, j, q0, hQAux, hSum, hFirstCond, fun M w f F => hCubic _ _ w f (dvd_mul_right 3 M) (t M) (ModelValuationsAndHeights.K.homogeneous_of_dvd_level F (dvd_mul_left _ _)), hEstimate⟩
end PureShimura2.ModularFunctionBounds.logDisc
