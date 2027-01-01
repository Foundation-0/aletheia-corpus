import Ising.Shared.Lattice.CurrentResponse.Switch
import Ising.Shared.Lattice.CurrentResponse.Cube
import Ising.Shared.Lattice.CurrentResponse.Cavity

/-!
# Random-current responses: main file of the module `curResp_`

Random-current identities for the zero-field Ising model on finite graphs: the claims
P2-CURRENT-RESPONSE-v1, P2-EDGE-DELETION-v1, P2-PLAQUETTE-CROSSING-v1, P2-CUBE-PAIRING-v1 and
P1-CAVITY-v1 of the upstream package. All 22 locked statements of the skeleton are proved,
with their locked signatures, in the stage files imported here:

* `CurRespSwitch.lean` (U1): `curResp_switch`.
* `CurRespSpin.lean` (U2): `curResp_hasDerivAt_corr`.
* `CurRespPivot.lean` (U2-U4): `curResp_cov_eq`, `curResp_cov_pivotal`, `curResp_log_deriv`,
  `curResp_homog_deriv`, `curResp_cov_oddPivotal`; the key step is the fibre identity
  `curResp_oddPivotal_weight`: `W^{A,∅}[f A-odd pivotal] = sinh J_f cosh J_f W^{A Δ f,∅}[u ↮ v]`.
* `CurRespEdge.lean` (U5): `curResp_insert`, `curResp_edge_pgf`, `curResp_edge_factorial`,
  `curResp_alpha_delta`, `curResp_pivCount_rec`, `curResp_reduced_response`.
* `CurRespChannels.lean` (U6): `curResp_channels`, `curResp_crossing_defect` (general
  four-terminal form, without the plaquette symmetry).
* `CurRespCrossing.lean` (U7): `curResp_crossing_lower`, `curResp_torus_crossing`.
* `CurRespCubeSym.lean`, `CurRespCube.lean` (U8): `curResp_corr_map`, `curResp_cube_pairing`.
* `CurRespCavity.lean` (U9): `curResp_reinsert`, `curResp_square_cavity`,
  `curResp_quotient_algebra`.

Supporting files: `CurRespDefs.lean` (definitions), `CurRespExt.lean` (sub-graphs, the
random-current expansion for couplings of any sign, one-bond insertion), `CurRespTorusGeom.lean`
(the two disjoint paths of the holed torus).
-/
