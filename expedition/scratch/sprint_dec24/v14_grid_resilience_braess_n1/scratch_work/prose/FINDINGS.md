# Findings

Each row gives an exact condition, a rational example and the theorem (file and line under `lean/GridResilience/`).

| Question | Exact answer | Example | Theorem |
|---|---|---|---|
| How far is a flow from least dissipation? | By the energy of its deviation | square with a brace: least value `14/5` | [[thomson_slack]], [[thomson]] |
| Can lower resistance or a new line raise dissipation? | Never | `3` falls to `14/5` | [[rayleigh]], [[new_line_saves]] |
| Can a new road slow everyone down? | Yes, by at most `4/3` for one road and affine delays | `3/2` to `2` | [[braess_example]], [[braess_ceiling]] |
| When, on the four-node example? | Iff `(2/3)(be-ga) < al d < 2(be-ga)` | `al = be = 1`, `ga = 0`: demand between `2/3` and `2` | [[braess_window]] |
| Can a new line overload an old one while losses fall? | Yes | `1` to `6/5`, limit `11/10`; safe transfer falls from `11/5` to `11/6` | [[thermal_braess]], [[capacity_falls]] |
| Flows after one outage | `f_e + LODF f_l`, both Kirchhoff laws hold | all 8 outages of a five-bus grid | [[lodf_solves]], [[lodf_unique]] |
| When do outage factors not exist? | Iff the line is a bridge | then feasible iff the island is balanced | [[bridge_iff_share_one]], [[bridge_outage_iff]] |
| Can one outage black out a safe grid? | Yes | five buses, loads at most 2/3 of limits, three further trips | [[cascade_deterministic]], [[blackout_of_cut]] |
| When is locking impossible? | If a cut must export more than its coupling | two buses: `P > k` | [[no_lock_of_cut]], [[pair_sharp]] |
| Is the cut test complete? | On trees yes, on meshes no | triangle at `9/5`: 10 percent spare on every cut, no locked state | [[tree_lock_iff]], [[mesh_gap]] |
| How stiff is a locked state? | At least 1 over the cost of routes to a common target | two buses: exactly `8/5` | [[locking_margin]], [[stiff_pos_iff_connected]] |
| How much negative stiffness can one line have? | Stable iff `0 < 1 + kR` | cosine `-7/25` on a triangle is still stable | [[negative_line_iff]], [[mesh_near_limit]] |
| Can droop replace inertia, or the reverse? | No: `P <= M R` and `P <= D W`, both needed, together enough | `M = 8`, `D = 2` | [[sizing_iff]] |
| Least inertia with an integrating governor | `max(P/R, P^2/(k W^2))`, zero damping is worst | `M = 8`, `k = 1/2`; `M = 6` fails | [[governor_sizing_iff]] |
| Does acceptance prove the claim? | Yes, for all 18 kinds | {GEN} accepted, {TAM} rejected with predicted faults | [[sound]], [[tampered_rejected]] |

## Verification

| Check | Result |
|---|---|
| Lean | {TOTAL} named theorems in 12 files; build without warnings; full replay from an empty environment; axioms `propext`, `Classical.choice`, `Quot.sound` only |
| Python | three modes, exit 0, empty error stream, identical output; {CHECKS} exact checks; all 94 pairs of kind and fault occur, 93 of them alone |

## Boundaries

Ingredients are classical (N0). One exact interface with machine-checked proofs and matching limits is N1, without a full literature search behind it. Models are direct current, lossless and lumped. Inertia theorems describe every solution of the equations; except for the ramp, they do not construct one. The Python checker is tested against the Lean one on {BOTH} certificates and is not itself verified.
