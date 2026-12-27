# Rigid frames, prestress, buckling and straight falls: exact statements checked by Lean

This folder proves 543 theorems in Lean 4.37.1 without any external library and pairs them with 142 test inputs for exact certificates.
A certificate is a list of fractions that proves one fact about one frame, column or fall. A Python program and the Lean kernel both check it.

| Result | Lean source | Exact example |
|---|---|---|
| Flexes minus self-stresses equals `d V - E - d (d + 1) / 2`, for every graph whose joints are not squeezed into too flat a set | `Rigidity.lean:336 maxwell_calladine` | double banana in space: count 0, yet one flex and one self-stress |
| `K(3,3)` has a self-stress exactly when its six joints lie on a conic (first three joints not in line) | `Conic.lean:199 k33_stress_iff_conic` | general position 0 and 0; unit circle 1 and 1 |
| A stabilizing prestress leaves only trivial second-order motions | `Prestress.lean:191 second_order_rigid` | three joints in line, forces 2, 2, -1 |
| Reversing every force turns stabilizing into destabilizing | `Prestress.lean:178 destabilizes_neg_iff` | the same line, forces -2, -2, 1 |
| Every allowed placement in any dimension is congruent, under two rank conditions | `Global.lean:98 global_congruent` | square of cables 1 with crossing struts -1 |
| One bent shape of zero energy at a load where no shape has less proves that load critical, for any number of links | `Column.lean:75 threshold_exact` | `k = 3`, `L = 2`: load 3 for two links, 3/2 for three |
| The cusp potential has two wells exactly when `4 a^3 > 27 b^2`, if cubics that change sign have a root | `Cusp.lean:378 double_well_iff` | `a = 3`: three equilibria at `b = 1.99`, one at `b = 2.01` |
| The snap releases `27 r^4 / 4` at the wall and jumps by more than `3 r` just past it | `Cusp.lean:433 fold_release`, `Cusp.lean:439 snap_through` | `a = 3`, `b = 2`: jump 3, energy 27/4 |
| On a level base, zero drift and zero spin hold exactly when both ground balances hold at every step | `Collapse.lean:224 zero_drift_iff` | two-bay truss falls 12/25 with no sideways motion |
| Cuts made in mirror pairs keep the balance, for every force law that respects the mirror | `Collapse.lean:388 symmetric_cuts` | truss and two-storey braced frame |
| Supports on one side only give a moment of at least `M (g - a) d` | `Toppling.lean:29 asymmetric_cut_moment` | 180 against a bound of 100 |
| The least counter-cut is the full mirror column if no column stands farther out | `Toppling.lean:162 mirror_cut_least` | columns at -1, 1, 3 with force 10: cut 10 |

Four usual phrasings are false, and the corrected statements are proved.

| Usual phrasing | What holds |
|---|---|
| `V'` is monotone when `4 a^3 < 27 b^2` | Only when `a <= 0`. At `a = 3`, `b = 4` there is at most one equilibrium but no monotonicity (`Examples.lean:90 single_but_not_monotone`) |
| An asymmetric cut gives a moment of at least `M g d` | True while the frame is held up. At release a uniform beam's support drops to `M g / 4`, so the moment is smaller (`Toppling.lean:87 uniform_beam_release`) |
| Symmetric cuts keep the width | They keep the centre line. The width can grow from 2 to 4 (`Collapse.lean:419 symmetric_spread`). It stays if loaded members are vertical (`Collapse.lean:268 footprint_fixed`) |
| Balanced horizontal forces and vertical moments suffice | The horizontal forces must also act at one height (`Collapse.lean:412 level_base_needed`) |

Tests: 52 genuine certificates accepted, 68 tampered ones rejected with the same faults by Python and Lean, 22 malformed inputs refused by Python.

Limits: these are point-mass and rigid-link models with exact time steps. They are no guide for real demolition. A rejected certificate does not prove the opposite claim.

Novelty: the mathematics is known (N0). The library-free Lean proofs and the certificate format are new work on known results (N1). Nothing here is claimed as new mathematics.
