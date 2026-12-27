# Packing, spinning and making: definitions, theorems and limits

This report states the definitions and theorems behind `FINDINGS.md`. Every statement below names a theorem with its file and line under `lean/PackingGyroFab/`. Quantities are whole numbers, fractions, or numbers `a + b sqrt(d)` with fractions `a` and `b`. Their order is decided by comparing squares, so no decimal number occurs.

## 1. The golden ratio

**The ring.** `phi` is the positive solution of `x^2 = x + 1`. Numbers `a + b phi` with whole `a` and `b` form a ring. The norm is `N(a + b phi) = a^2 + a b - b^2`, and the norm of a product is the product of the norms ({{Golden/norm_mul}}). An element has an inverse iff its norm is 1 or -1 ({{unit_iff}}).

**Fibonacci numbers.** `F(n+2) F(n) - F(n+1)^2` is 1 or -1 in turn ({{cassini}}). Powers of `phi` are `phi^(n+1) = F(n) + F(n+1) phi` ({{phi_pow}}), so these elements have norm 1 or -1 in turn ({{fib_unit_norm}}).

The error of a Fibonacci fraction is exact: `abs(F(n) phi - F(n+1)) * phi^n = 1` ({{fib_error_exact}}). In whole numbers this reads `F(n+1)^2 - F(n+1) F(n) - F(n)^2 = (-1)^n` ({{fib_error_int}}).

**How badly fractions fit.** Measure a fraction `p/q` against a number `t` by `q abs(q t - p)`. For `phi` this is never below `2 - phi`, about 0.38 ({{golden_floor}}), and `2/1` attains it ({{golden_floor_sharp}}).

For Fibonacci fractions the value times `sqrt(5)` is `1 - (-1)^n (phi - 1)^(2n)`, which comes close to 1 from both sides ({{fib_miss}}). Every second one is therefore below `1/sqrt(5)` ({{below_root_five}}).

**Comparison with `sqrt(2)`.** Let `c` be a fraction with `8 c^2 >= 1`. Then `sqrt(2)` has fractions with value below `c` and denominators as large as wanted. If also `5 c^2 < 1`, every fraction with value at most `c` for `phi` satisfies `q^2 (1 - 5 c^2) <= 2 c^2` ({{golden_versus_root_two}}).

For `c = 9/25` no fraction reaches the bound for `phi` ({{floor_none_claim}}), while `577/408` does for `sqrt(2)` ({{miss_root_two_claim}}). For `c = 11/25` only denominators up to 3 remain ({{floor_tight_claim}}). A fraction fits itself without error, so it has no such bound ({{fraction_has_no_floor}}).

## 2. Points on a circle

Take a circle of length 1 and a step `t` between 0 and 1. Point `k` lies at the fractional part of `k t`. The gap at a point is the distance to the next one.

**At most three distances.** Suppose `N` points are all different. Let point `a` be the nearest after point 0, at distance `x`, and let point `b` be the nearest before it, at distance `y`.

Then the gap at point `i` is `x` for `i < N - a`, it is `y` for `i >= b`, and it is `x + y` otherwise ({{three_distances}}). If `N = a + b`, the third case is empty ({{two_distances}}). Such `a` and `b` always exist ({{nearest_exists}}). This holds for every step in an ordered ring, fraction or not.

**The golden step** is `phi - 1`. Its mirror image `2 - phi` gives the same distances ({{Nearest.mirror}}). At a Fibonacci count both distances are powers of `phi - 1` ({{fibonacci_two_gaps}}). Steps that are quotients of Fibonacci numbers also give at most two distances at Fibonacci counts ({{fibonacci_fraction_two_gaps}}).

**What the golden step does well.** For every count `N >= 2` at once, `N` times any gap is at least `2 - phi` ({{golden_gap_floor}}). A fraction `p/q` loses this at once: with more than `q` points, two of them coincide ({{fraction_returns}}).

**What it does not do.** The ratio of largest to smallest gap is `phi` if `N` is a Fibonacci number and `phi + 1` otherwise ({{golden_spread}}). It jumps between 8 and 9 points ({{ratio_jumps_after_eight}}).

For a single known count `N` the step `1/N` gives ratio 1, so the golden step is never the best one ({{golden_never_best_for_known_count}}). The step `sqrt(2) - 1` is worse than golden at 6 points, with ratio `2 + sqrt(2)` ({{root_two_spread}}).

## 3. Lattices and touching balls

A lattice is given by its Gram matrix, the table of products of basis vectors. All entries are whole numbers. Balls around the lattice points with squared radius `r` do not overlap iff `4 r` is at most the smallest squared length `m` ({{balls_disjoint_iff}}). The squared density, without the factor for the volume of a unit ball, is `(m/4)^n / det`.

**All shortest vectors.** A search in a finite box settles the question for the whole lattice, because a sum of squares bounds every coordinate ({{shortest_of_box}}).

| Lattice | Contacts per ball | Squared density | Theorem |
|---|---|---|---|
| square | 4 | `1/16` | {{z2_shortest}} |
| hexagonal | 6 | `1/12` | {{a2_shortest}} |
| cubic | 6 | `1/64` | {{z3_shortest}} |
| body-centred cubic (BCC) | 8 | `27/1024` | {{bcc_shortest}} |
| face-centred cubic (FCC) | 12 | `1/32` | {{fcc_shortest}} |
| cubic, four dimensions | 8 | `1/256` | {{z4_shortest}} |
| `D4`, four dimensions | 24 | `1/64` | {{d4_shortest}} |

The ratios are `4/3` ({{hexagonal_over_square}}), 2 ({{fcc_over_cubic}}), `27/16` ({{bcc_over_cubic}}), `32/27` ({{fcc_over_bcc}}) and 4 ({{d4_over_cubic}}).

**Upper bounds.** Two different shortest vectors of any lattice are at least 60 degrees apart ({{sixty_degrees}}). In the plane at most six equal discs touch one of the same size, in a lattice or not ({{planar_kissing}}).

The regular hexagon attains this ({{regular_hexagon_attains}}). No plane lattice with a whole-number Gram matrix is denser than the hexagonal one ({{hexagonal_densest}}). Lattices with fractions as entries are covered by scaling.

**Contacts do not order density.** One lattice has 6 contacts and squared density `125/4598`, more than BCC with 8 contacts. Another has 8 contacts and is less dense than BCC ({{contacts_do_not_order_density}}).

## 4. Bearings and polygons

Balls roll between an inner ring of radius `ri` and an outer ring of radius `ro`, which turn at `wi` and `wo`. Without slip, cage and balls turn at `wc = (wi ri + wo ro)/(ri + ro)` and `ws = (wo ro - wi ri)/(ro - ri)`, and no other speeds avoid slip ({{no_slip_iff}}).

With the outer ring fixed, the cage turns slower than half the inner speed ({{cage_below_half}}). With radii 3 and 5 and speeds 5 and -3 it stands still, although the mean speed is 1 ({{cage_is_not_the_mean}}).

**How many balls fit.** Balls of radius `r` have their centres on a circle of radius `R`. They are clear of each other if all centres are at least `2r` apart. Let `t` be a fraction with `t^2 (R^2 - r^2) <= r^2`.

The addition rule of the tangent, applied to `t` step by step, then yields a whole number that no clear arrangement exceeds ({{ball_bound}}).

For `R = 5` four balls of radius `7/2` fit and no more ({{ring_four_claim}}), but only three of radius `18/5` ({{ring_three_claim}}), although four diameters are shorter than the circle ({{diameters_overcount}}).

**Polygon and circle.** Let the corners of a polygon lie on a circle. A point that divides an edge of length `s` in the ratio `x` to `1 - x` lies inside, and `R^2` minus its squared distance from the centre is `x (1 - x) s^2` ({{chord_point}}, {{edge_inside}}).

Three points on the circle determine its radius ({{circle_curvature}}). Three points on one edge span no area at all ({{edge_curvature}}).

When every arc is halved, the gap at the middle of an edge falls to between a quarter and a half of its size ({{sagitta_halving}}). It never reaches zero ({{never_round}}).

## 5. Spinning bodies

A rigid body turns freely about its centre of mass. `L` is the angular momentum in the frame of the body and `I1 < I2 < I3` are its moments of inertia. The motion follows `dL/dt = L x w` with `w = (L1/I1, L2/I2, L3/I3)`. Set `alpha = 1/I1 - 1/I2` and `beta = 1/I2 - 1/I3`; both are positive.

**Sign.** The equations in components are {{euler_components}}. The version with the opposite order in each difference, `dL1/dt = (1/I2 - 1/I3) L2 L3` and so on, describes the same motion backwards in time ({{euler_reversed}}). Conservation and stability hold for both.

**Two conserved quantities.** `L^2` and `2T = L1^2/I1 + L2^2/I2 + L3^2/I3` have rate zero as polynomials ({{conserved}}). They satisfy `L^2/I3 <= 2T <= L^2/I1`, with equality on the left only on the third axis and on the right only on the first ({{energy_bounds}}).

**First and third axis.** `2T - L^2/I3 = (alpha + beta) L1^2 + beta L2^2` ({{major_eq}}) and `L^2/I1 - 2T = alpha L2^2 + (alpha + beta) L3^2` ({{minor_eq}}). Both are conserved and vanish only on their axis. A state that starts near the axis stays near it, with an explicit factor ({{major_axis_stable}}, {{minor_axis_stable}}).

**Middle axis.** Here `2T - L^2/I2 = alpha L1^2 - beta L3^2` ({{middle_eq}}) has no fixed sign. Small errors grow with a rate whose square is `alpha beta L^2 > 0`; at the other two axes the square is negative ({{linear_rates}}, {{linearization}}).

**The flip.** Suppose `a r = beta l c`, `c r = alpha a l` and `l r = (alpha + beta) a c`. Then `L(u) = (2 a u, l (u^2 - 1), 2 c u)/(1 + u^2)` solves the equations exactly, where `u` grows at rate `r u` ({{flip_is_motion}}).

The motion starts as near as wanted to one end of the middle axis and comes as near as wanted to the other ({{middle_axis_flips}}).

Halfway, at `u = 1`, the component along the middle axis is zero ({{flip_halfway}}). During the whole flip `L^2` and `2T` are fixed ({{flip_level}}). For moments 3, 5, 8 the values are `a = 3`, `c = 4`, `l = 5` and `r = 1/2` ({{plate_flip}}).

**Friction.** Internal friction of strength `k` is modelled by `dL/dt = L x (w + k L x w)`. It keeps `L^2` and lowers `2T` at the rate `2 k (L x w)^2` ({{friction_rates}}). This rate is zero only on the axes ({{slip_zero_iff}}).

The quantity that keeps the first axis stable now grows, and the one for the third axis falls ({{friction_on_axes}}). The same holds for any loss of energy at fixed `L^2`, whatever its cause ({{any_loss}}).

So a body that spins about its first axis and loses energy inside turns towards its third axis. The satellite Explorer 1 showed this in 1958. Three exact steps for moments 3, 5, 8 lead from `(6, 3, 2)` to `(2, 3, -6)` and lose `20/3` of `2T` ({{friction_leaves_first_axis}}).

**What loss does not guarantee.** If every step removes at least a fixed share `q` of `2T - L^2/I3`, the distance to the third axis falls below any bound ({{settles_on_major}}). Without such a share it need not: in one sequence the energy falls at every step and the state stays away from the axis ({{loss_is_not_enough}}).

**Steps in time.** The midpoint step, in which the rate is taken halfway between old and new state, keeps `L^2` exactly and loses exactly the friction term of `2T` ({{step_exact}}). The plain step, which uses the old state only, adds `h^2` times a positive amount to both, except on the axes ({{explicit_step_drifts}}).

**Symmetric tops.** If `I1 = I2`, the component `L3` is fixed and the other two turn at the constant rate `(I3 - I1)/I1 * w3` ({{top_equations}}, {{turn_rate_spin}}). Tilt and spin are both kept, so the axis of symmetry is neutral ({{top_neutral}}).

A spin about an axis across it is not stable: the slightest tilt lets it drift all the way round, at a steady rate ({{equator_not_stable}}).

**Which moments occur.** Moments of real masses satisfy `I3 <= I1 + I2`, with equality only for flat bodies ({{moments_triangle}}). No body has moments 1, 2, 4 ({{no_body_one_two_four}}). The plate with 3, 5, 8 is made of four masses ({{plate_realized}}).

## 6. Building up and cutting away

A solid is a set of unit cubes of the grid, called cells.

**Building.** Choose one of the six grid directions as up. Cells in the lowest layer rest on the plate. Every other cell must rest on a cell in the layer below that is at most `m` cells away sideways; `m` is the reach.

The strict rule counts steps along the grid (`diamond`), the generous rule allows `m` cells in both sideways directions (`square`), and the round rule lies between them ({{rules_nested}}). Below, positive results use the strict rule and negative results the generous one, so each holds for the round rule as well.

**Cones.** Every cell of a built solid lies in the upward cone of some cell on the plate ({{Built.in_cones}}), and each such cone can be built ({{cone_built}}). Solids built on the same plate can be built together ({{Built.union}}).

**Direction matters.** For every reach there is a bracket that cannot be built upright and can be built lying on its side, even with reach 0 ({{turning_helps}}).

**Sometimes no direction works.** The jack is six arms of length `m + 1` around one cell. With reach `m` it needs support in all six directions ({{jack_needs_support}}). So does a ball, a convex solid, if its radius `r` satisfies `(m+1)^2 + 1 <= 2r` ({{ball_needs_support}}). For every reach there is a convex solid of this kind ({{convex_may_need_support}}).

**Cutting.** A tool comes straight from one of the six directions. It clears a disc of radius `r` and the whole column behind it. A cell can be cleared if some position of the tool covers it and touches no cell of the solid. For `r = 0` this means that the ray from the cell towards the tool misses the solid ({{ray_clears_iff}}).

A solid can be cut with radius `r` if every cell outside it can be cleared. For one tool shape this says that the outside is a union of shifted copies of the tool ({{machinable_iff_union}}). A second pass with the same tool clears nothing new ({{second_pass}}).

**Closed voids.** If a void is walled in on all faces, a straight line that starts inside stays inside or meets the solid ({{enclosed_line}}). This holds for all directions with fractions as components, not only for the grid.

So no cell of the void is visible from outside ({{enclosed_unseen}}), and no chain of straight pieces leads out ({{enclosed_route}}).

**Open but hidden.** A channel one cell wide runs `l` cells along one direction and then `h` cells along another. If `l >= 3` and `h >= 2`, its end is joined to the outside by a walk through faces, but no straight line in any direction reaches it ({{connected_but_unreachable}}, {{elbow_unseen}}). A broken line with two pieces does reach it ({{elbow_two_segments}}).

The lengths matter: in the channel with 2 and 1 cells the end is visible ({{short_elbow_seen}}).

**Inner corners.** A round tool with `r >= 1` never clears the innermost cell of a square corner ({{corner_remains}}). The cells that stay are known exactly ({{corner_clears_iff}}): 1, 3, 5, 8, 10, 14, 19 and 23 per layer for radius 1 to 8 ({{corner_counts}}).

In the plane without a grid, a square of side `2r/7` at the corner always stays, for every radius ({{smooth_corner_rest}}). A pocket with square corners is built without any reach, but every tool with `r >= 1` leaves material in it ({{pocket_needs_building}}).

**Neither process covers the other.** Let `k >= 1`, and let `m` and `r` be any whole numbers ({{processes_differ}}).

| Solid | Building | Cutting | Building, then cutting |
|---|---|---|---|
| `vaulted k`: a block with a closed void under a pointed roof | upwards with reach 1 | impossible for every tool | possible |
| `jack (m+1)`: six arms | needs support in every direction at reach `m` | possible with radius `r` | possible |
| `armed k m`: the block with the void and six arms | needs support in every direction at reach `m` | impossible for every tool | possible with reach 1 and radius `r` |

"Building, then cutting" means that a larger solid is built and the rest is cut away. It covers each process alone ({{hybrid_of_buildable}}, {{hybrid_of_machinable}}), and by the third row it does strictly more.

**Joining parts.** Two solids that can each be cut may form one that cannot: a pot and its lid ({{joined_parts}}).

## 7. Certificates

| Kind | What an accepted certificate proves | Tests | Genuine | Altered | `sound` |
|---|---|---|---|---|---|
{{KINDS}}

"Tests" is the number of conditions the checker evaluates. Every test is always evaluated, so one certificate can show several faults. All <<pairs>> pairs of kind and fault occur, <<alone>> of them as the only fault.

## 8. How it was checked

| Check | Result |
|---|---|
| Build | <<modules>> modules, no warning, no import from outside the core library |
| Kernel replay from an empty environment | passes |
| Axiom report for each of the <<theorems>> theorems | only `propext`, `Classical.choice`, `Quot.sound`; <<nochoice>> without `Classical.choice`, <<noaxiom>> without any |
| Constants of the project, theorems included | <<constants>> audited, none depends on another axiom |
| Certificates in Lean | <<good>> verdicts and <<good>> claims for genuine ones, <<bad>> exact fault lists for altered ones |
| Random alterations | <<mtot>>: <<macc>> accepted by both checkers, <<mrej>> rejected by both with the same tags in the same order |
| Malformed inputs | <<malformed>> refused, <<reasons>> different reasons |
| Interpreter modes | `-I -B`, `-I -O -B` and `-I -B -W error` print identical bytes and nothing on the error stream |

The scans in `python/test_packing_gyro_fab.py` recompute the theorems on small cases without the checker:

| Scan | Cases | Comparisons |
|---|---|---|
| Spacing | all steps `p/q` with `q <= 21`; the golden step for 2 to 150 points; the best fraction for each denominator up to 400 | <<scan_spacing>> |
| Packings | all plane lattices with entries up to 12; five lattices from coordinates; 27 ball sizes on a ring; 36 points of a circle | <<scan_packings>> |
| Bodies | all moments up to 6 with small states; all pairs of whole-number states with `L^2 = 49` for two bodies | <<scan_bodies>> |
| Solids | the families of section 6 for small sizes; 1,500 random solids in a cube of side 3 | <<scan_solids>> |
| Lines | exact rays from the ends of six channels and from a closed void | <<scan_lines>> |

Of the 1,500 random solids, <<solids_built_not_cut>> can be built at reach 1 with the generous rule but not cut with a one-cell tool, and <<solids_not_built_cut>> can be cut but not built. The scans sample directions of lines; the theorems cover all of them.

## 9. Known results and what is added

N0, known: the ring of `phi`, the identities of Cassini and Binet, the theorem of Hurwitz on `sqrt(5)`, and the three distances conjectured by Steinhaus. Also known: densities and contacts of the lattices above, and Lagrange's result that the hexagonal lattice is the densest in the plane.

Known from mechanics: the rolling speeds in a bearing, Euler's equations, Poinsot's bounds, the turnover about the middle axis seen by Dzhanibekov, and the major axis rule learned from Explorer 1.

Known from manufacturing: support by overhang angle, tool access by line of sight, rounded inner corners, and the fact that closed voids can be printed but not milled.

N1, known parts newly combined: one development in the core library of Lean, in exact numbers throughout, with certificates that two independent programs check. This includes the three families of solids that separate building, cutting and both together, for every reach and every tool radius.

The attributions are the usual ones. No literature search was made, and no new principle is claimed.

## 10. Limits

**Packing.** Contacts per ball in three and four dimensions are counted for the listed lattices only. That no arrangement of any kind does better is not proved here. Neither is the densest packing in three dimensions.

**Bearings.** The bound for balls on a ring is reached in the stored examples. It is not proved that the bound is reached for every pair of radii.

**Bodies.** Stability is proved for states that share the conserved quantities, and exact motions are given in closed form. General solutions in continuous time are not constructed. Friction is the one model stated in section 5.

**Solids.** Cells are unit cubes, so a slope is a whole number of cells per layer. Building uses the six grid directions, not tilted ones, and ignores bridging, warping and loose powder in closed voids. Tools are straight, as long as needed, and have no holder; clamps and the order of cuts are not modelled.

**Channel.** The theorem on the bent channel covers straight lines in all directions with fractions as components, for the stated lengths. Curved or jointed tools are a different case; two straight pieces suffice to reach the end.

**Software.** The Python checker is tested against Lean on <<leanpy>> certificates, but no proof covers it. Nothing was fitted to data.
