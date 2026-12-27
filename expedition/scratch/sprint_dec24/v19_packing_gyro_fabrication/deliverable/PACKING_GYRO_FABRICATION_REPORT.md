# Packing, spinning and making: definitions, theorems and limits

This report states the definitions and theorems behind `FINDINGS.md`. Every statement below names a theorem with its file and line under `lean/PackingGyroFab/`. Quantities are whole numbers, fractions, or numbers `a + b sqrt(d)` with fractions `a` and `b`. Their order is decided by comparing squares, so no decimal number occurs.

## 1. The golden ratio

**The ring.** `phi` is the positive solution of `x^2 = x + 1`. Numbers `a + b phi` with whole `a` and `b` form a ring. The norm is `N(a + b phi) = a^2 + a b - b^2`, and the norm of a product is the product of the norms (`norm_mul`, `Golden.lean:85`). An element has an inverse iff its norm is 1 or -1 (`unit_iff`, `Golden.lean:102`).

**Fibonacci numbers.** `F(n+2) F(n) - F(n+1)^2` is 1 or -1 in turn (`cassini`, `Golden.lean:163`). Powers of `phi` are `phi^(n+1) = F(n) + F(n+1) phi` (`phi_pow`, `Golden.lean:169`), so these elements have norm 1 or -1 in turn (`fib_unit_norm`, `Golden.lean:178`).

The error of a Fibonacci fraction is exact: `abs(F(n) phi - F(n+1)) * phi^n = 1` (`fib_error_exact`, `Golden.lean:250`). In whole numbers this reads `F(n+1)^2 - F(n+1) F(n) - F(n)^2 = (-1)^n` (`fib_error_int`, `Golden.lean:191`).

**How badly fractions fit.** Measure a fraction `p/q` against a number `t` by `q abs(q t - p)`. For `phi` this is never below `2 - phi`, about 0.38 (`golden_floor`, `Golden.lean:317`), and `2/1` attains it (`golden_floor_sharp`, `Golden.lean:337`).

For Fibonacci fractions the value times `sqrt(5)` is `1 - (-1)^n (phi - 1)^(2n)`, which comes close to 1 from both sides (`fib_miss`, `Golden.lean:346`). Every second one is therefore below `1/sqrt(5)` (`below_root_five`, `Examples.lean:25`).

**Comparison with `sqrt(2)`.** Let `c` be a fraction with `8 c^2 >= 1`. Then `sqrt(2)` has fractions with value below `c` and denominators as large as wanted. If also `5 c^2 < 1`, every fraction with value at most `c` for `phi` satisfies `q^2 (1 - 5 c^2) <= 2 c^2` (`golden_versus_root_two`, `Golden.lean:457`).

For `c = 9/25` no fraction reaches the bound for `phi` (`floor_none_claim`, `Suite/Golden.lean:55`), while `577/408` does for `sqrt(2)` (`miss_root_two_claim`, `Suite/Golden.lean:40`). For `c = 11/25` only denominators up to 3 remain (`floor_tight_claim`, `Suite/Golden.lean:65`). A fraction fits itself without error, so it has no such bound (`fraction_has_no_floor`, `Golden.lean:503`).

## 2. Points on a circle

Take a circle of length 1 and a step `t` between 0 and 1. Point `k` lies at the fractional part of `k t`. The gap at a point is the distance to the next one.

**At most three distances.** Suppose `N` points are all different. Let point `a` be the nearest after point 0, at distance `x`, and let point `b` be the nearest before it, at distance `y`.

Then the gap at point `i` is `x` for `i < N - a`, it is `y` for `i >= b`, and it is `x + y` otherwise (`three_distances`, `Rotation.lean:197`). If `N = a + b`, the third case is empty (`two_distances`, `Rotation.lean:207`). Such `a` and `b` always exist (`nearest_exists`, `Rotation.lean:216`). This holds for every step in an ordered ring, fraction or not.

**The golden step** is `phi - 1`. Its mirror image `2 - phi` gives the same distances (`Nearest.mirror`, `Rotation.lean:256`). At a Fibonacci count both distances are powers of `phi - 1` (`fibonacci_two_gaps`, `GoldenGaps.lean:291`). Steps that are quotients of Fibonacci numbers also give at most two distances at Fibonacci counts (`fibonacci_fraction_two_gaps`, `GoldenGaps.lean:464`).

**What the golden step does well.** For every count `N >= 2` at once, `N` times any gap is at least `2 - phi` (`golden_gap_floor`, `GoldenGaps.lean:316`). A fraction `p/q` loses this at once: with more than `q` points, two of them coincide (`fraction_returns`, `GoldenGaps.lean:375`).

**What it does not do.** The ratio of largest to smallest gap is `phi` if `N` is a Fibonacci number and `phi + 1` otherwise (`golden_spread`, `GoldenGaps.lean:283`). It jumps between 8 and 9 points (`ratio_jumps_after_eight`, `Examples.lean:18`).

For a single known count `N` the step `1/N` gives ratio 1, so the golden step is never the best one (`golden_never_best_for_known_count`, `GoldenGaps.lean:407`). The step `sqrt(2) - 1` is worse than golden at 6 points, with ratio `2 + sqrt(2)` (`root_two_spread`, `GoldenGaps.lean:426`).

## 3. Lattices and touching balls

A lattice is given by its Gram matrix, the table of products of basis vectors. All entries are whole numbers. Balls around the lattice points with squared radius `r` do not overlap iff `4 r` is at most the smallest squared length `m` (`balls_disjoint_iff`, `Lattice.lean:116`). The squared density, without the factor for the volume of a unit ball, is `(m/4)^n / det`.

**All shortest vectors.** A search in a finite box settles the question for the whole lattice, because a sum of squares bounds every coordinate (`shortest_of_box`, `Lattice.lean:275`).

| Lattice | Contacts per ball | Squared density | Theorem |
|---|---|---|---|
| square | 4 | `1/16` | `z2_shortest` (`Lattice.lean:377`) |
| hexagonal | 6 | `1/12` | `a2_shortest` (`Lattice.lean:386`) |
| cubic | 6 | `1/64` | `z3_shortest` (`Lattice.lean:395`) |
| body-centred cubic (BCC) | 8 | `27/1024` | `bcc_shortest` (`Lattice.lean:416`) |
| face-centred cubic (FCC) | 12 | `1/32` | `fcc_shortest` (`Lattice.lean:406`) |
| cubic, four dimensions | 8 | `1/256` | `z4_shortest` (`Lattice.lean:446`) |
| `D4`, four dimensions | 24 | `1/64` | `d4_shortest` (`Lattice.lean:460`) |

The ratios are `4/3` (`hexagonal_over_square`, `Lattice.lean:472`), 2 (`fcc_over_cubic`, `Lattice.lean:473`), `27/16` (`bcc_over_cubic`, `Lattice.lean:474`), `32/27` (`fcc_over_bcc`, `Lattice.lean:475`) and 4 (`d4_over_cubic`, `Lattice.lean:476`).

**Upper bounds.** Two different shortest vectors of any lattice are at least 60 degrees apart (`sixty_degrees`, `Lattice.lean:152`). In the plane at most six equal discs touch one of the same size, in a lattice or not (`planar_kissing`, `Kissing.lean:180`).

The regular hexagon attains this (`regular_hexagon_attains`, `Kissing.lean:225`). No plane lattice with a whole-number Gram matrix is denser than the hexagonal one (`hexagonal_densest`, `Lattice.lean:536`). Lattices with fractions as entries are covered by scaling.

**Contacts do not order density.** One lattice has 6 contacts and squared density `125/4598`, more than BCC with 8 contacts. Another has 8 contacts and is less dense than BCC (`contacts_do_not_order_density`, `Lattice.lean:485`).

## 4. Bearings and polygons

Balls roll between an inner ring of radius `ri` and an outer ring of radius `ro`, which turn at `wi` and `wo`. Without slip, cage and balls turn at `wc = (wi ri + wo ro)/(ri + ro)` and `ws = (wo ro - wi ri)/(ro - ri)`, and no other speeds avoid slip (`no_slip_iff`, `Bearing.lean:32`).

With the outer ring fixed, the cage turns slower than half the inner speed (`cage_below_half`, `Bearing.lean:47`). With radii 3 and 5 and speeds 5 and -3 it stands still, although the mean speed is 1 (`cage_is_not_the_mean`, `Examples.lean:43`).

**How many balls fit.** Balls of radius `r` have their centres on a circle of radius `R`. They are clear of each other if all centres are at least `2r` apart. Let `t` be a fraction with `t^2 (R^2 - r^2) <= r^2`.

The addition rule of the tangent, applied to `t` step by step, then yields a whole number that no clear arrangement exceeds (`ball_bound`, `Bearing.lean:168`).

For `R = 5` four balls of radius `7/2` fit and no more (`ring_four_claim`, `Suite/Packing.lean:108`), but only three of radius `18/5` (`ring_three_claim`, `Suite/Packing.lean:103`), although four diameters are shorter than the circle (`diameters_overcount`, `Examples.lean:36`).

**Polygon and circle.** Let the corners of a polygon lie on a circle. A point that divides an edge of length `s` in the ratio `x` to `1 - x` lies inside, and `R^2` minus its squared distance from the centre is `x (1 - x) s^2` (`chord_point`, `Bearing.lean:280`; `edge_inside`, `Bearing.lean:286`).

Three points on the circle determine its radius (`circle_curvature`, `Bearing.lean:297`). Three points on one edge span no area at all (`edge_curvature`, `Bearing.lean:343`).

When every arc is halved, the gap at the middle of an edge falls to between a quarter and a half of its size (`sagitta_halving`, `Bearing.lean:350`). It never reaches zero (`never_round`, `Bearing.lean:365`).

## 5. Spinning bodies

A rigid body turns freely about its centre of mass. `L` is the angular momentum in the frame of the body and `I1 < I2 < I3` are its moments of inertia. The motion follows `dL/dt = L x w` with `w = (L1/I1, L2/I2, L3/I3)`. Set `alpha = 1/I1 - 1/I2` and `beta = 1/I2 - 1/I3`; both are positive.

**Sign.** The equations in components are `euler_components` (`Rigid.lean:46`). The version with the opposite order in each difference, `dL1/dt = (1/I2 - 1/I3) L2 L3` and so on, describes the same motion backwards in time (`euler_reversed`, `Rigid.lean:51`). Conservation and stability hold for both.

**Two conserved quantities.** `L^2` and `2T = L1^2/I1 + L2^2/I2 + L3^2/I3` have rate zero as polynomials (`conserved`, `Rigid.lean:62`). They satisfy `L^2/I3 <= 2T <= L^2/I1`, with equality on the left only on the third axis and on the right only on the first (`energy_bounds`, `Rigid.lean:169`).

**First and third axis.** `2T - L^2/I3 = (alpha + beta) L1^2 + beta L2^2` (`major_eq`, `Rigid.lean:73`) and `L^2/I1 - 2T = alpha L2^2 + (alpha + beta) L3^2` (`minor_eq`, `Rigid.lean:75`). Both are conserved and vanish only on their axis. A state that starts near the axis stays near it, with an explicit factor (`major_axis_stable`, `Rigid.lean:199`; `minor_axis_stable`, `Rigid.lean:209`).

**Middle axis.** Here `2T - L^2/I2 = alpha L1^2 - beta L3^2` (`middle_eq`, `Rigid.lean:78`) has no fixed sign. Small errors grow with a rate whose square is `alpha beta L^2 > 0`; at the other two axes the square is negative (`linear_rates`, `Rigid.lean:273`; `linearization`, `Rigid.lean:286`).

**The flip.** Suppose `a r = beta l c`, `c r = alpha a l` and `l r = (alpha + beta) a c`. Then `L(u) = (2 a u, l (u^2 - 1), 2 c u)/(1 + u^2)` solves the equations exactly, where `u` grows at rate `r u` (`flip_is_motion`, `Flip.lean:141`).

The motion starts as near as wanted to one end of the middle axis and comes as near as wanted to the other (`middle_axis_flips`, `Flip.lean:187`).

Halfway, at `u = 1`, the component along the middle axis is zero (`flip_halfway`, `Flip.lean:238`). During the whole flip `L^2` and `2T` are fixed (`flip_level`, `Flip.lean:175`). For moments 3, 5, 8 the values are `a = 3`, `c = 4`, `l = 5` and `r = 1/2` (`plate_flip`, `Flip.lean:377`).

**Friction.** Internal friction of strength `k` is modelled by `dL/dt = L x (w + k L x w)`. It keeps `L^2` and lowers `2T` at the rate `2 k (L x w)^2` (`friction_rates`, `Rigid.lean:96`). This rate is zero only on the axes (`slip_zero_iff`, `Rigid.lean:321`).

The quantity that keeps the first axis stable now grows, and the one for the third axis falls (`friction_on_axes`, `Rigid.lean:346`). The same holds for any loss of energy at fixed `L^2`, whatever its cause (`any_loss`, `Examples.lean:50`).

So a body that spins about its first axis and loses energy inside turns towards its third axis. The satellite Explorer 1 showed this in 1958. Three exact steps for moments 3, 5, 8 lead from `(6, 3, 2)` to `(2, 3, -6)` and lose `20/3` of `2T` (`friction_leaves_first_axis`, `Examples.lean:56`).

**What loss does not guarantee.** If every step removes at least a fixed share `q` of `2T - L^2/I3`, the distance to the third axis falls below any bound (`settles_on_major`, `Rigid.lean:386`). Without such a share it need not: in one sequence the energy falls at every step and the state stays away from the axis (`loss_is_not_enough`, `Flip.lean:423`).

**Steps in time.** The midpoint step, in which the rate is taken halfway between old and new state, keeps `L^2` exactly and loses exactly the friction term of `2T` (`step_exact`, `Rigid.lean:104`). The plain step, which uses the old state only, adds `h^2` times a positive amount to both, except on the axes (`explicit_step_drifts`, `Rigid.lean:129`).

**Symmetric tops.** If `I1 = I2`, the component `L3` is fixed and the other two turn at the constant rate `(I3 - I1)/I1 * w3` (`top_equations`, `Flip.lean:256`; `turn_rate_spin`, `Flip.lean:262`). Tilt and spin are both kept, so the axis of symmetry is neutral (`top_neutral`, `Flip.lean:267`).

A spin about an axis across it is not stable: the slightest tilt lets it drift all the way round, at a steady rate (`equator_not_stable`, `Flip.lean:287`).

**Which moments occur.** Moments of real masses satisfy `I3 <= I1 + I2`, with equality only for flat bodies (`moments_triangle`, `Flip.lean:321`). No body has moments 1, 2, 4 (`no_body_one_two_four`, `Flip.lean:381`). The plate with 3, 5, 8 is made of four masses (`plate_realized`, `Flip.lean:373`).

## 6. Building up and cutting away

A solid is a set of unit cubes of the grid, called cells.

**Building.** Choose one of the six grid directions as up. Cells in the lowest layer rest on the plate. Every other cell must rest on a cell in the layer below that is at most `m` cells away sideways; `m` is the reach.

The strict rule counts steps along the grid (`diamond`), the generous rule allows `m` cells in both sideways directions (`square`), and the round rule lies between them (`rules_nested`, `Solid.lean:112`). Below, positive results use the strict rule and negative results the generous one, so each holds for the round rule as well.

**Cones.** Every cell of a built solid lies in the upward cone of some cell on the plate (`Built.in_cones`, `Solid.lean:172`), and each such cone can be built (`cone_built`, `Solid.lean:179`). Solids built on the same plate can be built together (`Built.union`, `Solid.lean:146`).

**Direction matters.** For every reach there is a bracket that cannot be built upright and can be built lying on its side, even with reach 0 (`turning_helps`, `Solid.lean:211`).

**Sometimes no direction works.** The jack is six arms of length `m + 1` around one cell. With reach `m` it needs support in all six directions (`jack_needs_support`, `Solid.lean:230`). So does a ball, a convex solid, if its radius `r` satisfies `(m+1)^2 + 1 <= 2r` (`ball_needs_support`, `Solid.lean:282`). For every reach there is a convex solid of this kind (`convex_may_need_support`, `Solid.lean:301`).

**Cutting.** A tool comes straight from one of the six directions. It clears a disc of radius `r` and the whole column behind it. A cell can be cleared if some position of the tool covers it and touches no cell of the solid. For `r = 0` this means that the ray from the cell towards the tool misses the solid (`ray_clears_iff`, `Tool.lean:102`).

A solid can be cut with radius `r` if every cell outside it can be cleared. For one tool shape this says that the outside is a union of shifted copies of the tool (`machinable_iff_union`, `Tool.lean:37`). A second pass with the same tool clears nothing new (`second_pass`, `Tool.lean:30`).

**Closed voids.** If a void is walled in on all faces, a straight line that starts inside stays inside or meets the solid (`enclosed_line`, `Sight.lean:191`). This holds for all directions with fractions as components, not only for the grid.

So no cell of the void is visible from outside (`enclosed_unseen`, `Sight.lean:276`), and no chain of straight pieces leads out (`enclosed_route`, `Sight.lean:218`).

**Open but hidden.** A channel one cell wide runs `l` cells along one direction and then `h` cells along another. If `l >= 3` and `h >= 2`, its end is joined to the outside by a walk through faces, but no straight line in any direction reaches it (`connected_but_unreachable`, `Channel.lean:202`; `elbow_unseen`, `Channel.lean:40`). A broken line with two pieces does reach it (`elbow_two_segments`, `Channel.lean:166`).

The lengths matter: in the channel with 2 and 1 cells the end is visible (`short_elbow_seen`, `Channel.lean:209`).

**Inner corners.** A round tool with `r >= 1` never clears the innermost cell of a square corner (`corner_remains`, `Fabrication.lean:63`). The cells that stay are known exactly (`corner_clears_iff`, `Fabrication.lean:24`): 1, 3, 5, 8, 10, 14, 19 and 23 per layer for radius 1 to 8 (`corner_counts`, `Fabrication.lean:97`).

In the plane without a grid, a square of side `2r/7` at the corner always stays, for every radius (`smooth_corner_rest`, `Fabrication.lean:126`). A pocket with square corners is built without any reach, but every tool with `r >= 1` leaves material in it (`pocket_needs_building`, `Fabrication.lean:149`).

**Neither process covers the other.** Let `k >= 1`, and let `m` and `r` be any whole numbers (`processes_differ`, `Fabrication.lean:385`).

| Solid | Building | Cutting | Building, then cutting |
|---|---|---|---|
| `vaulted k`: a block with a closed void under a pointed roof | upwards with reach 1 | impossible for every tool | possible |
| `jack (m+1)`: six arms | needs support in every direction at reach `m` | possible with radius `r` | possible |
| `armed k m`: the block with the void and six arms | needs support in every direction at reach `m` | impossible for every tool | possible with reach 1 and radius `r` |

"Building, then cutting" means that a larger solid is built and the rest is cut away. It covers each process alone (`hybrid_of_buildable`, `Fabrication.lean:313`; `hybrid_of_machinable`, `Fabrication.lean:317`), and by the third row it does strictly more.

**Joining parts.** Two solids that can each be cut may form one that cannot: a pot and its lid (`joined_parts`, `Examples.lean:83`).

## 7. Certificates

| Kind | What an accepted certificate proves | Tests | Genuine | Altered | `sound` |
|---|---|---|---|---|---|
| `unit` | an element of `Z[phi]` is invertible, with its inverse | 3 | 3 | 3 | `Checker.lean:64` |
| `miss` | how well one fraction hits a number `a + b sqrt(d)` | 3 | 6 | 3 | `Checker.lean:95` |
| `floor` | no fraction beyond a given denominator hits `phi` this well | 4 | 4 | 4 | `Checker.lean:122` |
| `gaps` | all distances between points on a circle and how often each occurs | 7 | 7 | 7 | `Checker.lean:188` |
| `lattice` | all shortest vectors of a lattice, contacts per ball, density | 11 | 9 | 11 | `Checker.lean:244` |
| `contacts` | equal discs around one disc, at most six | 7 | 3 | 7 | `Checker.lean:280` |
| `bearing` | speeds of cage and balls without slip | 3 | 3 | 4 | `Checker.lean:313` |
| `ring` | how many balls fit on a pitch circle | 9 | 4 | 9 | `Checker.lean:351` |
| `polygon` | the gap between a polygon and its circle at every edge | 3 | 3 | 3 | `Checker.lean:389` |
| `body` | point masses with given moments | 5 | 3 | 5 | `Checker.lean:440` |
| `energy` | energy of a state and its place between the two bounds | 4 | 4 | 4 | `Checker.lean:478` |
| `flip` | an exact turnover about the middle axis | 5 | 2 | 6 | `Checker.lean:527` |
| `spin` | exact steps with friction and the energy lost | 5 | 3 | 5 | `Checker.lean:591` |
| `build` | a solid is built upwards along one direction without support | 2 | 4 | 3 | `Checker.lean:649` |
| `overhang` | a solid needs support in all six directions | 3 | 3 | 4 | `Checker.lean:685` |
| `cut` | a list of cuts leaves exactly the solid | 3 | 4 | 4 | `Checker.lean:740` |
| `cavity` | an enclosed void that no tool and no line of sight reaches | 3 | 2 | 4 | `Checker.lean:823` |
| `hybrid` | a solid that neither process makes, made by building and then cutting | 11 | 2 | 11 | `Checker.lean:859` |
| `corner` | the cells that a round tool leaves in a corner | 2 | 3 | 2 | `Checker.lean:888` |
| `hidden` | an open channel whose end no axis direction reaches | 5 | 2 | 5 | `Checker.lean:939` |

"Tests" is the number of conditions the checker evaluates. Every test is always evaluated, so one certificate can show several faults. All 98 pairs of kind and fault occur, 86 of them as the only fault.

## 8. How it was checked

| Check | Result |
|---|---|
| Build | 22 modules, no warning, no import from outside the core library |
| Kernel replay from an empty environment | passes |
| Axiom report for each of the 706 theorems | only `propext`, `Classical.choice`, `Quot.sound`; 107 without `Classical.choice`, 58 without any |
| Constants of the project, theorems included | 4,794 audited, none depends on another axiom |
| Certificates in Lean | 74 verdicts and 74 claims for genuine ones, 104 exact fault lists for altered ones |
| Random alterations | 2,000: 150 accepted by both checkers, 1,850 rejected by both with the same tags in the same order |
| Malformed inputs | 53 refused, 17 different reasons |
| Interpreter modes | `-I -B`, `-I -O -B` and `-I -B -W error` print identical bytes and nothing on the error stream |

The scans in `python/test_packing_gyro_fab.py` recompute the theorems on small cases without the checker:

| Scan | Cases | Comparisons |
|---|---|---|
| Spacing | all steps `p/q` with `q <= 21`; the golden step for 2 to 150 points; the best fraction for each denominator up to 400 | 8,996 |
| Packings | all plane lattices with entries up to 12; five lattices from coordinates; 27 ball sizes on a ring; 36 points of a circle | 12,566 |
| Bodies | all moments up to 6 with small states; all pairs of whole-number states with `L^2 = 49` for two bodies | 21,232 |
| Solids | the families of section 6 for small sizes; 1,500 random solids in a cube of side 3 | 16,286 |
| Lines | exact rays from the ends of six channels and from a closed void | 17,908 |

Of the 1,500 random solids, 72 can be built at reach 1 with the generous rule but not cut with a one-cell tool, and 4 can be cut but not built. The scans sample directions of lines; the theorems cover all of them.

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

**Software.** The Python checker is tested against Lean on 2,178 certificates, but no proof covers it. Nothing was fitted to data.
