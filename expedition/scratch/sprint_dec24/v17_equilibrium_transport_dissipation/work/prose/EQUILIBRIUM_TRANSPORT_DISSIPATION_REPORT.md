# Transport, balance and dissipation in exact fractions

This report states the definitions and theorems behind `FINDINGS.md`. Every statement below names a theorem with its file and line under `lean/EqTransport/`. All quantities are fractions; no decimal number and no real number occurs.

## 1. Cheapest transport

There are finitely many sources with masses `a_i`, targets with masses `b_j`, and costs `C_ij`, which may be negative. A plan is a table of amounts `p_ij >= 0` with row sums `a` and column sums `b`. A plan exists iff the masses are nonnegative and have equal totals ([[plan_exists_iff]]).

**Prices.** Numbers `u_i` and `v_j` are admissible if `u_i + v_j <= C_ij` for all pairs. Then the cost of any plan is at least `sum u_i a_i + sum v_j b_j` ([[weak_duality]]). Cost and value agree iff every pair with `p_ij > 0` satisfies `u_i + v_j = C_ij` ([[slackness]]).

**Both optima exist.** If any plan exists, there is a cheapest one with fractions as entries ([[exists_optimal]]), and there are prices of the same value ([[strong_duality]]). The proof removes one unknown at a time from a system of inequalities, so it needs no limit argument.

**Rotations.** Take used pairs `(i_1, j_1), ..., (i_k, j_k)` and send each source to the target of the next pair. A plan is cheapest iff no such rotation lowers the cost ([[optimal_iff_monotone]]). It follows that optimality depends only on which pairs are used ([[optimal_of_support]]).

With costs `0, 1 / 1, 10` the pair of cost 0 looks best, but it forces the pair of cost 10; one swap saves 8 ([[reroute_greedy_claim]]).

Longer rotations matter. With costs `1, 0, 3 / 3, 1, 0 / 0, 3, 1` every swap in the diagonal plan costs 1 more, and rotating all three saves 3 ([[exchanges_are_not_enough]]).

**Distances.** If the cost is a distance `d` on one set of points, a plan is cheapest iff a single potential `f` with `f_i - f_j <= d_ij` satisfies `cost = sum f_i (a_i - b_i)` ([[kantorovich_rubinstein]]). For the shortest-walk distance of a graph, the condition on `f` needs to be tested on edges only ([[lipschitz_iff_edges]]).

The triangle inequality cannot be dropped. For squared distance on three points of a line, moving one unit from end to end costs 4, while no single potential proves more than 2 ([[one_potential_needs_triangle]]).

**Maps.** A map sends the whole mass of each source to one target. One source and two targets that both need mass have no map ([[split_forced]]).

With three sources of masses 1, 1, 2 and two targets of mass 2, two maps exist and both cost 12, while the plan that splits the last source costs 2 ([[split_dearer_claim]]). For two equal masses on each side, splitting never helps ([[pairing_suffices]]).

## 2. Balance and dissipation

Rates `w_ij >= 0` describe jumps from state `i` to `j`; each possible jump can be undone. A weight `p` is positive. The current on an edge is `J_ij = p_i w_ij - p_j w_ji` and the traffic is `A_ij = p_i w_ij + p_j w_ji`. The weight is steady if the currents out of every state add up to zero, and balanced if every current is zero.

**Cycles decide.** Some positive weight balances the rates iff along every cycle the product of the rates equals the product in the opposite direction ([[kolmogorov]]). The network need not be connected.

Triangles alone do not decide: a square with products 2 and 1 contains no triangle ([[triangles_are_not_enough]]). Rates that differ on every edge can still be balanced ([[unequal_rates_can_balance]]).

**Steady states.** Every connected network has a positive steady weight in fractions ([[exists_stationary]]), unique up to a factor ([[stationary_unique]]).

**Dissipation.** `S` is the sum of `2 J^2 / A` over the edges. It is zero iff the weight is balanced ([[dissipation_zero_iff]]), and one nonzero current makes it positive ([[dissipation_pos]]). Entropy production is the sum of `J ln(p_i w_ij / (p_j w_ji))` over the edges in the direction of the current.

**Logarithms without real numbers.** `q <= ln x` is defined as `(1 + q/n)^n <= x` for all whole `n` with `n + q > 0`. Lower and upper bounds defined this way never cross ([[log_consistent]]) and leave no gap of positive size ([[log_gap]]). The inequality `2 (x-1)/(x+1) <= ln x` for `x >= 1` is [[logGe_two]].

**`S` against entropy production.** `S` is a lower bound ([[entropy_ge_dissipation]]), strict when a current flows ([[entropy_gt_dissipation]]). Entropy production vanishes exactly at balance ([[entropy_zero_iff]]).

The driven ring has three states, rate 2 one way around and 1 the other. It is steady with current `1/3` and not balanced, with `S = 2/3` ([[steady_is_not_balanced]]). The certificate places entropy production, which is `ln 2` in ordinary notation, between `173/250` and `719/1000` ([[entropy_ring_claim]]).

**Cycles carry everything.** A current whose sum at every state is zero is a sum of positive amounts on directed cycles, with at most one cycle per edge that carries current ([[cycle_decomposition]]).

In a steady state `S` is the sum over these cycles of amount times the force `2J/A` collected around the cycle ([[dissipation_by_cycles]]).

A graph without cycles therefore carries no steady current ([[forest_steady_balanced]]). Conversely, if every choice of positive rates on a graph can be balanced, the graph has no cycle ([[always_balanced_iff_acyclic]]).

## 3. Descent and circulation

`F` is an energy with slope `g`. It is convex with constant `lam` if it lies above each tangent by at least `lam/2` times the squared distance. The implicit step of size `t` from `x` goes to the point `y` that minimizes `F(y) + |y - x|^2 / (2t)`.

**The step.** For a smooth convex energy, `y` is the minimizer iff `g(y) + (y - x)/t = 0` ([[prox_iff]]).

For a convex quadratic energy with matrix `Q`, a solution in fractions exists for every step size and start ([[prox_exists]]). The energy lost equals `|d|^2/t + d Q d / 2`, where `d = y - x` ([[prox_identity]]).

**Descent and speed.** The step loses at least `|y-x|^2/(2t)`, plus an explicit margin ([[prox_descent]]). The step stands still iff the slope at `x` is zero ([[prox_halts_iff]]).

Two orbits approach each other by the factor `1/(1 + lam t)` in distance per step ([[prox_contraction]]), so the squared distance to the resting point falls by `(1 + lam t)^(-2k)` after `k` steps ([[prox_rate]]).

**No return.** If minimizing steps lead back to the start, no step moved. This needs no convexity and allows a different size for each step ([[no_periodic_orbit]]).

Around a closed polygon the slope of a convex energy does no positive work ([[slope_loop]]). The quarter turn of the plane does work 4 around a square, so it is not a slope ([[monotone_is_not_gradient]]) and no minimizing steps follow it ([[turn_is_not_a_flow]]).

**Two limits of the implicit step.** It needs a minimum in order to settle: for the energy `-x` it moves on forever ([[descent_without_rest]]).

The step equation needs convexity in order to lower the energy: for `-x^2/2` with step 3 it leads from 2 to -1, and the energy rises from -2 to `-1/2` ([[implicit_needs_convexity]]).

**The explicit step** `x - t g(x)` lowers the energy if `0 < t < 2/L` and the slope at `x` is not zero, where `L` bounds the curvature ([[euler_strict]]).

For a quadratic energy started along a direction of curvature `L`, it settles iff `0 < t < 2/L` ([[euler_threshold]]). At `t = 2/L` it alternates between two points ([[euler_oscillates]]); beyond, it leaves every bound ([[euler_diverges]]).

If `L` is only an upper bound for the curvature, the step `2/L` may reach the minimum at once ([[wall_needs_its_direction]]).

**Flows on graphs.** A flow `J_uv = -J_vu` on the edges is a difference of a potential iff its sum around every cycle is zero ([[gradient_iff_cycles]]). For a spanning tree it is enough to test the cycles closed by the other edges ([[gradient_iff_fundamental]]).

A flow is a circulation iff it is orthogonal to every gradient ([[kirchhoff_iff_orthogonal]]).

On a connected graph every flow is a gradient plus a circulation, and the squares add ([[hodge]]). The circulation part is unique ([[hodge_unique]]). In the stored example the squares are `24 = 6 + 18`, with both directions of each edge counted ([[hodge_ring_claim]]).

## 4. Precision and response

A counter adds `c_ij` for a jump from `i` to `j` and subtracts it for a jump back. Its mean per unit of time is `m`, the sum of `c J` over the edges. Its variance per unit of time over short times is `V`, the sum of `c^2 A`, because jumps are then independent.

**The bound.** `m^2 <= V S / 2` ([[precision_bound]]), or `V/m^2 * S >= 2` when `m` is not zero ([[uncertainty_bound]]). It is an equality iff the weights `c` are proportional to `J/A` ([[precision_tight_iff]]).

A clock with `m^2 >= d V` dissipates at least `2d` ([[precision_price]]), and at balance every count has mean zero ([[no_clock_at_balance]]).

**What the bound does not say.** Dissipation does not guarantee precision: in the driven ring with `S = 2/3` a count with variance 2 has mean 0 ([[dissipation_does_not_buy_precision]]).

The bound also fails when time runs in steps. A walk with chances `9/10` and `1/10` has mean `4/5` and variance `9/25` per step, and the product with its entropy production is at most `9/5` ([[steps_beat_the_bound]]).

**Response.** Raise the population of state `j` by the factor `1 + x_j`. The change of the net currents is linear in `x` without any approximation ([[respond_current]]).

Hold `x` at some terminal states and let all other states adjust until no net current leaves them. In a connected network a solution exists, driven or not ([[dirichlet_exists]]). The transport matrix gives the current out of terminal `a` per unit at terminal `b`.

**Symmetry.** At balance the matrix is symmetric for any choice of terminals ([[reciprocity]]). Its quadratic form equals the power, which is never negative, balanced or not ([[transport_power]]).

With every state a terminal, symmetry holds iff the network is balanced ([[reciprocity_iff_balanced]]). In the driven ring the two entries are `-1/3` and `-2/3` ([[driven_not_reciprocal]]).

**Hidden drive.** With two terminals in a connected network the matrix is always symmetric ([[two_terminals]]). The driven ring seen from two of its states gives `-7/9` both ways ([[driven_but_reciprocal]]).

Let `f_ij = p_i w_ij`. If one state `k` is hidden and all others are terminals, the entry for `a` and `b` is `-(f_ba + f_bk f_ka / sum_j f_kj)`: the direct flux and the flux through `k` ([[hide_one]]).

## 5. Certificates

{certtable}

"Tests" is the number of conditions the checker evaluates. Every test is always evaluated, so one certificate can show several faults. The {pairs} pairs of kind and fault all occur, {alone} of them as the only fault. The other {rest} cannot occur alone, because the fault forces a second one. For example, a jump that cannot be undone also breaks balance.

## 6. How it was checked

| Check | Result |
|---|---|
| Build | {modules} modules, no warning, no import from outside the core library |
| Kernel replay from an empty environment | passes |
| Axiom report for each of the {theorems} theorems | only `propext`, `Classical.choice`, `Quot.sound`; {nochoice} without `Classical.choice`, {free} without any |
| Constants of the project, theorems included | {constants} audited, none depends on another axiom |
| Certificates in Lean | {genuine} verdicts and {genuine} claims for genuine ones, {tampered} exact fault lists for altered ones |
| Random alterations | {mutants}: {macc} accepted by both checkers, {mrej} rejected by both with the same tags in the same order |
| Malformed inputs | {malformed} refused, {reasons} different reasons |
| Interpreter modes | `-I -B`, `-I -O -B` and `-I -B -W error` print identical bytes and nothing on the error stream |

The scans in `python/test_eq_transport.py` recompute the theorems on small cases without the checker:

| Scan | Cases | Comparisons |
|---|---|---|
| Transport | 400 cost tables against all six assignments; 300 problems with masses 1 to 3 against all plans in whole units | {s_transport} |
| Distances | 120 random graphs against all whole-number potentials | {s_metric} |
| Balance | {networks} networks, of which {balanced} are balanced and {trees} are trees | {s_balance} |
| Flows | all flows with entries -1, 0, 1 on two graphs with four states | {s_flows} |
| Steps | implicit and explicit steps on both sides of the threshold | {s_steps} |
| Precision and response | all 729 rings with rates 1, 2, 3 and 64 counts each | {s_precision} |

In these scans {swaps} of 2,400 assignments pass every swap test and are still not cheapest. The rule "cheapest pair first" misses the best assignment for {greedy} of 400 cost tables. Of the 729 rings, {hidden} are driven, and all of them look symmetric from two terminals.

## 7. Known results and what is added

N0, known: duality of prices and plans, cyclical monotonicity, the theorem of Kantorovich and Rubinstein, the cycle criterion of Kolmogorov and the cycle analysis of Schnakenberg.

Also known: the implicit step that Jordan, Kinderlehrer and Otto used for flows of distributions, the decomposition of Helmholtz and Hodge, the reciprocity of Onsager, and the thermodynamic uncertainty relation of Barato and Seifert. That the relation can fail in discrete time is also known.

N1, known parts newly combined: one development in the core library of Lean, in fractions throughout, with certificates that two independent programs check.

The attributions are the usual ones. No literature search was made, and no new principle is claimed.

## 8. Limits

State spaces are finite. The implicit step uses the ordinary squared distance on lists of numbers; steps measured by transport cost between distributions are not formalized.

`V` is the variance over short times. The bound for the variance over long times, which the literature also proves, is not formalized.

The exact threshold `2/L` is proved for quadratic energies along a direction of curvature `L`. For other smooth energies the package proves descent below `2/L`, not failure above it.

The response theory describes population changes around a steady state. It does not treat magnetic fields or other quantities that change sign when time is reversed.

The Python checker is tested against Lean on {compared} certificates, but no proof covers it. Nothing was fitted to data.
