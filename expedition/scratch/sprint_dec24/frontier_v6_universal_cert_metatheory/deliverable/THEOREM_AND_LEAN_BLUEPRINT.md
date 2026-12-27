# How the certificates imply the claims

A certificate gives a pair of curves around every state, a record of possible switch positions and a separate upper bound on reward. This guide connects the finite tests to the real analysis in [UniversalCert.lean](lean/UniversalCert.lean). The Lean file contains the exact theorem statements and proofs.

## Model and quantifiers

Fix a constant parameter vector in a closed box. A trajectory is absolutely continuous and solves the equations almost everywhere. The controller for a tube is the specified state feedback. For a ceiling it can be any measurable input taking values in the allowed box, provided the trajectory exists and respects safety throughout the horizon.

The initial conditions depend only on parameters. Guards, safety tests, feedback and terminal rewards read states and parameters. The field and running reward may also read controls and switches. Each guard is continuous. A switch trips permanently once a nonnegative guard value has been observed at least its delay ago.

All divisions must be defined on the regions used. For the existence argument, assume local Lipschitz continuity in state, uniform on the compact sets of inputs and modes, on a neighbourhood of those regions. The formulas here are smooth wherever their denominators stay away from zero.

A bounded solution can be continued through a certified step in that neighbourhood. Each latch can change at most once. For a fixed law, successive integrations up to the next event, with simultaneous events handled together, give the usual interpretation of the model. The Lean theorems take a motion and its integral identity as hypotheses.

## Enclosing every motion

On each step write local time as z in [0,1], physical duration as h and the ordered lower and upper polynomials as L and H. Include one more coordinate for accumulated running reward. It starts at zero and never appears as a field input. The next step starts at the exact endpoint of its predecessor.

### Reducing a face to one corner

For a row F, fix the state on its own face. Use the remaining inputs, including every parameter and switch, as coordinates of a box [a,b]. For each j let D_j enclose its partial derivative. Choose an endpoint c_j. Write w_j = b_j - a_j.

| Corner | Allowance for a lower bound | Allowance for an upper bound |
|---|---|---|
| a_j | max(0, -inf D_j) | max(0, sup D_j) |
| b_j | max(0, sup D_j) | max(0, -inf D_j) |

The segment mean value theorem gives F(x) - F(c) as the derivative at an intermediate point applied to x - c. Expand that vector in coordinate directions. Multiplying the appropriate one-sided bound by the signed displacement gives a loss of at most d_j w_j, for any allowance d_j at least as large as the entry above.

Thus F(c) - sum(d_j w_j) bounds F(x) from below. Applying the same result to -F gives the upper bound F(c) + sum(d_j w_j). The fixed coordinate can be removed or given zero width. The reward row has no fixed coordinate. Lean proves both inequalities in `corner_lower_bound` and `corner_upper_bound`.

The lower margin is h times the lower field bound minus L'(z). The upper margin is H'(z) minus h times the upper bound. Both must be strictly positive throughout the step. A positive minimum exists because there are finitely many faces and continuous bounds on compact intervals.

### Switch timing

A trigger at s is active at t when s + d <= t. If the first trigger is at s, this gives the exact first switching time. A step [a,b) can claim off if every guard value with s + d < b is negative. It can claim on if a whole slice at some s with s + d <= a proves a hit. Unknown permits either value.

One endpoint matters. An off step may end exactly at the switching time. This has no effect on the integral. The following step must allow the new mode. State safety is checked on closed intervals. The verifier rounds neither the delay nor the witness time.

At time t only the prefix through t is available. Any hit affecting t has already occurred, since d is nonnegative. An active switch remains active. For an inactive switch, either t < d or the guard is strictly negative at t - d. Right continuity there leaves a short interval before any new hit can affect the switch. Finitely many switches share a right interval of constant mode.

The Lean results are `latch_timing`, `latch_sound`, `latch_right` and `latch_applicable`. The theorem `hybrid_encloses` uses physical time a + t for the guards and local time t for the step, so earlier hits are retained.

### No exit

Assume the state starts inside. The set of enclosed times is closed by continuity. At any enclosed prefix ending before the horizon, coordinates strictly inside remain inside for a short right interval. At a lower contact, the strict margin and continuity give velocity at least the lower slope on that interval. Integrating the difference keeps the trajectory above the face. The upper argument reverses the inequality.

Intersect the finitely many right intervals. Continuous induction now covers the entire step. For a compact set of freely varying modes, a neighbourhood working for every mode exists by compactness. For latches the prefix argument supplies a valid mode on a right interval. Finite induction joins steps at their shared nodes, even if their slopes jump.

Lean proves these arguments in `no_exit`, `uniform_face`, `tube_encloses`, `hybrid_encloses` and `tube_steps`. A safe tube must reach the horizon. An unsafe tube can end earlier if one safety function is strictly negative over the whole final slice.

## Threshold and parameter coverage

Write safe and failing for opposite truth values of one predicate on the parameter line. The segment between the two witnesses is connected. Its intersections with the closures of the safe and failing sets cover it and both are nonempty. They must meet. Every neighbourhood of such a point contains both labels. This is `threshold_in_bracket`.

No monotonicity follows. The relative width is the distance between endpoints divided by their larger absolute value. The supplied task limit is 1/256. The labelled sweeps prove only what happens on their explicitly covered intervals.

For a full dimensional box B, take finitely many closed subboxes with positive side lengths, pairwise disjoint interiors and total volume equal to the volume of B. The interiors have the same volumes as their closures. Their union leaves zero volume uncovered. Any interior point outside the closed union would have an open neighbourhood of positive volume outside it.

The union therefore contains the interior of B and hence its closure. Lean proves this in `cells_cover`. The separate audit instead refines all coordinate cuts and checks every elementary closed box. A shared boundary can have several owners.

By `cells_global` the cell guarantees apply everywhere. If baseline reward B is positive, B <= b, candidate reward A >= a and a >= (1 + g)b with g >= 0, then A/B >= 1 + g by `cell_gain`. Positive baseline reward is checked on every cell before describing the gain as a percentage.

## Reward ceiling for every admissible control

Let X be the declared state box. Its safety faces already constrain admissible trajectories. On every remaining face check a weak inward inequality for every input, parameter and switch. Check the initial state in X. The following justification of invariance uses the Lipschitz assumption.

Project x to X by clamping each coordinate. At almost every time, half the derivative of squared distance to X equals the displacement dotted with the field. The field at the projection contributes at most zero by the face tests. Safety coordinates have zero displacement. The field difference contributes at most a Lipschitz constant times squared distance. Gronwall's inequality keeps the distance zero.

Let V be a polynomial in the states with coefficients continuous and affine between time nodes. Let r be the running reward and phi the terminal reward. On each segment, check at both ends, using the same segment slope and prices,

```
r + V_t + V_x F + sum(p_k l_k) <= 0.
```

Each price p_k is nonnegative. Each l_k is nonnegative on admissible paths. For a switch m with zero delay, (m - 1) times the guard works because an inactive switch implies a negative guard. Positive delays do not permit this inference. At fixed state, input, parameter and mode the residual is affine in time. Endpoint interpolation bounds it throughout.

Along a path, assume the chain rule in integral form and integrability of the two rates. Integrating r <= -dV/dt gives accumulated reward at most V(0,x(0)) - V(T,x(T)). Check phi <= V(T,.) and V(0,x(0)) <= J. The total reward is then at most J. The proof uses no derivative of the input.

Lean proves `guard_multiplier`, `price_sum`, `affine_residual` and `dual_ceiling`. The last theorem assumes state membership, input membership, the integrated chain rule and the almost everywhere inequality. Modes can be included in the input vector for the comparison. The projection argument and the construction of these premises from JSON remain outside Lean.

## Where the method stops

For x' = y and y' = -x the derivative of x² + y² vanishes. On the square with initial half-width 1/16 the squared radius stays at most 1/128. But for a single pair of independent coordinate intervals, every inward face test implies

```
H_x' >= H_y     L_x' <= L_y
H_y' >= -L_x    L_y' <= -H_x.
```

Adding the width inequalities gives W' >= W for the width sum. Multiplication by exp(-t) gives a nondecreasing quantity. Over a step of length h, W grows by a factor at least exp(h), hence at least 1 + h. Products of exponentials retain the same bound across every finite time partition.

At time 4, exp(4) > 16 forces W > 4 from W(0) >= 1/4. Safety requires W <= 4. At time 1 a strict tube exists. On each eighth, grow the common half-width linearly from r to 5r/4. Its slope 2r exceeds the maximum outward velocity. The last half-width is 390625/1048576.

The Lean proofs are `rotation_energy`, `rotation_width`, `rotation_step`, `rotation_chain`, `rotation_impossible` and `rotation_no_partition`. The obstruction concerns one tube satisfying simultaneous face inequalities. Other enclosures, including a fixed box around the true reachable set, need not satisfy those tests.

For x' = theta from zero on [0,1] with upper limit 1, theta = 1 is safe but touches the limit. A strict upper certificate cannot reach that endpoint. A proof gap can persist even when the true threshold is known.

For reward u(1 - 2t) with |u| <= 1 on [0,1], the pointwise maximum is |1 - 2t|. Its integral is 1/2, attained by switching from 1 to -1 at 1/2. Every constant control earns zero. This separate example explains why the control class matters.
