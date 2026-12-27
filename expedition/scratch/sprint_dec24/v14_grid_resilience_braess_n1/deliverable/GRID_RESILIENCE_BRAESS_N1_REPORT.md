# Exact conditions for four kinds of grid failure

Power grids fail in ways that surprise. A new line can overload an old one. One outage can black out a grid that was well inside its limits. Synchronous operation can become impossible, and too little inertia lets the frequency fall too fast. This report gives exact conditions for each case, with rational examples.

Proofs are in Lean 4 and use only its core library. They hold over any linearly ordered field, so they cover the rational and the real numbers. Locations are given as file and line under `lean/GridResilience/`.

Theorems about continuous time also assume that every nonempty set with an upper bound has a least one, as the real numbers do. One theorem about endless midpoint steps assumes instead that every number lies below some natural number.

All parts use one description of a network: numbered nodes, and lines that each have a start and an end. A flow gives one number per line. It meets the injections if the net outflow of every node equals the power fed in there.

## 1. Dissipation, and why better lines cannot raise it

A flow obeys Ohm's law if `r_e f_e` equals the potential difference along each line. For such a flow and any circulation `d`, meaning a flow with no net outflow anywhere, the cross terms cancel (`thomson_slack` (`Network.lean:84`)):

```text
sum r_e (f_e + d_e)^2 = sum r_e f_e^2 + sum r_e d_e^2
```

So the Ohm flow is the only one with least dissipation when resistances are positive (`thomson` (`Network.lean:106`)). Lowering a resistance cannot raise that least value (`rayleigh` (`Network.lean:135`)). It drops strictly if an improved line carried current (`rayleigh_strict` (`Network.lean:144`)). A new line cannot raise it either (`new_line_never_raises_dissipation` (`Network.lean:157`)).

## 2. Two paradoxes of adding capacity

### Roads

Travellers choose the fastest route, and the delay of a road grows with its load as `a f + c`. In an equilibrium every used route is a fastest one. Four nodes carry one unit of traffic over two routes, each with one road of delay `f` and one of delay `1`. Then a free shortcut opens.

| State | Time for everyone |
|---|---|
| Without the shortcut | `3/2` |
| With the shortcut | `2` |

The result holds for every equilibrium, and no route is faster than 2 after the change (`braess_example` (`Routing.lean:280`)). A second proof uses route flows alone (`braess_textbook` (`Examples.lean:13`)).

The size of the effect is known exactly. With slopes `al`, fixed delays `be`, shortcut delay `ga` and demand `d`, the shortcut hurts iff `(2/3)(be-ga) < al d < 2(be-ga)` (`braess_window` (`Routing.lean:253`)).

One new road on any network with affine delays raises the time by at most `4/3`, which the example attains (`braess_ceiling` (`Routing.lean:141`)). Without fixed delays the paradox cannot occur (`no_paradox_without_fixed_delay` (`Routing.lean:157`)).

### Power lines

Four buses form a square with susceptances `2, 1, 1, 2`. Two units enter at one corner and leave at the opposite one. Every line has the thermal limit `11/10`. A fifth line of susceptance `2` is added between the other two corners.

| Quantity | Before | After | Theorem |
|---|---|---|---|
| Flow on the first line | `1` | `6/5`, over the limit | `thermal_braess` (`Examples.lean:103`) |
| Total losses | `3` | `14/5` | same |
| Largest safe transfer | `11/5` | `11/6` | `capacity_falls` (`Examples.lean:73`) |

Losses fall and a limit breaks at the same time. For a new line of susceptance `b`, let `D` be the angle difference between its ends before it is built, and `R` the effective resistance between them. Losses fall by `b D^2 / (1 + bR)`, which is never negative (`new_line_saves` (`Grid.lean:279`)).

The flow on an old line rises iff `D` and the response of that line to a unit transfer have opposite signs (`new_line_raises_iff` (`Grid.lean:310`)). The first law concerns a sum of squares. It says nothing about the sign of one term, so a limit on one line is not protected.

## 3. Outages

### Exact redistribution

Let `h` be the angles for one unit sent between the ends of line `l`, and let `s_e` be the flow this creates on line `e`. If `s_l` is not 1, the flows after the loss of `l` are

```text
f'_e = f_e + LODF_e f_l,   LODF_e = s_e / (1 - s_l)
```

They come from an explicit set of angles, so both Kirchhoff laws hold on the remaining network (`lodf_solves` (`Grid.lean:67`)). No other flows do (`lodf_unique` (`Grid.lean:88`)).

### Bridges

A bridge is a line whose loss splits the network. The share `s_l` lies between 0 and 1 (`share_range` (`Grid.lean:107`)) and equals 1 iff the line is a bridge (`bridge_iff_share_one` (`Grid.lean:128`)).

If the part cut off has a net injection, no angles balance the network (`bridge_outage_infeasible` (`Grid.lean:175`)). If its net injection is zero, the rest can still be balanced (`bridge_outage_iff` (`Grid.lean:187`)).

### Security and cascades

A security certificate gives the intact angles, one response `h` for each ordinary line, and one side for each bridge. Acceptance proves that the intact network is safe and that it stays safe after the loss of any single line that is not a bridge (`secure_after` (`Grid.lean:224`), `sound` (`Soundness.lean:128`)). Bridges are reported as such and carry no safety claim.

A cascade is computed in rounds: solve, trip every line above its limit, repeat. Each round has only one outcome, so the whole cascade is determined (`cascade_deterministic` (`Grid.lean:378`)). The five-bus example has eight lines of susceptance 1 and injections `4, 1, -1, -1, -3`. No line is loaded above two thirds of its limit.

| Step | Lost line | Flow on the next line | Its limit |
|---|---|---|---|
| Start | 1 to 3 | `26/21` on 1 to 2 | `1` |
| Round 1 | 1 to 2 | `9/4` on 0 to 2 | `2` |
| Round 2 | 0 to 2 | `5` on 0 to 4 | `3` |
| Round 3 | 0 to 4 | buses 0 and 1 are cut off with injection 5 | none |

After the last step no angles balance the network (`blackout_of_cut` (`Grid.lean:388`)). With the limits raised to `2, 5/2, 3, 3/2, 2, 1, 2, 3/2`, the same grid passes the security test for every single outage.

## 4. Synchronization

In the lossless model a line with coupling `k` carries `k sin(th_i - th_j)`. A phase-locked state has constant angle differences that balance every injection. Lean core has no sine, so an angle is represented by a point `(x, y)` on the unit circle, and the sine and cosine of a difference are polynomials in these coordinates.

A second form of the cut theorem allows any function of the angle difference that is bounded by 1. The real sine is one (`no_lock_of_cut_any` (`Sync.lean:53`)).

### Cuts

If a locked state exists, every set of nodes exports at most the total coupling that leaves it (`sync_cut` (`Sync.lean:42`)). One violated set therefore rules out locking at any angles (`no_lock_of_cut` (`Sync.lean:47`)).

| Network | Is the cut test complete? | Theorem |
|---|---|---|
| Two buses | Yes, locking is possible up to `P = k` and impossible above | `pair_sharp` (`Sync.lean:436`) |
| Any tree | Yes, given square roots | `tree_lock_iff` (`Sync.lean:68`) |
| Triangle, unit couplings, `9/5` from node 0 to node 1 | No: every cut keeps 10 percent in reserve, yet no locked state exists | `mesh_gap` (`Sync.lean:136`) |

On a mesh, angles must also add up around each loop, and the cut test ignores this.

### Stiffness

Near a locked state the restoring force is governed by `sum k_e c_e (z_i - z_j)^2`, where `c_e` is the cosine on line `e`. If all cosines are positive, this form is positive on every direction that sums to zero iff the network is connected (`stiff_pos_iff_connected` (`Sync.lean:314`)).

A size follows from routes. Send one unit from each node to a common target, for example along a spanning tree (`spanning_tree_routes` (`Sync.lean:249`)), and add up the energy of all routes. The stiffness is at least 1 divided by that sum (`poincare` (`Sync.lean:213`), `locking_margin` (`Sync.lean:236`)). For two buses the bound is exact.

### Loss of stiffness

If the weights `k_e c_e` across some cut sum to less than zero, a direction that sums to zero has negative curvature (`negative_cut_saddle` (`Sync.lean:350`)). Two buses at transfer `3k/5` have one stable state with cosine `4/5` and one saddle with cosine `-4/5` (`pair_flip` (`Sync.lean:455`)).

A single line past a quarter turn need not destabilize. If its weight is `k < 0` and the rest of the network has positive weights and effective resistance `R` between its ends, stiffness stays positive iff `0 < 1 + kR` (`negative_line_iff` (`Sync.lean:376`)). The unit triangle at transfer `44/25` locks stably with cosine `-7/25` on the direct line (`mesh_near_limit` (`Examples.lean:131`)).

## 5. Inertia

Power `P` is lost at time 0. `M` is inertia, `D` is droop or damping, `w` is the frequency deviation, `R` limits its rate and `W` its size.

### One area

For `M w' + D w = -P` from rest, the first rate is `-P/M` for every `D` (`rocof_initial` (`Inertia.lean:22`)). Wherever the frequency stops moving it equals `-P/D` for every `M` (`droop_steady` (`Inertia.lean:29`)), and it comes arbitrarily close to that value (`swing_reaches` (`Inertia.lean:61`)).

Both limits hold for all time iff `P <= M R` and `P <= D W` (`sizing_iff` (`Inertia.lean:92`)). Neither resource replaces the other.

A meter that averages the rate over a window `h` reads `P/(M + hD/2)` for the midpoint step, which is less than the true first rate (`windowed_rocof` (`Inertia.lean:556`)).

### Governors and the lowest point

| Response | Condition for `w` to stay within `W` | Status | Theorem |
|---|---|---|---|
| Governor output changes at rate `-k w` | `P^2 <= k M W^2` | Sufficient for any damping, exact without damping | `governor_safe` (`Inertia.lean:142`), `governor_sizing_iff` (`Inertia.lean:156`) |
| Reserve ramps up at rate `r` | `P^2 <= 2 r M W` | Exact during the fall | `ramp_sizing_iff` (`Inertia.lean:252`) |
| Turbine with lag `T`, gain `k` | `P^2 (M + Tk) <= M ((D+k)W - P)^2` and `P <= (D+k)W` | Sufficient | `turbine_safe` (`Inertia.lean:284`), `turbine_needs` (`Inertia.lean:335`) |
| Two areas, tie line of strength `T` | `P^2 (T(M1+M2) + D2^2) <= T M ((D1+D2)W - P)^2` for `M = M1` and `M = M2`, and `P <= (D1+D2)W` | Sufficient | `two_area_safe` (`Inertia.lean:399`), `two_area_needs` (`Inertia.lean:471`) |

The first row rests on an energy bound: `(Mw')^2 + kMw^2` never exceeds `P^2` (`governor_energy` (`Inertia.lean:124`)).

The rate limit adds `P <= M R` in the governor, turbine and two-area rows. With two areas, `M` in that condition is the inertia `M1` of the area that loses the generator. The average over both areas hides the local rate (`two_area_start` (`Inertia.lean:381`)). The other area needs `P^2 <= M1 M2 R^2`.

### Discrete steps

Implicit midpoint steps with rational data stay rational. For one area with step `h D <= 2M`, the same two inequalities are necessary and sufficient, now over the rationals themselves (`steps_sizing_iff` (`Inertia.lean:588`)).

For the governor each step loses exactly the work done by damping (`gov_energy_step` (`Inertia.lean:642`)), so the bound on the lowest point holds at every step (`gov_steps_nadir` (`Inertia.lean:657`)).

An undersized example has `M = 6`, `k = 1/2`, `P = 1` and `W = 1/2`. The least safe inertia is 8. Four steps of length 1 without damping reach `-0.526`, outside the band.

### Placement

If area `i` may lose `P_i` and holds inertia `M_i`, the cheapest addition that meets the rate limit everywhere is the shortfall `max(0, P_i/R - M_i)` in each area. No other choice has the same total (`least_added_inertia` (`Inertia.lean:521`)).

## 6. The certificate checker

| Kind | Claim of an accepted certificate |
|---|---|
| `thomson` | This flow is the only one of least dissipation, with this value |
| `rayleigh` | These are the least dissipations before and after, and the second is not larger |
| `wardrop` | Every equilibrium takes longer with the last road than without it |
| `thermal` | The network is safe without the last line, and with it this line is overloaded |
| `secure` | Safe intact and after the loss of any single line that is not a bridge |
| `island` | With these lines out, no flow meets the injections |
| `cascade` | Safe intact, yet this outage trips these lines and ends in a blackout |
| `unsync` | No locked state exists at any angles |
| `cohesive` | This state is locked, all cosines are positive, stiffness is at least this value |
| `saddle` | This state is locked and has a direction of negative curvature |
| `lumped`, `governor`, `turbine`, `twoArea` | Rate and deviation stay within the limits for all time |
| `ramp` | The deviation stays within its limit until the reserve covers the loss |
| `undersized` | Every undamped trajectory breaks a limit |
| `run` | After this many midpoint steps the deviation is outside its band |
| `placement` | This added inertia meets every local limit at least total |

One theorem covers all 18 kinds: no faults implies the claim (`sound` (`Soundness.lean:128`)). The claims quantify over every ordered field that contains the rationals, so competing flows, angles and trajectories may be irrational.

For `lumped` and `governor` a rejection is informative too. With valid parameters it means that some limit is broken, in the governor case without damping (`lumped_exact` (`Soundness.lean:332`), `governor_exact` (`Soundness.lean:345`)).

### Tests

The verifier writes its 138 certificates as Lean data and fails if the file on disk differs. Lean then evaluates every one of them and finds the same faults in the same order (`genuine_accepted` (`Suite.lean:291`), `tampered_rejected` (`Suite.lean:296`)).

The checker can report 94 pairs of kind and fault. The tampered set contains all of them, and 93 occur alone. The exception is a cohesive certificate with a line to a missing node: such a line has cosine 0, so it is also reported as not cohesive.

Other tests avoid the checker. They use elimination, graph search and simulation:

| Test | Size |
|---|---|
| Change one number of a valid certificate; whatever is still accepted must still be true | 2,823 changes, 371 still accepted, all true |
| Outage factors against a direct solution on random networks | 200 outages, 43 bridges |
| Security against exhaustive outages; limits lowered by 0.1 percent are rejected | 261 limits |
| Window of the road paradox against all supports of route flows | 360 cases |
| Cut bound on random locked states | 632 cuts |
| Threshold for a negative line against the signature of the matrix | 120 cases |
| Governor energy at midpoint steps | 1,260 states |

## 7. What is new and what is not

| Part | Tag |
|---|---|
| Least dissipation (Thomson 1848), monotonicity (Rayleigh 1870), Kirchhoff's laws, effective resistance | N0, classical |
| Road paradox (Braess 1968), equilibrium (Wardrop 1952), intermediate demand range (Pas and Principio 1997), the `4/3` bound (Roughgarden and Tardos 2002) | N0, known |
| Paradox in oscillator and power networks (Witthaut and Timme 2012) | N0, known |
| Outage factors (Wood and Wollenberg), self share 1 iff bridge (Guo, Liang, Zocca, Low and Wierman 2020) | N0, known |
| Synchronization bounds for coupled oscillators (Dörfler and Bullo; Dörfler, Chertkov and Bullo 2013) | N0, known |
| Threshold for one negative line (Zelazo and Bürger 2014), route bounds for the Poincaré inequality | N0, known |
| Swing equation, first rate, droop, energy bounds; inertia placement in general (Poolla, Bolognani and Dörfler 2017) | N0, known |
| One exact interface for all four subjects, proved sound using the Lean core library alone, with matching limits where stated, tested against tampering | N1 |

N1 means assembled and checked here. The seven papers dated 1997 or later were looked up, and no systematic literature search was done. No priority is claimed for any single formula.

## 8. Limits

| Topic | Limit |
|---|---|
| Power flow | Direct current approximation: linear, no voltage, no reactive power, no losses in the balance. Losses are computed from the flows. |
| Outages | One line at a time for security. Cascades trip all overloaded lines at once in each round, with fixed injections, no operator action and no load shedding. |
| Synchronization | Lossless lines and constant voltage. Positive stiffness is a statement about the quadratic form; no theorem follows trajectories of the angles. |
| Inertia | One or two areas, linear response, a sudden constant loss. Turbine and two-area conditions are sufficient; the gap to the necessary ones is not closed. |
| Continuous time | The theorems describe every solution in a complete ordered field. Existence is proved for the ramp only. The real numbers are not constructed here. |
| Traffic | Affine delays and one origin and destination. The exact window is for the four-node example. |
| Checker | Sound, not complete except where stated. The Python code is tested against Lean, not verified. |

## 9. Reproduce

Run `python3 -I -B verify_grid_resilience.py`, then `./check.sh` inside `lean/`. The script builds the project, scans the source for unproved steps, lists the axioms of each of the 233 named theorems, and replays every declaration in a fresh kernel. Its output is stored in `lean_replay.txt`.
