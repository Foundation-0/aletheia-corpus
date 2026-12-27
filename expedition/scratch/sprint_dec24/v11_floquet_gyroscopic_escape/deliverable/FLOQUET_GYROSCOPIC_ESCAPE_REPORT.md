# Switching, pulsing and gyroscopic forces: exact limits on beating a static bound

A static bound says how well a system can do when its settings are held constant. Changing the settings periodically sometimes does better. This report gives exact conditions for four families of systems, with a rational example on each side of every condition.

Proofs are in Lean 4 and use only its core library. They hold over any linearly ordered field, so they cover the rational and the real numbers.

Theorems about long-run behaviour also assume that every number lies below some natural number. Locations are given as file and line under `lean/FloquetEscape/`.

## 1. Switching between maps of the plane

A map is stable here if every orbit tends to zero.

Three descriptions of stability are proved equal: the trace and determinant test of Jury, the existence of a quadratic form that shrinks at every step (`jury_iff_lyap` (`Planar.lean:215`)), and the behaviour of the orbits (`jury_iff_vanishes` (`Planar.lean:333`)). For two maps used in turn, the whole alternating orbit tends to zero iff the product passes the test (`alt_vanishes_iff` (`Switching.lean:38`)).

### Escape

Take `A = [3/2 1; 0 1/2]` and `B = [1/2 0; -1 3/2]`. Each stretches one direction by `3/2`, so each has diverging orbits. The product `BA` has trace `1/2` and determinant `9/16`. The form `V = 3x^2 + 2xy + y^2` is multiplied by `9/16` in every period (`noncommuting_certificate` (`Switching.lean:246`)).

No fixed mixture `(1-t)A + tB` is stable, so averaging the two maps does not explain the effect (`noncommuting_escape` (`Switching.lean:237`)).

### What forbids escape

| Situation | Result | Theorem |
|---|---|---|
| Both maps have determinant at least 1 | Product never stable | `area_obstruction` (`Switching.lean:75`) |
| All modes keep a common direction, none shrinks it | No schedule of any length is stable | `shared_direction_no_escape` (`Switching.lean:108`) |
| Maps commute | Order does not matter, only how often each is used | `commuting_order_irrelevant` (`Switching.lean:127`) |
| Maps commute, one rotates | No escape | `commuting_rotation_no_escape` (`Switching.lean:203`) |
| Maps commute and preserve area, one stretches | Product never rotates | `area_preserving_no_escape` (`Switching.lean:162`) |
| One function `V` keeps at least a fraction `b` in every mode | A mode that keeps exactly `b` is the best schedule | `best_static_is_optimal` (`Switching.lean:365`) |

### The role of the commutator

The commutator `[A,B] = AB - BA` measures how much the order matters. For any two plane matrices, with `disc(X) = tr(X)^2 - 4 det(X)`, an identity holds without hypotheses (`commutator_identity` (`Switching.lean:142`)):

```text
-4 det(A) det[A,B] = (2 det(A) tr(B) - tr(A) tr(AB))^2 - disc(A) disc(AB)
```

Maps that preserve area have determinant 1. Their orbits cannot shrink, so the best possible product is a rotation, with `|tr| < 2`. For them the identity gives a price (`commutator_floor` (`Switching.lean:171`)). The left factor below is the instability removed and the right factor is the margin gained:

```text
(tr(A)^2 - 4)(4 - tr(AB)^2) <= -4 det[A,B],   equality iff 2 tr(B) = tr(A) tr(AB)
```

In that class a nonzero commutator is necessary (`escape_needs_commutator` (`Switching.lean:183`)). **It is not necessary in general.** The maps `diag(2, 1/4)` and `diag(1/4, 2)` commute, each is unstable, and their product is `1/2` times the identity (`commuting_can_escape` (`Switching.lean:254`)). Each map shrinks the direction that the other stretches.

### Alternating focusing

A lens that focuses in one plane defocuses in the other. One cell drifts, receives a kick of strength `k`, and is damped by the factor `r`. With `0 < r < 1` and `k > 0`, each fixed polarity is unstable in some plane while the alternation is stable in both iff `(1-r)^2 <= rk < 1 + r^2` (`focusing_window` (`Switching.lean:307`)). In units of `k` the window has length 2 for every damping.

### Finitely many states

For a system with finitely many states, exactly one of two things is true. Either one storage function, shared by all modes, proves the static bound, or some periodic schedule beats it (`storage_iff_no_escape` (`Alternative.lean:133`)). The proof constructs the function or the schedule.

## 2. A catalyst whose binding strength oscillates

One site is empty or occupied. Reactant fills it, product leaves it, and both steps can reverse. Strong binding fills the site quickly and empties it slowly. The best fixed strength lies in between, which gives the volcano curve of Sabatier.

The static curve uses rates that split the binding energy evenly between the forward and reverse steps. Its peak value is exact and only the peak attains it (`volcano_ceiling` (`Volcano.lean:38`)).

### Escape above the peak

| Quantity | Value |
|---|---|
| Peak of the static curve, per tick | `30/289` |
| Switching between strengths `16` and `1/16`, per tick | `3855/9826` |
| Ratio | `257/68`, about 3.78 |
| Work per cycle | `15/17` of the energy swing |

All four values are in `volcano_escape` (`Volcano.lean:306`).

### The bill

For any closed run, output equals the static turnover of the phases used plus a term that counts how occupancy is shuttled between them (`gain_identity` (`Catalysis.lean:120`)). With two phases, extra output times the energy swing equals work times the difference in channel share (`gain_work_law` (`Catalysis.lean:174`)).

Suppose the phase that binds more strongly also fills at least as fast and empties at most as fast. Then work is never negative, and each molecule above the ceiling costs at least the energy swing (`above_ceiling_costs_work` (`Catalysis.lean:306`)). If the energies differ and the work is zero, output stays at or below the ceiling (`zero_work_below_ceiling` (`Catalysis.lean:296`)).

On the volcano each extra molecule costs at least `4 kT` (`four_kT` (`Volcano.lean:258`)). This statement takes the logarithm as a function with two assumed properties: it turns products into sums, and `log x >= 2(x-1)/(x+1)` for `x >= 1`. The real logarithm has both. Lean core has no real logarithm, so the assumption stays visible in the theorem.

### Where the hypotheses matter

| Dropped hypothesis | What happens | Theorem |
|---|---|---|
| Different binding energies | Gates that open one channel at a time make `123/500` per tick against `3/20` for the best fixed mixture, with zero switching work. The reactant pays. | `gate_escape_without_work` (`Volcano.lean:334`) |
| Strong phase fills faster and empties slower | The run beats both static phases and returns work | `reversed_escape_returns_work` (`Volcano.lean:364`) |
| Driving force between reservoirs | With balanced reservoirs, work alone makes `4/15` per cycle at cost `1/3` of the swing | `equilibrium_pump` (`Volcano.lean:387`) |
| Channel barriers that differ | If all four rates share one barrier factor and the reservoirs balance, no schedule makes anything | `no_pumping` (`Volcano.lean:90`) |

## 3. Pulsed driving

A waveform holds level `j` for part of a period. Its hazard, such as heat load or ion depletion, is averaged over the period. Two effects are often confused: the shape of the hazard curve and the memory of the system.

### The shape decides the sign

Holding the mean level is never worse than pulsing, for every waveform, iff the hazard is convex, meaning that it curves upward or is straight (`no_pulse_iff_convex` (`Pulse.lean:67`)). For the hazard `a j^2 + b j + c` the cost of pulsing is `a` times the variance of the waveform (`quadratic_slack` (`Pulse.lean:96`)).

With `a > 0` it is zero iff all levels held for a positive time are equal (`slack_zero_iff_constant` (`Pulse.lean:135`)).

A stored quantity with a peak limit gives a second obstruction. If recovery is at most `R` on the safe set, no periodic drive has mean above `R`, for any recovery law (`storage_no_escape` (`Pulse.lean:167`)).

### Saturation lets pulses win, up to an exact limit

For the hazard `j/(1+j)`, steady level `j0` and peak `J > j0`, the best mean at equal hazard is `j0 (1+J)/(1+j0)`. An on and off waveform with duty `j0(1+J)/(J(1+j0))` attains it (`saturation_escape` (`Pulse.lean:251`)). At `j0 = 1` and `J = 3` the duty is `2/3` and the mean doubles.

### Memory decides only the size

A store that keeps the fraction `l` of itself per tick smooths the drive. It cannot change the sign: a convex hazard is never lowered by pulsing and a concave one is never raised (`relax_no_escape` (`Pulse.lean:318`), `relax_escape` (`Pulse.lean:327`)). For the square wave the effect is scaled by `((1-l)/(1+l))^2` (`square_wave_quadratic` (`Pulse.lean:347`)).

The same pulse can win or lose depending on which limit applies. With recovery `z^2`, the run `z = 0, 1, 0, 1` carries twice the steady drive at equal mean store and half of it at equal peak (`one_pulse_two_verdicts` (`Pulse.lean:397`)).

## 4. Gyroscopic forces and damping

Two coordinates obey

```text
x'' = a x + g y' - d x' - n y
y'' = b y - g x' - e y' + n x
```

Positive `a` and `b` are unstable directions, `g` is gyroscopic coupling, `d` and `e` are damping, and `n` is a circulatory force that pushes sideways.

Orbits are taken for the implicit midpoint step. This rational map preserves or lowers a quadratic form when the continuous flow does. Orbits exist from every start when the step is short enough (`orbit_exists` (`Reversible.lean:406`)).

### Why one stored energy is not enough

Under a rotation `A`, the rate of change of a quadratic storage cannot be negative at both `x` and `Ax`, so no storage decreases strictly (`rotation_defeats_storage` (`Reversible.lean:14`)). For skew flow in any dimension the rates at the unit vectors add up to zero, with the same consequence (`skew_defeats_storage` (`Reversible.lean:24`)).

When reversible and dissipative parts act together, the pair of operators yields two separate balances: energy is kept, entropy changes by the dissipative term alone (`metriplectic_pair` (`Reversible.lean:44`)).

### Stabilization by coupling

With no damping and `g` not zero, let `q = g^2 - a - b`. A conserved positive definite form exists iff `ab > 0`, `q > 0` and `q^2 > 4ab`, or `a = b = 0` (`conserved_form_iff` (`Gyroscopic.lean:146`)). A single unstable direction therefore has no such form, whatever the coupling.

When the condition holds and both directions are unstable, every orbit stays within a fixed multiple of its start (`gyro_stabilizes` (`Gyroscopic.lean:92`)).

For equal directions `a = b = k`, the certificate is energy plus a multiple of a rotation invariant, and one exists iff `g^2 > 4k` (`energyCasimir_iff` (`Gyroscopic.lean:298`)).

### Damping destroys it

In the same range, any positive damping in both coordinates makes every orbit released from rest away from the origin leave every ball for good (`dissipation_destroys` (`Damping.lean:109`)). The growth form is explicit (`damping_certificate` (`Damping.lean:42`)).

A weaker statement needs only one unstable direction and nonnegative damping: an orbit that starts with negative energy never settles (`energy_trap` (`Damping.lean:14`)).

A circulatory force alone destabilizes two equal springs, however stiff (`merkin_circulatory` (`Damping.lean:130`)).

### Turning the damper repairs it

Let the damper act on velocity relative to a frame that turns at rate `w`. For `d > 0` and a short enough step, all orbits settle iff `k + g w + w^2 < 0` (`turning_damper_iff` (`Damping.lean:350`)). A suitable `w` exists iff `g^2 > 4k` (`turning_window` (`Damping.lean:374`)), the same condition as for stabilization by coupling.

| System with `k = 1`, `g = 3`, step `1/2`, start `(1,0)` at rest | Exact computation |
|---|---|
| No damping | Squared length of the state stays below 10 for 200 steps |
| Damping `1/10` | Squared length passes 100 after 247 steps |
| Damping `1/2`, turning at `-3/2` | Squared length falls below `1/100` after 20 steps |

## 5. The certificate checker

| Kind | Claim of an accepted certificate |
|---|---|
| `area` | The product of this commuting pair never rotates |
| `shared` | No schedule of these modes is stable |
| `escape` | Both maps diverge, the alternation settles, no fixed mixture is stable |
| `window` | Both fixed polarities fail and the alternation is stable in both planes |
| `volcano` | This is the static ceiling and only this strength attains it |
| `cycle` | This schedule beats the ceiling and its work covers the floor |
| `zeroWork` | This schedule stays at or below the ceiling |
| `pulse` | Pulsing costs exactly this much |
| `onOff` | This duty attains the exact limit of the saturation gain |
| `bounded` | Every orbit stays within a fixed multiple of its start |
| `grow` | The orbit from this start leaves every ball |
| `settle` | Every orbit tends to zero |

One theorem covers all twelve kinds: no faults implies the claim (`sound` (`Checker.lean:215`)). The Python program and the Lean definition follow the same list of conditions.

The verifier writes its 86 certificates as Lean data and fails if the file on disk differs. Lean then evaluates every one of them and finds the same faults in the same order (`genuine_accepted` (`Suite.lean:187`), `tampered_rejected` (`Suite.lean:192`)).

The tampered set contains each of the 48 pairs of kind and fault in isolation. Examples are a form with reversed sign, a conserved form used on a damped system, a kick placed on the open edge of the window, and a zero work claim for the volcano run.

A second part of the verifier avoids the certificates where it can. It compares the window with the trace and determinant test on 1,817 grid points. It compares the turning damper condition with the Routh and Hurwitz test in continuous time on 1,300 grid points. It also tests the gain and work law on 3,000 random schedules.

## 6. What is new and what is not

| Part | Tag |
|---|---|
| Floquet theory, Jury test, Lyapunov forms, alternating gradient focusing (Courant and Snyder), Paul traps | N0, classical |
| Volcano curve (Sabatier), dynamic catalysis (Ardagh, Abdelrahman and Dauenhauer), detailed balance | N0, known |
| Jensen's inequality, chord bounds, potentials against positive cycles | N0, classical |
| Gyroscopic stabilization and its loss under damping (Kelvin, Tait, Chetaev), circulatory instability (Merkin), rotating damping in rotor dynamics, metriplectic systems (Morrison) | N0, classical |
| One exact interface for all four, with matching limits on both sides and proofs checked by machine | N1 |

N1 means assembled and checked here. No literature search was done, so no priority is claimed for any single formula, including the commutator price and the turning damper condition.

## 7. Limits

| Topic | Limit |
|---|---|
| Size | Switching results are for plane maps, except the shared function and finite state results. Oscillator results are for two coordinates. |
| Time | Orbit theorems for oscillators concern the midpoint step. The continuous flow is tested on a grid in Python and is not covered by a Lean theorem about trajectories. |
| Catalysis | One site, no interaction between sites. The work law is for two phases; the gain identity covers any number. |
| Checker | Sound, not complete: rejection does not refute the claim. The Python code is tested against Lean, not verified. |
| Physics | Rates, hazards and stiffnesses are model inputs. No experiment or device is modelled. |

## 8. Reproduce

Run `python3 -I -B verify_floquet_escape.py`, then `./check.sh` inside `lean/`. The script builds the project, scans the source for unproved steps, lists the axioms of each of the 230 named theorems, and replays every declaration in a fresh kernel. Its output is stored in `lean_replay.txt`.
