# AeroCert-Q

AeroCert-Q checks whether a model cargo hexacopter can land after one motor fails. It gives engineers exact bounds on thrust, battery voltage, descent speed and remaining charge throughout each manoeuvre. All values below use SI units.

## Reproduce the results

From the directory containing this README, use Python 3 with POSIX `fork` and `sha256sum`. The programs need only the standard library and a CPU.

```sh
python3 -I -B run_all.py
python3 -I -B verify_aero_certs.py --unpinned
sha256sum -c SHA256SUMS
```

The first command regenerates four JSON files in temporary directories, compares every byte with the release and runs the verifier and mutation suite. It compares ordinary, optimised (`-O`) and warnings-as-errors (`-W error`) runs. An existing manifest must match. The second command displays the exact results with release pins disabled. Each JSON body still has to match its own digest.

`aero_engine.py` produces the witnesses. `verify_aero_certs.py` reads only the certificates and its own aircraft contract. `mutation_tests.py -v` lists individual rejection reasons. The manifest checks file integrity relative to a trusted copy. It carries no publisher signature.

## What the certificates establish

1. **Static thrust can conceal a brownout.** A 25 kg aircraft starts at 120 m, moving forward at 12 m/s, with zero sink, charge 3/8, resistance 23/200 ohm and a 1 m/s downdraft aloft. The healthy aircraft can hold level flight. Even four rotors have 3671/3924 surplus thrust at open-circuit voltage. With voltage sag, the yaw-locked controller reaches the flare at 2943/256 m and cannot keep the bus at 34 V.

2. **Small changes can reverse the result.** At half charge, the forward controller with relaxed yaw lands at 2357/16384 ohm and encounters brownout by 103977/131072 m at 2359/16384 ohm. Ten pairs test resistance, initial charge, mass and gust. Each width is below 1/256 of the larger endpoint, using payload above 21 kg for mass. The result applies to those commands. Each endpoint has its own proof.

3. **Forward speed and relaxed yaw reduce the reserve.** The escape keeps 12 m/s through the fast descent, flares before braking and lands at 31/16 m/s down and 3/4 m/s forward. In every cell its sufficient charge is below a charge at which the vertical baseline fails. A single initial charge of 905/2048 suffices across the box. The baseline needs more than 261/512 to cover the box.

4. **Even unrestricted trim has a power floor.** At nominal mass and density, every admissible touchdown needs more than 2409 W of electrical power. With initial charge 1/2 this bounds resistance from above. The same escape schedule reaches over 92% of that ceiling at the nominal point. Its verified box extends to over 80% of the nominal ceiling. The ceiling need not be attainable.

## How to read the proofs

The baseline brakes to zero forward speed, descends at 7/2 m/s and flares. A second yaw-locked schedule follows the same path as the escape, isolating the effect of yaw. The point cases use air density 6/5 kg/m³. The cliff tests vary one nominal value at a time, starting at charge 1/2 except for the gust test, which starts at 13/25.

The uncertainty grid has 8 mass intervals over [24,26] kg, 8 resistance intervals over [21/200,1/8] ohm and 2 density intervals over [117/100,6/5] kg/m³. Each of these 128 cells has 2 gust intervals over [0,2] m/s. Both controllers allow any measurable downdraft between zero and `W min(1,z/30)` in this grid. Point cases use that upper profile. W is a bound, so the sets of allowed wind histories can overlap.

**Forces and yaw.** With rotor 0 dead, let N be total thrust and c the opposite rotor's fraction. Pitch trim forces the two neighbouring rotors to carry `(1+c)N/2` together and the other pair `(1-3c)N/2`. Alternating spin gives yaw torque `-3 kq c N`. Zero torque requires c = 0. The schedules split each pair equally for roll trim. All six healthy rotors carry equal loads.

The escape uses c equal to 7/100, 1/20 and 9/100 in successive stages. With yaw inertia J positive and drag torque `-kr r |r|`, the verified bound `3 kq c N <= kr 8²` keeps a spin rate starting at zero within 8 rad/s. The verifier checks each loaded rotor against `T < (31/600) rho V²`.

**Motion and airflow.** Each phase has constant horizontal and downward accelerations. Speed is affine, altitude quadratic and sink nonnegative. Endpoint extrema and signed drag bounds therefore cover the full step with zero kinematic truncation error. The verifier encloses the force norm by squaring rational endpoints. Dot and cross products bound airspeed normal and tangential to the rotor disk.

For thrust T and disk area A, write `y = T/(2 rho A)`. Through-disk velocity L solves `(L - Vn)² (Vt² + L²) = y²` on the increasing branch above `max(0,Vn)`. If the left side already exceeds the target at zero, L is clamped to zero. This models no regeneration. Forward flow can reduce L. Electrical power is `sum(T L)/(FM eta) + 150`, with figure of merit 7/10 and controller efficiency 17/20.

The model excludes vortex ring state (VRS) per loaded rotor. Downward air-relative speed must be at most half the hover induced speed `sqrt(y)`, or horizontal airspeed must reach `sqrt(y)`. Using sink relative to the surface for the first test is conservative in a downdraft. At vertical sink 7/2, even a 1 m/s downdraft leaves the lightly loaded opposite rotor inside the forbidden region for c = 9/100.

**Bus and charge.** For charge s, `o = min(36+30s,40+10s)`. The model uses the upper root of `V(o-V) = R P`, with `I = P/V` and `ds/dt = -I/72000`. A negative discriminant means no equilibrium. The 34 V cutoff can trip while both roots still exist. A separate locked hover test at 3/20 ohm proves a negative discriminant.

On a step of length h the verifier evaluates the worst bus at a proposed lower charge b. It proves a positive discriminant and voltage at least v, then checks `b <= s_start - h P_high/(72000 v)`. Until a first crossing of b, the depletion rate cannot exceed that bound. This keeps the entire step above b. Failure witnesses reverse the bounds using starting charge, minimum load and minimum resistance.

At a failed command the minimum required voltage combines the cutoff and thrust ceiling. The verifier bounds the largest possible `V(o-V)` above that voltage. A strictly larger required `R P` rules out tracking. The impact calculation assumes a controller that cuts all thrust at the first infeasible command. Even an earlier trip leaves enough height to hit at 3 m/s or faster under the model's drag law.

**Limits on recovery.** Once the baseline has reached vertical sink above 33/16, a soft vertical landing must slow through that rate. During deceleration below it, thrust must cover weight less the largest allowed drag. At fixed vertical airspeed the power per rotor is convex in thrust, so equal loading gives the cheapest yaw-locked split. The bus cannot meet that bound at the failure charge.

The general obstruction uses the last airborne state. Contact requires sink at most 2 m/s, forward speed at most 1 m/s, downward acceleration at most 981/2000 m/s² and charge at least 1/10. With zero wind at contact, total thrust is at least 18543/80 N at nominal mass and density. The verifier constructs linear lower bounds on rotor power valid for every disk direction, including zero power at light loads.

Summing those bounds over the two pitch-trimmed pairs leaves a nonnegative coefficient on the opposite rotor's thrust. Dropping that term covers asymmetric allocations and arbitrary yaw. Completing the square gives `P <= o²/(4R)`. Restricting V to at least 34 V tightens this to `R P <= 34(o-34)` at the nominal charge. The verifier replays both linked controller certificates before comparing their results.

## Scope

These proofs apply to the stated point-mass model with instantaneous thrust and tilt tracking, independent disks, fixed resistance, assumed efficiencies and no horizontal wind. The contact acceleration limit applies immediately before impact. Removing it would change the obstruction. No claim covers recovery after switching away from a failed schedule, except for the stated vertical yaw-locked bound.

The model omits rotor wake interactions, attitude transients, thermal dynamics, controller delays and landing-site constraints. Its VRS thresholds are assumptions. [NASA's rotor inflow study](https://rotorcraft.arc.nasa.gov/Publications/files/Johnson%20TP-2005-213477.pdf) discusses the limits of momentum theory in descent. Aircraft use would require independent physical validation and flight qualification.
