# RailCert-Q

RailCert-Q checks whether a braking electric train can stop clear of another train on wet rail. It also bounds how closely trains can run and how much energy a nearby load can save. The inputs describe an illustrative DC railway. The results confer no operating authority.

## Reproduce the results

Use Python 3.14 on Linux with the standard library and process forking. Start in this directory. See [FINDINGS.md](FINDINGS.md) for the numerical results.

```sh
python3 -I -B run_all.py
python3 -I -B verify_rail_certs.py
python3 -I -B mutation_tests.py
sha256sum -c SHA256SUMS
```

The first command checks the release. The next two run the verifier and fault tests separately. To regenerate the certificates and replace the manifest after the tests pass, run `python3 -I -B run_all.py --seal`. Direct runs of the engine, verifier and tests accept a worker count in `RAILCERT_JOBS`.

## Train and track

The follower's front starts at x = 0. Its effective mass is 27/25 times mass m. With q the tangent of half the downhill angle, sine is 2q/(1+q²) and cosine is (1-q²)/(1+q²). In SI units the force balance is

```text
dx/dt = v
(27/25) m dv/dt = m g sin(theta) - (2500 + 60 v + 6 v²) - F
```

The 200 m train covers [x-200,x]. The fraction of its length on [300,550] weights patch friction against dry friction 13/100. The brake force ceiling A is that weighted coefficient times m g cos(theta). This assumes uniform weight and ideal distribution of effort. The slide check concerns total adhesion, with no axle or wheel dynamics.

For the first second the brake supplies zero force. Over the next second the allowed fraction r rises linearly from zero to one. Total effort is r times the lesser of the commanded force and the adhesion limit. The ordinary blend supplies any shortfall in regeneration by friction and switches to friction below 5 m/s. It can change the split instantly.

## Voltage and brake transfer

For a feeder that accepts returned power, R = R₀ + x/50000 ohms. The shared bus has a 3450 V source. With net current I positive towards the source, V = 3450 + RI and VI equals electrical regeneration less nearby demand. The higher root of V(V-3450) = R(P_regen-P_load) increases with net power. The verifier tests both voltage limits by substitution.

Regeneration converts 9/10 of mechanical power. Full demand trips at the first crossing above 3600 V. Equality is allowed. A trip cuts regeneration for the rest of the stop. The brake supplies zero effort for 3/2 s and then ramps up over 1 s. The bounded blend caps injection at P_load + 3590(3590-3450)/R_worst, using the largest resistance out to 4000 m.

## Moving lead and fixed obstacle

For the first two certificates both trains start at 40 m/s. The follower weighs 200 t, q = 1/200 and its specific brake demand is 1 m/s². The lead rear starts one clear gap ahead. It decelerates at 135053/108000 m/s² until rest. Its friction brake is already engaged. The verifier checks feasibility with the same mass, grade and patch but a separate dry coefficient of 13/50.

The lead slows at least as fast as the follower while moving. Clearance therefore reaches its minimum at the end. A negative projection means contact occurred earlier. The nominal screen allows 1.5 s at line speed and then assumes 9/10 m/s². The line trip precedes patch entry. The delay and reduced adhesion both add distance.

The last two certificates use a stationary rear and require 10 m clearance. For stopping distance D, front-to-front headway is (200+10+D)/40 seconds. Throughput is 3600 divided by that headway. This calculation omits station stops, traffic interactions and timetable constraints.

## What each cell guarantees

The grid divides patch friction [1/20,9/100], q [0,1/125], mass [180000,220000] kg and initial resistance [2/5,3/5] ohm into 8 × 4 × 4 × 1 closed cells. Adjacent cells share faces. The verifier checks every interval product and the exact volume 64/25. Either adjoining cell works at a shared face.

The controller knows the patch and the cell. It uses the lowest friction and highest q in that cell, limits force to 9/10 of the resulting adhesion and requests at most 11/10 N per kg. It needs a 4 MW load at the same bus for up to 90 s. The verifier bounds time to rest inside that window. Loss of the load during braking is outside the model.

The uniform baseline assumes the patch limit everywhere, with the same 9/10 factor and no nearby load. The second baseline requests 11/10 N per kg with full adhesion and no injection cap. Even at the lightest mass and smallest resistance it trips by the end of build-up. Its maximum electrical return before cutout is 1350 kJ.

Throughput compares headways that must work for a whole cell. A single baseline run at a difficult corner gives a necessary distance for that baseline. The coordinated distance covers every point. Neither gain promises the same advantage if each train could choose its gap with perfect knowledge of all parameters.

## Energy accounting

The cycle assigns the same acceleration cost to each policy. On a level 1000 m approach from rest to 40 m/s without overspeed, take kinetic energy plus drag work divided by 17/20. The upper bound uses the heaviest mass and drag at 40 m/s. This fixed efficiency covers the traction supply. Auxiliary loads and any extra journey after the stop are excluded.

Net cost subtracts the source energy saved by braking. The neighbour's own draw is removed using a run with the same load and resistance but zero injection. Subtracting the bus equations gives a source credit of 3450/(V+V_without-3450) per injected joule. This is at least 3450/3600 with coordination and at most one without a neighbour.

Uniform braking uses the same force per unit mass at a given time throughout a cell. Higher mass reduces drag per unit mass and steeper grade raises speed. The heaviest, steepest run bounds its recovery above, including the cutoff. For the coordinated lower bound the verifier brackets speed and arrival time with both extreme runs and omits uncertain cutoff intervals.

## Why the necessary bounds hold

Every admissible controller brakes passively until first rest, with 0 ≤ F ≤ rA and the stated voltage and conversion limits. There is no propulsion, storage or other energy sink. Friction can supply the entire admissible effort. The controller may coast or vary effort. Maximum allowed braking gives the shortest stop, whether or not power can return to the line.

At a fixed distance, maximum braking gives the lowest speed and latest arrival. It therefore bounds both available effort and the power-limited regenerative force P_max/v from above. The proof even allows recovery down to rest. Beyond that shortest stop it credits full dry adhesion up to the distance budget. Subtracting these credits and drag from kinetic plus grade work bounds frictional heat below.

The heat bounds concern the hardest corner and the distances in the findings. The verifier derives the 41 m/s speed bound from coasting before 260 m and remaining braking work afterwards. The coordinated distance budget uses 21/20 times an upper bound on the shortest stop. Without a stopping deadline these positive heat floors need not hold.

## Independent checks

`rail_engine.py` integrates velocity and position in time. It bounds overlap throughout each step and integrates the linear ramps twice. `verify_rail_certs.py` imports no engine code. It integrates squared speed and arrival time against distance, using integer square root brackets. Both methods use integers and exact fractions with outward bounds.

On each increasing ramp, greater squared speed means earlier arrival and no more braking. This preserves the ordering of the two extreme runs. At a trip each method brackets first crossing, permits zero effort during the uncertain switch and bounds air braking by the earliest and latest restart. Every published interval must contain the independent bounds.

The runner compares regenerated bytes and program output in isolated, optimised and warnings-as-errors modes. It checks the syntax tree and samples divisions at runtime. The manifest covers every release file except itself. Checksums detect edits relative to a trusted copy.

The tests change 522 distinct certificate payloads, including 178 that recalculate related quantities. Original pins must reject each new digest. With pins removed or replaced, the same content check must reject the change. Tests also cover 26 faulty engine outputs, 12 verifier faults, damaged digests and invalid inputs.
