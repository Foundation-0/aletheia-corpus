# ElectroCert-Q findings

Four theorems about hydrogen building up in the oxygen side of a PEM electrolyzer, proved for a lumped continuous-time model with exact rational arithmetic, and re-proved by a checker that shares no code with the generator. `y` is the H2 mole fraction in the anode gas, the safety trip is 2% (1/50), the lower flammability limit (LFL) is 4% (1/25). Currents are in A/cm2, rated current is 2.

| # | Situation | Certified result |
|---|---|---|
| 1 | Cloud front: 2.0 to 0.1 in 60 s, 30 bar stack, 10% thinned membrane, pressure loop lag 600 s | Static curve says at most 0.85% along the whole path, the linearized model at most 0.81%. The nonlinear system passes 2% at 73.727 to 73.728 s and 4% at 135.006 to 135.007 s, and peaks between 5.551% and 5.553%. |
| 2 | Drop to 0.4, 9 bar stack without recombiner, gas trip that opens the circuit | Membrane 163.269 um: `y` stays under 2% forever. Membrane 163.268 um: trips at about 108.3 s and passes 4% within 50 s of the trip. Same flip for coolant at 333.700 K against 333.701 K (165 um membrane). |
| 3 | Whole uncertainty box, controlled pressure bleed plus current floor | Safe minimum current 0.185 instead of 0.594906: 68.9% deeper turndown, `y` never above 2%. |
| 4 | Recombiner dies at 0.2, worst case over the same box | With no action: 2% no earlier than 17.308 s, 4% no earlier than 88.733 s. Emergency venting keeps `y` under 2% if started by 2.78 s (2.79 s is too late) and under 4% if started by 85.68 s (85.69 s is too late). |

**What surprised us**
- Certificate 2 is a cliff only because of the interlock. The one-nanometre change moves the untripped peak by about 0.00001 percentage points. Cutting the current stops oxygen production while hydrogen keeps crossing, so the trip itself carries `y` to 4%. A nitrogen purge of 1.039e-6 mol/(cm2 s) at the trip is certified to hold 2%.
- In certificate 4 the time to reach 2% (17.3 s) is not the time available to prevent it (2.78 s). An operator who waits for the 2% alarm can still avoid 4%, but not 2%.

**Certificate 3 in detail.** Box: membrane thickness -20% to 0%, permeability +-15%, stack temperature 353.15 +-5 K (any measurable signal), pressure disturbance +-0.5 bar (any measurable signal), recombiner at least 80% effective. For any load signal the current floor alone keeps `y` at or under 2%. If the load also changes no faster than 10% of rated per minute and stays above 0.185, then after at most 140 s the floor never acts, so no power is imported. From 2%, `y` falls to 1.95% within 55 s; from 3%, within 230 s. An instant drop to 0.185 borrows at most 16.37 C/cm2 (8.2 s of rated current).

**Checking.** 51,652 exact checks in about 1 s. 636 of 636 mutants rejected, each for an expected reason, with hash pins off and again with pins on; 50 come from sabotaged engines. 31 of 31 controls behave. Identical output in all three interpreter modes; checker digest `e75918bb475734ed3ab0917f2f1808034c217601cc8b9fbf0906d490ad726c14`.

## Limitations
- One well-mixed anode volume. No 2D or 3D concentration gradients, local hotspots, pinholes, dead zones or bubble dynamics; local `y` can exceed the average. No pressure-swing adsorption or downstream gas cleaning.
- Material constants, holdup volume, lags and heat coefficients are representative round values chosen by us, not fitted to a named stack. The theorems hold for these numbers only.
- Not modelled: hydrogen supersaturation at the cathode, oxygen crossing the other way, water vapour, sensor delay, pressure dependence of the LFL.
- Certificate 1 refutes the nominal static curve and the linearization about full load. A static floor computed at full pressure and worst case (0.594909, certificate 3) would have forbidden that drop.
- The gain in certificate 3 is paid for in pressure: the 30 bar setpoint is held only above 0.835, and gas made below that needs more compression. A plant run permanently at low pressure would also reach low currents.
- One nanometre and one millikelvin show how sharp the model's threshold is. They are not manufacturing or control tolerances.
- Not a substitute for a process hazard analysis or a certified safety system.
