# ElectroCert-Q findings

Four certificates bound hydrogen in the oxygen compartment of a proton exchange membrane (PEM) electrolyzer. The model uses a well-mixed gas volume. It sets the trip at 2% (1/50) and the lower flammability limit (LFL) at 4% (1/25). Here `y` is the hydrogen mole fraction. Current densities are in A/cm², with 2 at rated load.

| Certificate | Conditions | What the checker proves |
|---|---|---|
| 1. Ramp without shutdown | 2 to 0.1 in 60 s, then hold. Initially 30 bar, membrane 10% thinner than nominal, pressure lag 600 s. | The steady curve stays at or below 0.85% and the linear model at or below 0.81%. The nonlinear model reaches 2% in 73.727–73.728 s and 4% in 135.006–135.007 s. Its peak lies between 5.5514% and 5.553%. |
| 2. Trip opens the circuit | 2 to 0.4 in 60 s, initially 9 bar, no recombiner. | At 333.15 K coolant, 163.269 µm keeps `y` below 2% forever. At 163.268 µm the trip occurs in 108.300–108.306 s. At 165 µm, 333.700 K stays below 2% and 333.701 K trips in 108.288–108.295 s. Both trips lead to 4% within another 50 s. |
| 3. Pressure bleed and current floor | All parameter combinations below, with the recombiner working. | A minimum request of 0.185 is feasible under the stated ramp conditions. The minimum at full pressure is above 0.594906 and at most 0.594909. The reduction is at least 68.9%. |
| 4. Recombiner loss | Current fixed at 0.2, initial pressure up to 5.5 bar, initial `y` up to 1.05%. | Without action the earliest crossings lie in 17.308–17.309 s for 2% and 88.733–88.734 s for 4%. Starting the vent by 2.78 s keeps `y` below 2%. A delay of 2.79 s can fail. For 4% the corresponding delays are 85.68 and 85.69 s. |

## Why the trip matters

In certificate 2, opening the circuit stops oxygen production while hydrogen keeps crossing. The abrupt change in outcome comes from the interlock. A continuous nitrogen purge of 1.039e-6 mol/(cm² s) starting at the trip holds `y` at or below 2% in both cases. The 1 nm and 1 mK differences describe the model's sensitivity. They give no manufacturing or control tolerances.

In certificate 4, the vent takes time to reduce pressure. Waiting for the 2% alarm loses the guarantee of staying below 2%. In the worst initial state the alarm occurs well before the last certified delay for avoiding 4%.

## Conditions for certificate 3

Thickness ranges from 80% to 100% of 178 µm. The transport multiplier is 1 ± 15%, temperature is 353.15 ± 5 K and pressure disturbance is ±0.5 bar. The recombiner consumes 80% to 100% of the crossing hydrogen. Temperature and disturbance can be any measurable signals in range. Certificate 4 uses the same ranges until the recombiner fails.

From 1 to 30.5 bar and `0 <= y <= 2%`, the controller keeps `y` at or below 2% for any measurable request from zero to rated load, provided extra current is available. From 2%, `y` falls to 1.95% within 55 s. A separate recovery bound from 3% gives 230 s.

If demand stays at or above 0.185 and changes at most 10% of rated load per minute, the controller needs no extra current after 140 s. A sudden drop to a sustained 0.185 uses at most 16.37 C/cm² extra, about 8.2 s at rated load. The pressure target reaches 30 bar at 0.835. Gas produced below that target may need further compression.

## Scope and checks

The model omits 2D and 3D gradients, local hotspots, dead zones, pinholes, bubbles, water vapour, reverse oxygen crossover, cathode supersaturation and pressure-swing adsorption. Local concentrations may exceed the average. The model assumes ideal pressure control with specified lags, immediate sensing and fixed thresholds.

The parameters are illustrative. These proofs cover the equations in `METHODS.md` and do not validate a plant or prescribe emergency procedures.

The checker makes 52,373 checks with hash pins and 52,369 without. All 690 distinct mutants, including 53 from sabotaged engines, fail for the expected reason in each setting. All 31 controls pass. The pinned report digest in all three Python modes is `1340b89e5d76da85c48a57428b7180315eb87edf95da82128a37817e4a9881f9`.
