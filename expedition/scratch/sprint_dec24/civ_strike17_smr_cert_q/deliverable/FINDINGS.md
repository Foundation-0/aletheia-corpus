# Passive cooling during a station blackout

In this 160 MW thermal model, the dual-elevation heat exchanger keeps the nominal plant within all four limits for at least 450744 s (about 125.2 h). The single bank loses its required subcooling margin by 209844 s. Both designs use 120000 kg of water and 10 square metres of exchanger area.

## What constant flow misses

The simplified calculation fixes flow at 19593/256 kg/s and conductance at 1743/128 kW/K. It reports 72 h of coping, a hot leg at most 1198609/4096 C and at least 39462 kg left. It assumes full coverage even though the water would be below the bottom of the bank by then.

With variable flow and falling coverage, all limits hold through 208944 s. At that instant flow is at most 68069/2048 kg/s and at most 25/256 of the area remains wet. The hot leg exceeds 315 C by 209844 s, leaving less than the required 15 K below saturation.

When flow stays fixed but the falling water level exposes tubes, the first trip occurs between 214044 and 214944 s. Variable flow thus advances the trip by 4200 to 6000 s. Assuming full coverage with variable flow makes the model pass 72 h.

## Pairs of 72 h tests

Each row varies one input. The relative width divides the endpoint difference by the larger value. The proofs leave the interval between the endpoints unresolved. At the passing resistance, the heat-flux ratio is at most 419419/524288, just below 4/5.

| Input | Passes 72 h | Fails by 72 h | Relative width |
|---|---|---|---|
| Initial gas fraction, 160 t pool | 1225/4096 | 307/1024, subcooling by 12476 s | 3/1228 |
| Initial pool mass in kg | 131045 | 130914, subcooling by 259200 s | 131/131045 |
| Loop resistance in Pa s²/kg², 160 t pool | 3247/4096 | 3251/4096, heat flux at shutdown | 4/3251 |

## Upgrade across 64 cells

The upgrade splits the exchanger area equally between two elevations, feeds the 60 t pool from a 60 t gravity tank and caps the gas fraction at 2/25. The cells span decay multipliers from 9/10 to 11/10, a shared fouling and gas index from 0 to 1 and initial water temperatures from 20 to 45 C.

Each cell compares a lower bound for the upgrade with an upper bound for the baseline. The smallest gain is 199200/260413 (over 76.4%). Even the shortest upgrade guarantee, 364813 s, exceeds the longest baseline deadline, 260413 s, by 104400/260413 (over 40%).

Across the upgrade cells the hot leg stays at or below 627551/2048 C and cladding at or below 629931/2048 C. Their limits are 315 C and 345 C. The heat-flux ratio stays at or below 3085/4096 against a limit of 4/5. The wet fraction stays at or above 41/2048 against a minimum of 1/50.

## Energy ceiling and scope

At 492538 s (about 136.8 h), nominal decay heat has released at least 310441140 kJ. Water can absorb 306120000 kJ and the primary can store at most 4320764 kJ more. Even with 12 m of head this leaves a deficit of at least 376 kJ. The energy test alone still permits 492537 s.

The nominal guarantee divided by the ceiling is 225372/246269 (about 91.5%). The smallest cell ratio is 26189/33406 (about 78.4%). Coping for the first 12000 s requires mean conductance of at least 4479/1024 kW/K.

The ceiling assumes the specified primary heat capacity, starting temperatures, resistance and heat sinks. The model omits stratification, two-phase loop flow and pump coastdown. Flow stays positive. The heat-flux test is a proxy. These proofs establish neither physical dryout nor plant performance.
