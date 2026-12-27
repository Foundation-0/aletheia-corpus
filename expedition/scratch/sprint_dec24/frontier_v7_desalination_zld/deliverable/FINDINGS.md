VERDICT: PARTIAL

The lowest energy use within the area limit was 3.2432 kWh/m³. The model concentrates a sodium chloride solution from 35 to 250 g/L at 25 °C. The brine is still liquid. Zero liquid discharge would also require recovering the remaining water and separating solids.

## What the water contains

The 1.944231 kWh/m³ minimum assumes pure water at 87.0426% water recovery. The hybrid recovers 87.3032% and passes 0.8159 g/L of salt. Its own reversible minimum is 1.831034 kWh/m³. Comparing those two duties without accounting for the salt gives the wrong efficiency.

| Design at up to 75 bar | kWh/m³ product | Minimum | Efficiency | Membrane m² per m³/day | Product g/L |
|:--|--:|--:|--:|--:|--:|
| Seawater reverse osmosis (RO) + mechanical vapour recompression (MVR) | 8.19919 | 1.89141 | 23.07% | 1.79404 | 0.33158 |
| Three stages of osmotically assisted RO (OARO) | 3.84766 | 1.86907 | 48.58% | 13.99674 | 0.50163 |
| Batch RO + MVR | 7.84706 | 1.86368 | 23.75% | 3.66259 | 0.54446 |
| Batch RO + tapered sweep | 3.25488 | 1.83211 | 56.29% | 13.99967 | 0.80665 |
| Tapered sweep + MVR, original settings | 3.24287 | 1.83097 | 56.46% | 14.00095 | 0.81647 |
| Tapered sweep + MVR, revised batch flux | 3.24320 | 1.83103 | 56.46% | 13.99622 | 0.81589 |

Rounding area to 14.00 hid a breach. Raising the batch setting from 8.501005 to 8.51 litres per m² per hour brings the hybrid below 14. MVR supplies 0.814% of product water and adds 0.02119 m² of heat exchanger per m³/day.

Allowing the cascade to blend in feed at no energy cost gives both products the same salinity and recovery. The cascade then needs 3.81261 kWh/m³. The hybrid saves 14.93% against that case, but only 0.01079 kWh/m³ against the tapered design without MVR at equal salinity.

## Where the 1.412171 kWh/m³ above minimum goes

Pump inefficiency costs 0.460255, pressure recovery 0.025278 and channel friction 0.058546. Water transport costs 0.123496 at mean flux plus 0.055187 from variation. Salt diffusion adds 0.106907.

Concentration gradients cost 0.203267 in the feed film, 0.137932 inside the support and 0.027069 in the sweep film. Mixing adds 0.098466. The MVR compressor, heat transfer and evaporation conditions add 0.043709, 0.054518 and 0.017541 respectively. Total entropy generation is 17.05 kJ/K per m³.

## What breaks

Doubling and tripling the 400 µm support parameter require 18.74 and 23.62 m² per m³/day at the revised settings. The 35 °C screen needs 15.55. Doubling salt permeability lowers energy to 3.2323 kWh/m³ because more salt passes through. The product reaches 1.559 g/L.

The ideal local crossover at 250 g/L and 2 litres per m² per hour is 281.72 µm with serial film and support losses. The finite-support counterexample in the [derivation](THEOREM_AND_LEAN_BLUEPRINT.md) rules out treating the linearized loss as a general lower bound. No universal plant crossover follows.

The Pitzer calculation gives 270.82 bar at 250 g/L. The largest sampled membrane concentration across the six designs is 4.832 mol/kg, below the estimated 6.095 mol/kg halite limit. Gypsum risk still depends on calcium and sulphate activities absent from this model.

The independent audit rejected all 21 violations. All six current profiles conserve water and salt to below 2 × 10⁻¹⁶ relative error. The largest discrepancy in any of the revised hybrid's 13 losses is below 3 × 10⁻⁹ kWh/m³.

N0 covers published OARO, low-salt-rejection RO and cascading osmotically mediated RO. N1 covers this comparison of matched returns and a tapered sweep. The [methods and sources](README.md) give the scope of those labels. `SHA256SUMS` covers 17 files.
