# Detachment window and X-point collapse in a one-dimensional divertor model

## Verdict

| Status | Statement |
|:--|:--|
| **VERIFIED** (in the model) | 72 steady states of the full one-dimensional equations are enclosed in exact arithmetic. From them follow 90 statements about windows, widening, attached states above the X-point limit, power steps and enrichment, for ITER-B, SPARC and DEMO with N, Ne and Ar. Seven more statements about the reduced law are decided by integer comparison. |
| **VERIFIED** (reduced model) | 19 Lean theorems: the window law, its strict growth with flux expansion, the power-step threshold, front stability, the blending bounds and the enrichment ceiling. |
| **PARTIAL** | Fold positions, critical flux expansions, sensitivity tables, blends and all time-dependent runs are floating-point results. The claim that slow seeding skips the window at `R=1` fails for N and Ar under a flux limiter of 0.2 or with a leg of 40% of the line, for Ar at 1.5 times the density, and for Ar or all species when the impurity radiates less above the X-point. |
| **PARTIAL** | The window law and the stability of fronts in the leg are not new. Lipschultz et al. (2016) derived them. The exact enclosures, the comparison with a finite-temperature target and the seeding-access limit computed here are this study's additions. The hysteresis mechanism itself is known (Cowley et al. 2022). No exhaustive literature search was done. |
| **OBSTRUCTION** | Blending two species does not widen the window beyond the better pure species, and does not lower the `Z_eff` cost below the cheaper one. |
| **OBSTRUCTION** | Without flux expansion no species survives a sustained 2× power step at fixed seeding. At `R=2` none survives 3×. |
| **OBSTRUCTION** | At the central value of the enrichment regression, neon exceeds a `Z_eff` rise of 0.6 at every flux expansion up to 3 in ITER-B, SPARC and DEMO. |
| **NOT ESTABLISHED** | That any real machine behaves this way. Nothing here was compared with an experiment. |

`R` is the total flux expansion `B_X/B_t`. The window is `f_X/f_lo - 1`, where `f_lo` is the least impurity fraction with a target at or below 5 eV and `f_X` is the fraction that puts the radiation front at the X-point.

## Equations

`s` runs along the field from the target (0) past the X-point (`Ld`) to the midplane (`Ld+Lm`). `b = B/B_X` rises linearly from `1/R` to 1 in the leg and stays 1 above it.

```
q = -k0 T^(5/2) dT/ds            optional flux limiter q/(1 - q/q_fl)
b d(q/b)/ds = f n^2 L_Z(T) - S   S = q_X/Lm above the X-point, 0 in the leg
n T = n_u T_u                    electron pressure constant above the target layer
```

Conditions: zero flux and `T = T_u` at the midplane. At the target, a sheath with heat transmission factor 8 and the fitted momentum, power and density losses of the recycling layer from Body et al. (2025). Those fits stand in for ionisation, recombination and neutral friction. `L_Z` is the published non-coronal polynomial fit of Mavrin (2017) at `n_e tau = 5e16 s/m³`.

Multiplying the first two equations gives the first integral behind the Lengyel model:

```
d(q²)/dT = 2 k0 f (n_u T_u)² T^(1/2) L_Z(T)          (leg, b constant)
q_top² - q_bottom² = 2 k0 f (n_u T_u)² ∫ T^(1/2) L_Z dT
```

If the front is thin, all of `q` is removed at one place. With `T_u^(7/2)` proportional to `q` times the distance to the midplane, the fraction that holds the front at the X-point divided by the fraction that holds it at the target is

```
f_X/f_t = R² [1 + (Ld/Lm)(1 + 1/R)]^(4/7)
largest power step at fixed f:   m^(10/7) = f_X/f_t
```

**Stability.** Let `F(s)` be the fraction that holds a front at `s`. A front at `s` moves up when `f > F(s)`. It is stable where `F` rises with `s` and runs away where `F` falls. The turning point `dF/ds = 0` is the fold. In the leg `F` rises, because `b` rises and the remaining distance shrinks. Above the X-point the reduced model gives `F` proportional to `(1-y)^(6/7)`, which falls. The full model shows the same change of sign at the X-point in the computed front positions. The collapse limit in this study is therefore `f_X`.

**Attached branch.** With the target at temperature `T_t`, the steady states form a curve `f(T_t)`. Its folds satisfy `df/dT_t = 0` at fixed power, which is the same turning point as `dq/dT_t = 0` at fixed seeding. The largest `f` on that curve is `f_hot`. Raising the seeding slowly from a hot target leaves the attached branch only at `f_hot`.

## Cases and sources

| Case | `q_X`, GW/m² | `n_u`, 1/m³ | `Lm`, m | `Ld`, m | Source of the range |
|:--|--:|--:|--:|--:|:--|
| ITER-A | 0.3 | 4.0e19 | 80 | 20 | Flux tube in the ITER neon database, Moulton et al. 2021 |
| ITER-B | 1.0 | 4.0e19 | 80 | 20 | Assumed narrow heat-flux width |
| SPARC | 2.0 | 1.0e20 | 19.2 | 4.8 | Length and density from Kuang et al. 2020. That paper expects unmitigated peaks above 10 GW/m², so 2 is a mild case |
| DEMO | 1.2 | 4.2e19 | 94.4 | 23.6 | Järvinen et al. 2022 |

`k0 = 2390 W/(m eV^(7/2))`. The leg is 20% of the field line in every case, the reference value of Lipschultz et al. At 5 eV and a 3° field angle the target receives about 3 MW/m² (ITER-A), 4.2 to 4.4 (ITER-B), 4.9 to 5.1 (DEMO) and 8.6 to 9.0 (SPARC), including surface recombination and excluding radiation. SPARC therefore meets a 10 MW/m² limit and misses a 5 MW/m² one.

## Results

### Window width

| Case | Species | `f` at 5 eV, `R=1` | `R=2` | `f_X` | Window `R=1` | `R=1.5` | `R=2` | `R=3` | Proved `R=1` | Proved `R=2` |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| ITER-A | N | 0.0662 | 0.0199 | 0.0916 | 0.38 | 1.59 | 3.61 | 16.67 |  |  |
| ITER-A | Ne | 0.0179 | 0.00723 | 0.024 | 0.34 | 1.13 | 2.31 | 9.50 |  |  |
| ITER-A | Ar | 0.01 | 0.00328 | 0.0139 | 0.39 | 1.48 | 3.25 | 14.37 |  |  |
| ITER-B | N | 0.279 | 0.116 | 0.38 | 0.36 | 1.20 | 2.27 | 5.21 | 0.29 | 2.14 |
| ITER-B | Ne | 0.0788 | 0.038 | 0.101 | 0.28 | 0.93 | 1.65 | 3.37 | 0.22 | 1.55 |
| ITER-B | Ar | 0.0417 | 0.0183 | 0.0577 | 0.38 | 1.18 | 2.16 | 4.74 | 0.32 | 2.04 |
| SPARC | N | 0.338 | 0.133 | 0.454 | 0.34 | 1.25 | 2.40 | 5.56 | 0.27 | 2.26 |
| SPARC | Ne | 0.0928 | 0.0478 | 0.117 | 0.26 | 0.83 | 1.45 | 2.89 | 0.21 | 1.36 |
| SPARC | Ar | 0.0517 | 0.0219 | 0.0688 | 0.33 | 1.15 | 2.15 | 4.75 | 0.27 | 2.03 |
| DEMO | N | 0.267 | 0.115 | 0.365 | 0.37 | 1.17 | 2.18 | 4.95 | 0.30 | 2.06 |
| DEMO | Ne | 0.0773 | 0.0365 | 0.0993 | 0.28 | 0.96 | 1.72 | 3.53 | 0.23 | 1.62 |
| DEMO | Ar | 0.0394 | 0.0177 | 0.0548 | 0.39 | 1.15 | 2.09 | 4.55 | 0.33 | 1.98 |

The last two columns are lower bounds proved from the enclosed states at 5 eV. ITER-A was not certified. Its large windows at `R=3` arise because the target is almost cold without impurity.

The fractions are model values. The Lengyel family overstates the impurity needed, by about 4.3 against SOLPS-4.3 for ITER (Moulton et al.) and by 5 to 10 against SOLPS-ITER for DEMO (Järvinen et al.). Nitrogen fractions above 1/7 are impossible as stated, since the ions would carry more charge than there are electrons. Ratios such as the window are less exposed to a constant error, but nothing here proves the error is constant.

### Reduced law against the full model

| `R` | Reduced law | Full model, lowest | Full model, highest |
|:--|:--|--:|--:|
| 1 | 0.261 | 0.26 | 0.39 |
| 1.25 | 0.932 | 0.54 | 0.77 |
| 1.5 | 1.746 | 0.83 | 1.25 |
| 2 | 3.798 | 1.45 | 2.40 |
| 3 | 9.608 | 2.89 | 5.56 |

The full model gains less from flux expansion than the reduced law says. A 5 eV target still receives conducted power, and the radiating layer has finite length. At `R=1` the same effects make the full window slightly wider.

### Can slow seeding reach the window?

| Case | Species | `f_hot/f_X`, `R=1` | `R=1.5` | `R=2` | Least `R` for access | Highest `q_X` for access at `R=1`, GW/m² |
|:--|:--|--:|--:|--:|--:|--:|
| ITER-A | N | 1.01 | 0.43 | 0.27 | 1.01 | 0.29 |
| ITER-A | Ne | 0.80 | 0.55 | 0.41 | 1.00 | 0.52 |
| ITER-A | Ar | 0.83 | 0.46 | 0.31 | 1.00 | 0.40 |
| ITER-B | N | 1.44 | 0.96 | 0.63 | 1.45 | 0.29 |
| ITER-B | Ne | 1.61 | 0.90 | 0.48 | 1.41 | 0.52 |
| ITER-B | Ar | 1.33 | 0.85 | 0.54 | 1.32 | 0.40 |
| SPARC | N | 1.82 | 1.21 | 0.78 | 1.72 | 0.47 |
| SPARC | Ne | 1.71 | 0.97 | 0.53 | 1.48 | 1.00 |
| SPARC | Ar | 1.67 | 1.08 | 0.67 | 1.58 | 0.64 |
| DEMO | N | 1.32 | 0.89 | 0.59 | 1.35 | 0.39 |
| DEMO | Ne | 1.59 | 0.89 | 0.47 | 1.40 | 0.61 |
| DEMO | Ar | 1.22 | 0.80 | 0.52 | 1.24 | 0.53 |

Where `f_hot/f_X` exceeds 1, a hot target stays attached beyond the X-point limit. When it finally detaches, no stable position in the leg is left. For ITER-B, SPARC and DEMO at `R=1`, exact enclosures prove that an attached state (80 eV for N and Ne, 60 eV for Ar) exists above `f_X` for all three species. If the attached branch is continuous, every seeding level in the window then also has an attached state (`window_is_bistable`). A least `R` of 1.00 means no expansion is needed.

A different order avoids the problem in one run. For ITER-B with nitrogen at `R=1`, detaching at 15% power and raising power and seeding together ends with the front 14.0 m from the target, inside the leg, at 91% of `f_X`.

Seeding ramps of 30 ms in the time-dependent model ("slow" is 60 ms, "fine grid" doubles the leg cells):

| Case | Species | `R` | `f_X` | `f_hot` | `f` when the front leaves the target | `f` when it passes the X-point | Time in the leg, ms |
|:--|:--|--:|--:|--:|--:|--:|--:|
| DEMO | Ar | 1 | 0.0548 | 0.067 | 0.0721 | 0.0733 | 0.54 |
| DEMO | Ar | 2 | 0.0548 | 0.0284 | 0.0315 | 0.0567 | 12.65 |
| ITER-B | N | 1 | 0.38 | 0.547 | 0.585 | 0.59 | 0.32 |
| ITER-B | N | 2 | 0.38 | 0.238 | 0.258 | 0.392 | 9.93 |
| ITER-B | N | 2 fine grid | 0.38 | 0.238 | 0.258 | 0.392 | 10.00 |
| ITER-B | N | 2 slow | 0.38 | 0.238 | 0.25 | 0.388 | 20.52 |
| ITER-B | Ne | 1 | 0.101 | 0.162 | 0.179 | 0.181 | 0.24 |
| ITER-B | Ne | 2 | 0.101 | 0.0479 | 0.0553 | 0.105 | 13.32 |
| SPARC | Ar | 1 | 0.0688 | 0.115 | 0.117 | 0.117 | 0.07 |
| SPARC | Ar | 2 | 0.0688 | 0.0463 | 0.0479 | did not finish | did not finish |
| SPARC | N | 1 | 0.454 | 0.825 | 0.839 | did not finish | did not finish |
| SPARC | N | 2 | 0.454 | 0.352 | 0.363 | did not finish | did not finish |

At `R=1` the front crosses the whole leg in under a millisecond. At `R=2` it moves with the ramp. Three SPARC runs hit the step limit before the front reached the X-point, so they give no crossing time.

### Power steps

Largest sustained power factor, starting at `f_X` with the seeding fixed, that keeps a steady state at or below 5 eV:

| Case | Species | Largest step, `R=1` | `R=1.5` | `R=2` | `R` for 2× | `R` for 3× | Density window `R=1` | `R=2` |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|
| ITER-A | N | 1.29 | 2.00 | 2.77 | 1.50 | 2.15 | 0.16 | 0.87 |
| ITER-A | Ne | 1.26 | 1.76 | 2.29 | 1.73 | 2.63 | 0.14 | 0.58 |
| ITER-A | Ar | 1.29 | 1.95 | 2.68 | 1.53 | 2.21 | 0.16 | 0.79 |
| ITER-B | N | 1.32 | 1.96 | 2.66 | 1.54 | 2.25 | 0.16 | 0.77 |
| ITER-B | Ne | 1.23 | 1.74 | 2.29 | 1.74 | 2.61 | 0.13 | 0.59 |
| ITER-B | Ar | 1.35 | 1.98 | 2.65 | 1.52 | 2.25 | 0.17 | 0.74 |
| SPARC | N | 1.29 | 1.96 | 2.69 | 1.54 | 2.22 | 0.15 | 0.80 |
| SPARC | Ne | 1.22 | 1.69 | 2.18 | 1.82 | 2.79 | 0.12 | 0.53 |
| SPARC | Ar | 1.28 | 1.93 | 2.61 | 1.56 | 2.27 | 0.15 | 0.73 |
| DEMO | N | 1.33 | 1.96 | 2.64 | 1.54 | 2.27 | 0.16 | 0.75 |
| DEMO | Ne | 1.23 | 1.77 | 2.33 | 1.71 | 2.56 | 0.13 | 0.61 |
| DEMO | Ar | 1.36 | 1.97 | 2.62 | 1.53 | 2.28 | 0.18 | 0.72 |

The exact checks confirm for ITER-B, SPARC and DEMO and all three species: a 5 eV state at 2× needs more than `f_X` at `R=1` and less at `R=2`; at 3× it needs more at `R=2` and less at `R=3`. The reduced law puts the thresholds between 1.45 and 1.5 for 2× and between 2 and 2.01 for 3×. The full model needs more.

Time-dependent steps for ITER-B with nitrogen, starting 85% of the way to `f_X` on a log scale, with re-ionisation of an assumed 1e21 neutrals per m³ at 30 eV each:

| `R` | Step | Factor | Steady limit | Target back above 5 eV | Time, ms | Front after 12 ms, m | Steady prediction, m |
|:--|:--|--:|--:|--:|--:|--:|--:|
| 1 | 0.93 of limit | 1.17 | 1.26 | no |  | 5.76 | 6.17 |
| 1 | 1.07 of limit | 1.34 | 1.26 | yes | 2.36 |  |  |
| 1 | 2x | 2.00 | 1.26 | yes | 0.74 |  |  |
| 1 | 3x | 3.00 | 1.26 | yes | 0.44 |  |  |
| 2 | 0.93 of limit | 2.11 | 2.27 | no |  | 1.01 | 1.17 |
| 2 | 1.07 of limit | 2.43 | 2.27 | yes | 1.10 |  |  |
| 2 | 2x | 2.00 | 2.27 | no |  | 1.79 | 2.03 |
| 2 | 3x | 3.00 | 2.27 | yes | 0.66 |  |  |
| 2 | 3x coarse grid | 3.00 | 2.27 | yes | 0.66 |  |  |

Below the steady limit the front settles in the leg. Above it, the target reheats in 0.4 to 2.4 ms. A step that ends sooner than that is absorbed by the plasma and neutrals. A longer one needs active control. Doubling the grid changed the 3× time by less than 1%. This is a square step in power, not a model of an ELM, which also carries particles and hot electrons the fluid equations miss.

### Two species

Full model, ITER-B:

| Pair | Share of second species | Window `R=1` | Pure pair, `R=1` | Window `R=2` | Pure pair, `R=2` |
|:--|:--|--:|--:|--:|--:|
| N+Ne | 0.25 | 0.34 | 0.36 / 0.28 | 2.12 | 2.27 / 1.65 |
| N+Ne | 0.5 | 0.32 | 0.36 / 0.28 | 1.98 | 2.27 / 1.65 |
| N+Ne | 0.75 | 0.30 | 0.36 / 0.28 | 1.83 | 2.27 / 1.65 |
| N+Ar | 0.25 | 0.37 | 0.36 / 0.38 | 2.24 | 2.27 / 2.16 |
| N+Ar | 0.5 | 0.37 | 0.36 / 0.38 | 2.21 | 2.27 / 2.16 |
| N+Ar | 0.75 | 0.38 | 0.36 / 0.38 | 2.19 | 2.27 / 2.16 |
| Ne+Ar | 0.25 | 0.31 | 0.28 / 0.38 | 1.79 | 1.65 / 2.16 |
| Ne+Ar | 0.5 | 0.33 | 0.28 / 0.38 | 1.91 | 1.65 / 2.16 |
| Ne+Ar | 0.75 | 0.36 | 0.28 / 0.38 | 2.04 | 1.65 / 2.16 |

Radiating capacity is linear in the composition. A blend's window ratio therefore lies between the pure ones (`blend_window_between`), and its `Z_eff` cost per unit of capacity cannot beat the cheaper species (`blend_cost_ge_best`). These theorems assume fixed composition and the reduced model. The full model agrees: every blend in the table lies between its parents to the digits shown, and the seeding needed at 5 eV departs from linear blending by at most 0.6%. A blend can still help with a second independent constraint, such as a separate limit on core radiation, which is outside this model.

### Core impurity ceiling

With enrichment `e` (divertor over core concentration), the rise in `Z_eff` is `f Z (Z-1)/e`. Keeping it below 0.6 requires `e >= f Z (Z-1)/0.6`. The table divides the model `f` by 4.3 (ITER, SPARC) or 5 (DEMO). The scaling column is the regression of Kallenbach et al. (2024) at an assumed 10 Pa divertor pressure, quoted as good to a factor of two.

| Case | Species | Needed `e`, `R=1` | `R=2` | `R=3` | Scaling `e` | Rise in `Z_eff` with scaling `e`, `R=1` | `R=2` | `R=3` |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|
| ITER-A | N | 1.08 | 0.32 | 0.08 | 4.20 | 0.15 | 0.05 | 0.01 |
| ITER-A | Ne | 0.62 | 0.25 | 0.08 | 0.36 | 1.05 | 0.42 | 0.13 |
| ITER-A | Ar | 1.19 | 0.39 | 0.11 | 1.64 | 0.44 | 0.14 | 0.04 |
| ITER-B | N | 4.54 | 1.89 | 1.00 | 4.20 | 0.65 | 0.27 | 0.14 |
| ITER-B | Ne | 2.75 | 1.33 | 0.81 | 0.36 | 4.63 | 2.23 | 1.36 |
| ITER-B | Ar | 4.94 | 2.17 | 1.19 | 1.64 | 1.81 | 0.79 | 0.44 |
| SPARC | N | 5.50 | 2.17 | 1.13 | 4.20 | 0.79 | 0.31 | 0.16 |
| SPARC | Ne | 3.24 | 1.67 | 1.05 | 0.36 | 5.45 | 2.81 | 1.77 |
| SPARC | Ar | 6.14 | 2.59 | 1.42 | 1.64 | 2.25 | 0.95 | 0.52 |
| DEMO | N | 3.74 | 1.61 | 0.86 | 4.20 | 0.53 | 0.23 | 0.12 |
| DEMO | Ne | 2.32 | 1.10 | 0.66 | 0.36 | 3.90 | 1.85 | 1.11 |
| DEMO | Ar | 4.02 | 1.81 | 1.01 | 1.64 | 1.47 | 0.66 | 0.37 |

Nitrogen stays within the budget at `R=2` in every case. Argon needs an `R` between 2 and 3 for ITER-B, SPARC and DEMO. Neon fails up to `R=3` in those cases. At the regression's factor of two, argon could pass at `R=2` and neon still fails for ITER-B and SPARC up to `R=3`, but would pass for DEMO at `R=3`.

### Sensitivity, ITER-B

| Change | Species | Window `R=1` | Window `R=2` | `f_hot/f_X`, `R=1` | `f_hot/f_X`, `R=2` |
|:--|:--|--:|--:|--:|--:|
| none | N | 0.36 | 2.27 | 1.44 | 0.63 |
| none | Ne | 0.28 | 1.65 | 1.61 | 0.48 |
| none | Ar | 0.38 | 2.16 | 1.33 | 0.54 |
| Ld/L 0.1 | N | 0.16 | 1.68 | 1.73 | 0.82 |
| Ld/L 0.1 | Ne | 0.11 | 1.02 | 1.84 | 0.63 |
| Ld/L 0.1 | Ar | 0.17 | 1.53 | 1.62 | 0.72 |
| Ld/L 0.4 | N | 0.93 | 3.74 | 0.98 | 0.38 |
| Ld/L 0.4 | Ne | 0.77 | 3.06 | 1.17 | 0.29 |
| Ld/L 0.4 | Ar | 0.97 | 3.67 | 0.89 | 0.33 |
| flux limit 0.2 | N | 0.53 | 3.20 | 0.85 | 0.32 |
| flux limit 0.2 | Ne | 0.35 | 2.51 | 1.13 | 0.30 |
| flux limit 0.2 | Ar | 0.54 | 2.99 | 0.85 | 0.30 |
| kappa0 1500 | N | 0.37 | 2.22 | 1.16 | 0.47 |
| kappa0 1500 | Ne | 0.29 | 1.81 | 1.32 | 0.38 |
| kappa0 1500 | Ar | 0.40 | 2.14 | 1.06 | 0.41 |
| kappa0 2600 | N | 0.36 | 2.28 | 1.50 | 0.66 |
| kappa0 2600 | Ne | 0.28 | 1.62 | 1.66 | 0.51 |
| kappa0 2600 | Ar | 0.38 | 2.15 | 1.39 | 0.57 |
| n_u x1.5 | N | 0.37 | 2.50 | 1.10 | 0.36 |
| n_u x1.5 | Ne | 0.30 | 1.89 | 1.01 | 0.39 |
| n_u x1.5 | Ar | 0.41 | 2.41 | 0.98 | 0.32 |
| ne tau 1e17 | N | 0.37 | 2.36 | 1.50 | 0.69 |
| ne tau 1e17 | Ne | 0.27 | 1.91 | 2.03 | 0.56 |
| ne tau 1e17 | Ar | 0.41 | 2.20 | 1.28 | 0.55 |
| ne tau 2e16 | N | 0.34 | 2.12 | 1.41 | 0.56 |
| ne tau 2e16 | Ne | 0.30 | 1.38 | 1.22 | 0.45 |
| ne tau 2e16 | Ar | 0.34 | 2.05 | 1.43 | 0.53 |
| upstream impurity 0.25 | N | 3.19 | 10.64 | 0.68 | 0.23 |
| upstream impurity 0.25 | Ne | 3.02 | 8.45 | 0.83 | 0.17 |
| upstream impurity 0.25 | Ar | 3.20 | 10.12 | 0.64 | 0.20 |
| upstream impurity 0.5 | N | 1.31 | 5.06 | 1.05 | 0.40 |
| upstream impurity 0.5 | Ne | 1.19 | 3.91 | 1.23 | 0.29 |
| upstream impurity 0.5 | Ar | 1.33 | 4.82 | 0.97 | 0.34 |

The biggest uncertainty is how much the impurity radiates above the X-point. If it radiates half as strongly there, the window at `R=1` more than triples. This matters more than any choice of species. The ordering in `R` survives every change tested.

## Why the limit is where it is

1. Why is there a window? The fraction needed to hold the front rises as it climbs the leg, so each seeding level has its own position.
2. Why does it end at the X-point? Above it the field stops rising, and power now enters along the line. The higher the front, the less power it must remove, so it runs away.
3. Why is it narrow without flux expansion? Only the leg length helps, and it enters through the power 4/7. For a leg a quarter of the main length that gives 26%.
4. Why does flux expansion work so well? The needed fraction goes as the square of the heat flux at the front, and that flux falls in proportion to the field.
5. Why does it give less than `R²`? The target layer still takes power at 5 eV, and the front is not thin.
6. Why can seeding skip the window? A hot target takes its power by convection through a plasma too hot to radiate well. More impurity is needed to leave that state than to hold the front at the X-point.
7. Why does blending not help? At fixed pressure the radiated power is a linear sum over species.

What remains is energy conservation, classical electron conduction and measured cooling rates. The weakest link is the assumption about impurity above the X-point.

## What the exact check does

For each 5 eV or attached state, the unknowns are `f` and `T_u`. The verifier marches the equations from both ends with intervals whose endpoints are multiples of `2^-160`, rounded outward, and checks that two mismatches change sign across opposite sides of a box. By the Poincaré-Miranda theorem a steady state lies inside. For the X-point states one unknown can be eliminated and the intermediate value theorem suffices. The half-widths in `f` are about 0.8% for X-point states, 2 to 3% for 5 eV states and 7 to 9% for attached states. The method proves existence. It does not prove uniqueness, stability or that no other state lies outside the box. The 26 tampered inputs include wrong species, device, geometry, power, target temperature and solution values, malformed numbers, missing and repeated entries, and inflated claims. All are refused, each for the expected reason.

The Poincaré-Miranda and comparison arguments are on paper, in the code comments. Lean covers only the reduced model.

## What the model leaves out

- Cross-field transport, drifts, in-out asymmetry and target tilt. These are what SOLPS-ITER adds, and the 4.3 to 10 discrepancy above shows they matter.
- Self-consistent neutrals. Losses near the target come from the fits of Body et al. to scans of the one-dimensional Kallenbach model, covering 2 to 50 eV at the target and impurity fractions up to 4%. The attached states at 60 and 80 eV, target temperatures below 2 eV and most of the uncalibrated fractions here lie outside that range.
- Impurity transport. The fraction is constant along the line, and `n_e tau` is a constant.
- The confined plasma. A front passing the X-point is a proxy for collapse. Experiments hold stable X-point radiators, and Stroth et al. (2022) explain them with neutrals and core power that are absent here. The real limit could be higher.
- Kinetic electrons, apart from the flux-limiter test.

## What would refute it

- A SOLPS-ITER scan where the seeding window at `R=2` is less than twice that at `R=1`, for a fixed leg.
- A slow seeding ramp at `R` near 1 and above 1 GW/m² in which the front stops part way up the leg.
- A fixed-seeding, sustained 2× power step at `R=1` that leaves the target below 5 eV.
- A blend of two species with a wider window than both parents at the same power and density.

## Sources

- B. Lipschultz, F. Parra, I. Hutchinson, Nucl. Fusion 56, 056007 (2016). Window law and front stability.
- C. Cowley et al., Nucl. Fusion 62, 086046 (2022). Field-gradient effects, jumps and hysteresis.
- T. Body, A. Kallenbach, T. Eich, arXiv:2504.05486 (2025). Target-layer fits, `k0`.
- A. A. Mavrin, J. Fusion Energ. 36, 161 (2017). Cooling-rate fits.
- D. Moulton et al., UKAEA-CCFE-PR(20)99 (2021). ITER comparison with SOLPS-4.3.
- A. Kuang et al., J. Plasma Phys. 86, 865860505 (2020). SPARC divertor.
- A. Järvinen et al., arXiv:2209.07830 (2022). DEMO parameters and Lengyel comparison.
- A. Kallenbach et al., Nucl. Fusion 64, 056003 (2024). Enrichment regression, taken from its published implementation in the TORAX code because the paper itself could not be opened.
- U. Stroth et al., Nucl. Fusion 62, 076008 (2022). X-point radiator and MARFE threshold.
- S. Henderson et al. (2024) and M. Khan et al., UKAEA-STEP-PR(26)01. Reattachment times.
