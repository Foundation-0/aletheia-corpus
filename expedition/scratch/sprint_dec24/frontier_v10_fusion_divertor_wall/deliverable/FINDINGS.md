# Findings: how wide is the safe detachment window?

**PARTIAL.** Flux expansion widens the window a lot in this one-dimensional model. Mixing species does not. Nothing was compared with experiment. The window law itself is known (Lipschultz et al. 2016).

`R = B_X/B_t`. Window `= f_X/f_lo - 1`: `f_lo` is the least impurity fraction with a target at or below 5 eV, `f_X` puts the front at the X-point.

- Reduced law: `f_X/f_t = R^2 [1 + (Ld/Lm)(1 + 1/R)]^(4/7)`
- Largest power step at fixed seeding: `m^(10/7) = f_X/f_t`. Core ceiling: `e >= f Z (Z-1) / dZeff`

| Case, best species for the `R=2` window | Window `R=1` | Window `R=2` | Proved at least | Largest step `R=1` | Largest step `R=2` |
|:--|--:|--:|--:|--:|--:|
| ITER-like, 1 GW/m², N | 0.36 | 2.27 | 0.29, 2.14 | 1.32× | 2.66× |
| SPARC-like, 2 GW/m², N | 0.34 | 2.40 | 0.27, 2.26 | 1.29× | 2.69× |
| DEMO-like, 1.2 GW/m², N | 0.37 | 2.18 | 0.30, 2.06 | 1.33× | 2.64× |

- **Flux expansion falls short of the reduced law.** At `R=2` the law gives 3.80. The full model gives 1.45 to 2.40.
- **Power steps.** For N, Ne and Ar in these three cases, a sustained 2× step is lost at `R=1` and fits at `R=2`. A 3× step is lost at `R=2` and fits at `R=3`. In the ITER-like N runs that lose detachment, the target reheats in 0.4 to 2.4 ms, so longer steps need active control.
- **Seeding order matters.** At `R=1` a hot target stays attached beyond `f_X`, so slow seeding can skip the window. Avoiding this takes `R` of 1.24 to 1.72. A flux limiter of 0.2 removes the effect for N and Ar.
- **Two species.** Blends lie between their parents, in both window and `Z_eff` cost.
- **Core limit.** For a `Z_eff` rise of 0.6, N fits at `R=2`, Ar needs `R` between 2 and 3, and Ne fails up to `R=3`, using a regression good to a factor of two.
- **Largest uncertainty.** If impurities radiate half as strongly above the X-point, the `R=1` window more than triples.

Checks: 72 steady states enclosed, 97 claims proved, 26 of 26 tampered inputs refused, 19 Lean theorems about the reduced model.

**Would refute it:** a SOLPS-ITER scan with less than twice the seeding window at `R=2`, a sustained 2× step survived at `R=1` with fixed seeding, or a blend with a wider window than both parents.
