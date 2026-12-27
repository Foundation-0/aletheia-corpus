VERDICT: PARTIAL

# What eight coils buy

Eight coils of two shapes sustain a quasi-axisymmetric vacuum field. They shorten the paths the windings follow by 29 to 32% against the two original 16-coil designs. At the same current per turn they need **37 to 41% more conductor**. Each winding has to carry about twice the ampere-turns.

| Original field | Edge RMS error | Real harmonics / mean | Path length / R₀ | Peak load at 5 m, 5.3 T | Alphas lost in 10 ms |
|---|---:|---:|---:|---:|---:|
| Eight coils | 0.2353% | 0.3335% | 63.31 | 175 MN/m | 34/216 |
| Sixteen, cap 3 | 0.3001% | 0.4253% | 92.59 | 76 MN/m | 37/216 |
| Sixteen, cap 5 | 0.2466% | 0.3494% | 89.73 | 71 MN/m | 35/216 |

The original error divides the root mean square of the field variation that breaks symmetry by the root mean square field. Summing each real Fourier amplitude once gives the next column. Counting both signs in the complex spectrum gives 0.2358% for eight coils.

All seven designs passed the four sampled surface checks over 200 turns. The volume added per unit flux fell at each step. Those samples cannot exclude islands or local reversals between them. The eight-coil transform fell from 0.42487 to 0.41998.

The eight-coil packs have 31 mm left between them at 100 A/mm² before supports and insulation outside the pack. At 80 A/mm² they overlap by 23 mm. The loads include a local estimate of the winding's own field. A mechanical design remains open.

## What the particles saw

The eight-coil field lost 26 alphas in the first 100 microseconds. At 10 ms the three loss fractions span 15.7% to 17.1%. These paired launches give no clear evidence of excess loss from eight coils. They also give no reason to treat a small symmetry error as a guarantee of confinement.

At one quarter of the edge toroidal flux, the estimated effective ripple to the three-halves power was 3.0, 5.1 and 4.7 times 10⁻⁷ in table order. The orbit test counted crossings of the chosen plasma edge. It excludes collisions, electric fields and finite pressure.

## Which comparisons held up

With 240 CPU seconds per continuation and three times the original weight on symmetry, both 16-coil designs beat eight on edge error. Twelve coils reached 0.0721%, with 78.59 radii of winding path and a peak load of 99 MN/m. All three coil counts missed the nominal 0.100 spacing. These are tradeoffs under soft penalties.

Fitting the axis with almost constant second-order field strength gave 0.487% at the edge. Matching the axis did not preserve its symmetry at finite radius. This trial supplies no geometric impossibility proof.

The torsion bound applies after subtracting the turns of the Frenet normal. A smooth axis with eight such turns violates the unshifted bound. The proposed positive weak-shaping limit holds for the magnitude of the transform. Reversing the vertical harmonic reverses its sign.

Novelty stays at **N0**. The public QUASR index contains 27,229 two-period entries with eight coils and quasi-axisymmetry. Two independently traced examples have magnetic hills. The index cannot rank the full collection on force, clearance and confinement together.

[Measurements and sources](R2_METHODS.md) · [Proofs and counterexample](R2_THEORY.md) · [Numerical differences](r2_discrepancies.csv) · [Reproduction](README.md)
