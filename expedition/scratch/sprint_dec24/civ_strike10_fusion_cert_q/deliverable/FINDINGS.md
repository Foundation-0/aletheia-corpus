# FusionCert-Q findings

A voltage limit reverses the prediction for a `1/25` m vertical displacement with zero currents in this continuous-time tokamak model. The unlimited controller keeps the plasma at least `973/10000` m inside half the clearance. Clipping the drive to `3/2` m/s in magnitude leads to first wall contact in `(927/1000, 117/125]` s.

## Where recovery fails

Each safe endpoint covers every nonnegative starting displacement through that value. The other endpoint is one proved failure. The width divides their difference by the failure displacement. The last column gives the fractional increase from that failure to the upgraded guarantee of `21/400` m.

| Fixed case | Safe (m) | Failure (m) | Relative width | Increase |
| --- | --- | --- | --- | --- |
| Adverse | 263/10000 | 33/1250 | 1/264 | 87/88 |
| Nominal | 69/2000 | 347/10000 | 2/347 | 178/347 |
| Favorable | 247/5000 | 249/5000 | 2/249 | 9/166 |

Across the uncertainty box, the baseline invariant set covers starts through `327/25000` m in magnitude. The adverse failure bounds the largest radius the baseline can guarantee for the whole box. The upgraded radius therefore improves the uniform guarantee by at least `87/88`. The favorable comparison alone gives no basis for a 40% claim at every plant.

The upgrade recovers the original disturbance with `1/80` m of starting margin. It enters the capture set by `9/32` s and hands control back by `8` s. Its peak bound leaves `1/200` m before contact.

## Audit results

The original checker had empty digest and statement tables. Two referenced proofs were missing. The generator omitted the disturbance contribution to the change in requested drive. Correcting it and tracking the change over each step closed the adverse proof.

The proposed favorable safe start of `31/625` m crosses the negative escape bound. The regression test replays that failure. The checker also binds each interval's duration, since a shortened step can still reach a valid terminal set.

All six regenerated certificates agree. All 169 mutations failed as expected in each of the pinned and unpinned runs, with zero false accepts and zero crashes. Three interpreter modes produced identical verification reports.

The proof ends at modelled contact. It does not estimate damage, halo currents or the response of a free-boundary plasma.
