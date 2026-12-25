# LPI-345 / LPI-347 · Stage-1 E1 ridge and E3 signed-view receipt

**KILL.** CPU-only PyTorch 2.12.1+cpu, zero GPU and zero Claude. Pinned V3.3 operators ran on synthetic rank-16 H64 fixtures with native E8 PC-WSC encoding and independently sampled held-out replay.
**Exact Q 3201/3201.** Ridges 5/7 and 5/3, gap 20/21, matched 1. At fixed a=1 the excesses are 1/48 and 1/32. Uniform sign-blind lower bound 25/1152.
**E3.** Five views give 2 clipped, 8/5 pooled, 0 first. Reversal keeps the pooled optimum at 8/5. Absolute-error fiber floors are 2/5 for the signed target, 2 for the first view and 1/2 for a separate four-view pooled collision.
**Counterexample.** Seed 101 anti-aligned scalar B/A risks 0.0090866661010600546 versus 0.0090255205670030005 magnitude-only, excess 6.1145534057054085e-05. Spectral B/A also loses. Held-out signal/error correlations across anti/mixed range from -0.13432 to -0.07492.
**Controls.** The ratio arms lose to the best proxy 12/12 times in anti/mixed. Scrambling still beats the best fixed arm 12/12 times and the best proxy 1/12 times. Aligned ratios equal their magnitude counterparts. E1 view re-indexing and mode sign gauge leave risk unchanged. E3 re-indexing keeps pooled risk and moves first-view risk from 0 to 4 within 1e-12.

Held-out output MSE. Pairs list scalar / spectral. Full baselines, diagonal moments and paired bounds are in [STAGE1_VERDICT.json](STAGE1_VERDICT.json).

| Seed | Pole | Best fixed | Best proxy | B/A | Scrambled B/A | Permutation Δmax |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 101 | Aligned | 0.009696268 | 0.008972214 | 0.008982436 / 0.008972214 | 0.009026656 / 0.009015669 | 0 |
| 101 | Anti | 0.009260378 | 0.009025521 | 0.009086666 / 0.009060443 | 0.009046378 / 0.009029007 | 0 |
| 101 | Mixed | 0.009478494 | 0.009040790 | 0.009073803 / 0.009062121 | 0.009073612 / 0.009059522 | 0 |
| 202 | Aligned | 0.010899272 | 0.010112715 | 0.010122670 / 0.010112715 | 0.010174995 / 0.010167495 | 0 |
| 202 | Anti | 0.010191281 | 0.009975391 | 0.010032983 / 0.009983394 | 0.009997510 / 0.009973172 | 0 |
| 202 | Mixed | 0.010633269 | 0.010139564 | 0.010178403 / 0.010147360 | 0.010177492 / 0.010168208 | 0 |
| 303 | Aligned | 0.010886666 | 0.010005522 | 0.010019127 / 0.010005522 | 0.010079695 / 0.010063603 | 0 |
| 303 | Anti | 0.009889446 | 0.009523562 | 0.009631220 / 0.009577956 | 0.009563310 / 0.009534990 | 0 |
| 303 | Mixed | 0.010348904 | 0.009724698 | 0.009775975 / 0.009756187 | 0.009775779 / 0.009764436 | 0 |

Parity passed across 3× `-I -B`, `-I -O -B` and `-I -B -W error`. Five exit codes 0 and empty stderr.
SHA-256 verifier `c4b123da9d00b84fe3ae318094e692812c7c15f8e0c5d8d222686c1980c85fda`, verdict `b7fe0d6d291d1e9330fe48c3cd1988df54119288e240bf05c60f5ccff85f3634`, parity stdout `e150d172e6648a2b21e76c1f720c40840a734d3f97112816b0361c492d519f24`.
**Moissanite-Labs/quant · HOLD.** Keep this as a CPU regression fixture for the WT-NREM entry point. Replacing damping with B/A fails the held-out proxy and sign-specificity gates. Downstream task loss was unmeasured.
