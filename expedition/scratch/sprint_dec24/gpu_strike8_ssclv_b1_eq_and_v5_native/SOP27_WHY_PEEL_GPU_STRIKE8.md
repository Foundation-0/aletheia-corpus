# Recursive why-peel: five findings, label-stripped

Sieve applied to every layer below. T1 label strip: remove project, model and stage names, keep only mathematical and hardware operators. T2 mechanism test: is the named mechanism load-bearing or coincidental, and what ablation separates them. T3 measurement test: could timer, warmup, sampling or power-meter artifacts manufacture the effect. T4 bedrock test: what unverified assumption does the claim rest on.

## Finding 1: batch-1 two-graph dispatch passes, batch-64 fails, batch-2048 passes

- T1: adaptive cost is roughly (easy fraction) x 2 passes + (hard fraction) x 4 passes + one host sync per block; fixed cost is 4 passes + one launch. The ratio rises when compute dominates the fixed per-block overhead.
- T2: at batch 1 the first dispatcher scored 1.242-1.245, below the 1.25 floor; the follow-up scored 1.256-1.259 after removing device-side copies and reading the chosen graph's output directly.

  The threshold crossing came from host-side staging removal, not from the exit rule. At batch 64 the grid underfills the streaming multiprocessors while per-block host sync stays constant, so the ratio falls to about 1.20; at batch 2,048 compute dominates and the half-block early exit yields 1.317-1.319.
- T3: board power excludes the CPU cost of polling, and one seed pair showed the adaptive run drawing more watts (79.98 W vs 66.19 W) while winning on time. The efficiency win is a time win; the meter never saw the host cost.
- T4: the pass margin is 1.256 against a 1.25 floor on one uncontrolled laptop board whose thermal state and power limits drift between rounds. Bedrock assumption: these ratios transfer to other boards. Unverified.

## Finding 2: exact recovery but 0.8950x speed against a 1.12x target

- T1: one cycle costs 179.6 ms (draft 123.08, verify 54.65, restore+commit 1.88) and commits 3.124 tokens, so 57.5 ms/token against 51.4 ms/token fixed. Draft alone is 69% of the cycle.
- T2: the draft runs three passes over shared layers plus projected writes into a temporary fourth-pass history; that transfer costs time even though the readout bypasses pass four. Verification restores the missing passes.

  The wall is serial single-token adapter math (94.4 MB per pass, 44.0 MB in the tail) and state updates that must keep scalar reduction order; batched adapters changed 1,611,108 of 51,814,400 outputs in a random-input test, so naive batching breaks bit-exactness.
- T3: phase timers are per-cycle means and the short remainder runs on the fixed graph; no timer artifact found. The gap is structural: 3.91 committed tokens per cycle were needed at measured cost, 3.124 were achieved.
- T4: to clear 1.15x at the same acceptance the cycle must fall to 139.6 ms or less (remove at least 40 ms, 22%), or acceptance must reach 3.91 committed per cycle at current cost.

  A chunk-parallel draft and verify (WY recurrent scan plus batched adapters with preserved reduction order) must cut draft cost from 123.08 ms to 83 ms or less while keeping 384/384 tokens and 72/72 cache hashes. Unverified until built.

## Finding 3: program-task dominance does not transfer to text

- T1: on the chain program task the adaptive arm solved 1,024/1,024 hard items against 47-53/1,024 for the shallow control. On held-out text, adaptive PPL was 354.99-379.97 against 344.16-365.88 shallow, exiting early on only 1,799-1,943 of 4,096 examples at 0.93-0.95x speed.
- T2: the program task has real serial dependency (a four-instruction chain needs four steps); next-token prediction from eight previous subwords is mostly shallow statistics, so extra passes buy little probability mass.

  The equilibrium training objective (5% state retention plus a motion penalty where parents have settled) optimizes stability, not next-token likelihood; the objectives diverge exactly where the evaluation metric lives.
- T3: PPL was computed on supplied histories with identical training counts per arm; no sampling artifact found. The exit threshold (validation median pass-1-to-2 change) misfires out of domain, exiting on under half of test examples.
- T4: bedrock assumption: one halting threshold transfers across domains. Falsified here. Open: whether the cause is the training objective, the threshold calibration, or the shared-update width of 512.

## Finding 4: better teacher agreement, worse perplexity

- T1: the v5 fit won KL in 8/8 windows (0.02940 vs 0.04483) and Top-1 (90.53% vs 88.38%) while raw PPL rose from 28.4251 to 28.8245 and fitted PPL from 27.4504 to 27.5743; PPL won only 2/8 windows.
- T2: the fit rescales weight columns by a power of channel magnitude and divides the signs by the same factor, leaving the multiply count unchanged. It sharpens the head of the distribution toward the teacher but redistributes tail mass.

  Log-loss is dominated by low-probability tokens: moving one token from p=0.001 to p=0.0005 costs about 0.69 nats, which can outweigh many small head gains. Top-1 and KL can improve while mean log-loss worsens.
- T3: per-arm temperature fitting absorbs global scale but not token-level tail error; the teacher's own PPL matched an independent double-precision check within 0.000011, so the rise is not a scoring bug.
- T4: bedrock assumption: teacher agreement proxies data likelihood. This result falsifies that proxy at four-bit precision; which tail tokens drive the rise is unmeasured.

## Finding 5: lowest decision KL but one fewer discrete match

- T1: v5 KL 0.02390 against 0.02657 and 0.03567; discrete matches 122 against 123 and 123; correct answers 118 against 119 and 119; the teacher itself solved 122.
- T2: one item in 128 is 0.78 percentage points; binomial noise on 128 binary trials is about 4.4 points, so a one-item gap carries no statistical weight.

  Discrete choices flip only at margin zero, so small probability improvements (which KL rewards everywhere) can flip a near-zero-margin item either way.
- T3: all 34 layers are bidirectional and changing later input changed the first hidden vector in every model, so the template is genuinely sensitive. Independent recompute reproduced every published count and KL exactly (KL taken as divergence of the teacher from the arm).
- T4: bedrock assumption: the flip is a boundary artifact. Unverified without the margin histogram; a large teacher margin on the flipped item would kill that explanation.

## Top 3 next-wave experiments

1. Margin histogram on the 128 decision pairs: record teacher and arm margins per item and test whether the single disagreement sits within 0.05 of zero for every arm. Falsifiable: a large teacher margin on the flipped item kills the boundary-artifact explanation.
2. Order-preserving chunk-parallel draft and verify: implement the WY recurrent scan and batched adapters with fixed reduction order. Success criterion: cycle at or below 139.6 ms at three proposals with 384/384 tokens and 72/72 cache hashes retained, clearing 1.15x. Falsifiable in one build.
3. Objective ablation on text: retrain the equilibrium arm without the motion penalty and re-calibrate the exit threshold on text validation. Success criterion: adaptive PPL at or below the shallow control on the same 4,096 histories at 1.0x speed or better. If it still trails, capacity (width 512) is the binding constraint, not the objective.
