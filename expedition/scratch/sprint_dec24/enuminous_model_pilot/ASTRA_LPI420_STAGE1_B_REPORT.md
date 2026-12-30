# VERDICT: KILLED_STAGE1

**Hardware rejection before training.** This verdict applies to the attempt. Treatment efficacy remains untested.
At 2026-12-29 03:58:04 UTC the exact guarded command saw one NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB).
[The frozen runner](pilot_stage1.py#L339) requires one device whose name contains `4060`. It exited 1 with `ValueError: requires a single visible 4060` before directory creation or optimization.

## Execution and integrity

- Guarded wall time 4.312 s. Stage elapsed time and peak reserved VRAM are unavailable. No resource pass inferred.
- GPU before and after, 2 MiB used and 0% utilization. No compute processes remained. Fresh-process `torch.cuda.memory_allocated()` returned 0 bytes.
- All 30 [manifest](SHA256SUMS) checks passed. SHA-256 of [config](stage1.json) followed by [runner](pilot_stage1.py) raw bytes was `bb77a8976789300b5d2c47c7be4912b70eedf2d250382dfc984e90857c24b16b`.
- CPU dry run matched [the pinned receipt](checks/normal.json) byte for byte. All three initial forwards differed, gradients were finite, and weights and batch orders matched at initialization.
- The 8,192 WikiText rows and 256 rows per study passed the cross-partition 64-byte overlap check. No trained-state finiteness test was possible.
- `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1` was absent before and after. No output override exists. Each arm completed 0 of 1,024 steps.
- `WEIGHTS=0` created in expedition. All 1,344 pre-existing matching paths retained their sizes, mtimes and inodes.

## Held-out NLL in nats per byte

No rows were scored. Dashes mean unmeasured. Each Δ is control minus treatment. Each lower bound uses sorted paired row-bootstrap means at zero-based index 49 of 2,000.

| Study | Scored | Treatment (1,0) | Plain (0,0) | Stale placebo (0,1) | Δ plain | [49] plain | Δ stale | [49] stale | gⱼ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| GSM8K | 0/256 | — | — | — | — | — | — | — | — |
| ARC-C | 0/256 | — | — | — | — | — | — | — | — |
| C4 en | 0/256 | — | — | — | — | — | — | — | — |

Macro ΔNLL (mean of the three smaller paired gains) is undefined. No `decision.json` exists.
Offline CPU [Zoo replay](zoo_replay.py) `--measured` exited 1 at missing `freeze.json`. No CAT pairs, TURTLE score, positives, vetoes, label or lineage verdict were produced.
There are no frozen checkpoints or recorded row NLLs for cold reload. Maximum absolute difference is undefined.
The [promotion rules](ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md) still require macro ≥0.005, all six gains and bounds >0, TURTLE ≥0.18, ≥3 applicable positives, zero vetoes, `supported`, `accepted`, ≤6.5 GiB, <1,140 s, finite state and zero overlap.

## SOP-25 / SOP-27 mechanism check

Exploratory CPU check on the first shuffled WikiText batch only, seed 420, before any updates. Hold block 1 head 1 queries and keys fixed. For successor j at lag ℓ and unaffected key t, the change in log attention odds relative to plain is

$$\log\frac{a^{u,v}_{t,j}/a^{u,v}_{t,t}}{a^{0,0}_{t,j}/a^{0,0}_{t,t}}=4(u r_{t,\ell}+v r_{t-1,\ell})^4,\qquad j=t-\ell+1.$$

For t from 24 through 127 all four lags exist in both routes. Across 1,664 queries, 529 of 6,656 successor slots contained the next target byte.

| Mean attention mass per query | Treatment | Plain | Stale |
|---|---:|---:|---:|
| All four successor slots | 0.099776576 | 0.063499400 | 0.100907804 |
| Only slots matching the next byte | 0.009139942 | 0.005023159 | 0.008099290 |

Both priors concentrated attention. Treatment put slightly more mass on matching slots than stale despite lower total successor mass.
Of the extra successor mass over plain, 88.65% landed on nonmatching bytes. Values and downstream layers can still use those bytes. This probe cannot predict the sign of trained ΔNLL.

**Next step.** Run unchanged B on one eligible RTX 4060 with a fresh output path. No Stage 2 or HF release. If only the 3080 is available, a hardware change requires a separate preregistration.
Keep LPI-420 alive. Prioritize A's Qwen2.5-1.5B-Instruct RSI readout search if B remains blocked. A tests selective utility independently. C's SphereMap LUT4 × Rotation still needs its own rounding, parity and throughput tests.
