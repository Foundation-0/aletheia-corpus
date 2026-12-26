# LPI-239 Stage 3B guarded benchmark results, seed 23901

**Overall status `INVALID` (exit 2); scientific verdict `PARTIAL/FRAGILE` (incomplete experiment).** All 117 preflight checks passed, all 16 baseline pilot candidates completed, and rotating training began. Training terminated at the built-in `snapshot RAM cap` assertion before the 720-second protocol completed. There are zero scored G1-G6 entries, three initialization records, and zero wall or compute records. No architecture-level win or falsification can be established from the absent co-primary results.

## Reproducibility and execution

- Binary `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` SHA-256 `e1f7dd1b69b41e2054efb94ddf1241e87d9cad4c8b2a5dff89144e2067ba48b0`.
- Data `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json` SHA-256 `b1b7a5b0ca2d14a1758ba03d1573d1621f7b2f59054f65a5709c5bae10b4653c`.
- Raw receipt `STAGE3B_TIDEPOOL_RECEIPT_S23901.json` SHA-256 `7559d602ca5eab9ffc73778282a37d3e268a60f4c6a65465ecbfa23a591dc042` (15128 B).
- Frozen pilot `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_run_s23901/23901/pilot.json` SHA-256 `a189095cdcbe1a8b7345f5e4475de8c30a805e71167f1dfa8ba3435a73d10196`.
- Exact invoked command and guard:

```bash
python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
  --exec --min-mem-gib 12 --timeout-seconds 1320 -- \
  [REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool \
  --mode all --arm all --seed 23901 --threads auto \
  --data [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json \
  --out [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_run_s23901 \
  --receipt [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/STAGE3B_TIDEPOOL_RECEIPT_S23901.json
```

- Guard admitted the job. Child stdout was `all INVALID (117 checks)`, stderr was `snapshot RAM cap`, and guard returned child exit 2. The child returned before the 1320 s timeout.
- All 7 receipt-listed artifacts were independently SHA-256 verified. Three 394752 B initialization weight files, their three manifests and the pilot JSON are the complete surviving run artifacts.
- Raw data tuples train `[6799988, 524, 33059, 4096]`, val `[1199397, 93, 7282, 512]`, shared32 `0`. Provenance review remains unresolved, per the manifest.
- G1-G6 contract and pilot settings were preserved. The only source changes preceding execution were the preregistered `asin(eps)` perturbation tolerances documented in the Stage 3A report.

## Frozen pilot (60-second protocol)

Common thread count selected = **4**. Rates are the exact two-strip arithmetic-mean pilot values in `pilot.json`, expressed in input sites/s. BPB entries are from the primary raw receipt; Tidepool LR and beta2 are fixed by the pilot configuration.

| Arm | Selected LR multiplier | Selected beta2 | Candidate BPB | 4 threads | 6 threads | 8 threads |
|---|---:|---:|---:|---:|---:|---:|
| Tidepool | 1 | 0.94999999999999996 | fixed, unswept | 63697.993443613217 | 61315.726187146232 | 56060.078778181021 |
| Euclidean AR | 4 | 0.999 | 6.349276504181228 | 73892.250790558304 | 72994.593229974766 | 67493.957636946812 |
| Euclidean MDLM | 4 | 0.999 | 6.5707846184429508 | 72884.729481372677 | 72699.404392186188 | 70455.280604842192 |

All 16 baseline candidate scores (lowest BPB selects the winner, ties first):

| LR multiplier | beta2 | AR BPB | MDLM BPB |
|---:|---:|---:|---:|
| 0.5 | 0.94999999999999996 | 7.6842543035384452 | 7.8124818389363533 |
| 0.5 | 0.999 | 7.6822855918675597 | 7.811023948749086 |
| 1 | 0.94999999999999996 | 7.4596762797672316 | 7.6332190783052418 |
| 1 | 0.999 | 7.4540938932613576 | 7.6285740043021821 |
| 2 | 0.94999999999999996 | 7.043167763344818 | 7.2557527603238903 |
| 2 | 0.999 | 7.0315277727109233 | 7.2472440927060191 |
| 4 | 0.94999999999999996 | 6.3681008458943111 | 6.5839010677150691 |
| 4 | 0.999 | 6.349276504181228 **selected** | 6.5707846184429508 **selected** |

The pilot rates show that both Euclidean controls were faster on the selected common thread count. The LR sweep prefers the largest tested multiplier and `beta2=0.999` for both controls. These are pilot results from the held-out training subset. The primary validation panel metrics remain unavailable.

## Raw initialization checkpoint ledger

| Arm | Params | Update | Charged ns | Sites | FLOPs | Payload B | Weight SHA-256 |
|---|---:|---:|---:|---:|---:|---:|---|
| tidepool | 98688 | 0 | 0 | 0 | 0 | 394752 | `3c4fd385c0c6ce8ab831ffcc2a79a0068a412ddf59e1327ff87e1cb012b877a9` |
| ar | 98688 | 0 | 0 | 0 | 0 | 394752 | `180a60ccb1e87cad67be3edbca0efd665c6ae0d4d4bdd68d0e7fa4b4ad5afea9` |
| mdlm | 98688 | 0 | 0 | 0 | 0 | 394752 | `2924c857295f0d1215d71e7590951749f606a9863d95d53ff61f88fbc068bea7` |

All initial records have `period=0`, `phase=0`, `useful=0`, empty `metrics` objects and stream SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`. Their zero counts apply to initialization. The raw receipt contains no retained trained update counts.

## Co-primary head-to-head results and gate assessments

U = unavailable because the training routine stopped before it saved the co-primary checkpoints. Every arm has exactly 98,688 trainable parameters. Values in this table cannot be imputed from pilot or initialization results.

| Gate / required metric | Wall Tidepool | Wall AR | Wall MDLM | Compute Tidepool | Compute AR | Compute MDLM |
|---|---|---|---|---|---|---|---|
| G1 input sites/s | U | U | U | U | U | U |
| G1 completed updates | U | U | U | U | U | U |
| G1 charged seconds / complete FLOPs | U | U | U | U | U | U |
| G1 optimizer + reduction + repack / forward-backward | U | U | U | U | U | U |
| G2 conditional BPB / Laplace unigram BPB | U | U | U | U | U | U |
| G2 1/4/16/32-hole accuracies | U | U | U | U | U | U |
| G2 live distinct-2 / UTF-8 / unresolved slots | U | U | U | U | U | U |
| G2 diagnostic interventions lambda=0, mu=0, others | U | U | U | U | U | U |
| G3 layer/scan max/RMS and max/median vs 9.0001 | U | U | U | U | U | U |
| G3 centered max/median, effective rank, entropy, PR, Feng correlation | U | U | U | U | U | U |
| G4 native symmetric W4 G32 KL(FP32 || W4) | U | U | U | U | U | U |
| G4 W4 BPB increase, hole losses and live metrics | U | U | U | U | U | U |
| G4 ternary probe | U | U | U | U | U | U |
| G5 easy/hard mean exit depth, easy scan-2 % | U | N/A | N/A | U | N/A | N/A |
| G5 early-window certification %, certified accuracy/flips | U | N/A | N/A | U | N/A | N/A |
| G5 CE/accuracy losses, speed ratio, reversed-depth CE | U | N/A | N/A | U | N/A | N/A |
| G6 random/central 8x8 MSE / PSNR, nulls | U | U | U | U | U | U |
| G6 trained text/visual/text replay, flags/observed changes | U | U | U | U | U | U |

Initialization G3 activation and spectral measurements, W4 evaluation, and ternary evaluation are also unavailable. `pack`, `evaluate` and `replay` are sequenced after training and were never reached. The `gates` array is exactly `[]` (0 emitted entries).

| Gate | Scientific verdict | Observed evidence and remaining required measurements |
|---|---|---|
| G1 | PARTIAL/FRAGILE, unscored | 4-thread pilot rates available. Full training budget, primary throughputs, per-arm completed update counts, timing ratios and equal-compute ledger absent. |
| G2 | PARTIAL/FRAGILE, unscored | Data-audit passed, zero shared32, complete frozen pilot. Held-out conditional BPB, unigram comparison, holes, generations, interventions and bootstrap absent. |
| G3 | PARTIAL/FRAGILE, unscored | Stage 3A algebraic and negative-fixture checks passed. No init or trained native activation/rank/correlation panel measurements. |
| G4 | PARTIAL/FRAGILE, unscored | Preflight W4 payload sizes and parity passed for all three arms. No trained native W4 KL, BPB, accuracy, or ternary results. |
| G5 | PARTIAL/FRAGILE, unscored | Preflight adaptive certificate fixture passed. No 512 easy / 512 hard panel replay, certified rates, flips, depth, or speedup measurements. |
| G6 | PARTIAL/FRAGILE, unscored | Byte round trip, clean visual codec and preflight text/image/text replay passed. Trained hidden pixel MSE/PSNR, null comparisons, flags and trained bitwise replay absent. |

Verified preflight observations from the Stage 3B receipt (separate from G1-G6):

- FP64/FP32 FMA probes `57.878325290657713` / `124.86050740188696` GFLOP/s.
- Codec raw counterexample error `0.20050762722761056`; corrected bound `0.2013579207913308`; grid and staged-pixel excess `0` / `0`.
- Byte round-trip errors `0`; clean visual MSE `2.4891757775911214E-17`, PSNR `166.03944433828374` dB; text/image/text equality flags Tidepool/AR/MDLM `1` / `1` / `1`.
- W4 payload each `56832` B; scalar parity errors all zero; certified adaptive fixture flips `0`. Fixture endpoint distance `0.089831411044551182` vs bound `0.14812309148527497`.

## Exact invalidating clause and SOP-25 / SOP-27 diagnosis

The failure is a resource and implementation prerequisite in `src/experiment.hpp:178-179`. The code copies the full FP32 master weights into a `Snapshot` each update and appends it to that arm's in-memory vector. `require((s.snapshots.size()+1)*s.m.w.size()*sizeof(float)<=3ull*1024*1024*1024,"snapshot RAM cap")` aborts the run on the first overflow.

| Clause | LHS | Operator | RHS | Outcome |
|---|---:|---|---:|---|
| Snapshot weight bytes at first excess, per arm (deduced from code and 98,688 params) | 3221571072 | <= | 3221225472 | FAIL |

- Each snapshot contains 98,688 x 4 = 394,752 weight bytes. 8,160 snapshots occupy 3,221,176,320 B; attempting snapshot 8,161 would occupy 3,221,571,072 B (345,600 B over cap). Metadata and other working allocations are additional.
- This exact threshold follows from the assertion and parameter count. The receipt does not identify the tripping arm or its charged time. Those fields and the other arms' final progress cannot be reconstructed from the saved initialization records.
- `SOP-25` candidate root cause (supported by the code and pilot): rapid updates under a fixed wall-clock budget make the per-update full-weight retention cost grow linearly with update count. A bound on retained bytes thus couples benchmark validity to training speed. The pilot rates make this failure plausible independently of model quality.
- `SOP-27` underlying mechanism: selection of resource-matched checkpoints requires an ordered history of model states and complete cost metadata; keeping every state in RAM conflates history availability with resident memory. A prospective protocol repair can store committed snapshots externally with bounded resident memory and account for its I/O under the existing timing rules. This is an engineering hypothesis; the original run establishes only the cap violation.
- The implementation writes `wall`, `compute`, `bytes`, and `updates.csv` only after all training rounds return. No persisted resume state exists for this failure (`train` explicitly rejects resume without complete committed state and clock ledger). There is no valid way to recover the stopped run's learned checkpoint metrics from the surviving artifacts.
- Additional pre-existing implementation limitation: `src/experiment.hpp:151-160,195` declares and records a dense arithmetic subtotal only, and `src/main.cpp:44` unconditionally ends the `all` evaluation path with `abort_invalid("primary ledger and gate diagnostics incomplete")`. Even completing storage would leave a binding full-ledger evidence gap. G1 has no emitted scoring path in the inherited all-mode code. Missing diagnostics include the 1/4-hole panel scoring and lambda/mu interventions, per-update activation shell/cost evidence and the paired bootstrap.
- The experiment measured an implementation failure. Architecture performance remains unassessed. The failure took place before any G1-G6 comparison. A fresh benchmark after an explicitly preregistered implementation repair would be necessary to establish scientific gate outcomes. The original pilot and single guarded primary attempt remain the recorded experiment.

## Checkpoint location and repository hygiene

- **WEIGHTS=0 for this run.** The before/after inventories match exactly across 48,845 paths (common model/checkpoint and binary suffixes, executable files, and names containing weight or checkpoint): 0 new, 0 modified, and 0 removed. Inventory files are `/tmp/tidepool_s3b_expedition_inventory_before_s23901.json` and `/tmp/tidepool_s3b_expedition_inventory_after_s23901.json`.
- The expedition tree already contained 346 `.bin` and 14 `.parquet` paths, consistent with the previous restage report. Those counts remain unchanged. All seven run artifacts reside below `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_run_s23901/23901/`; the C++ executable resides in `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`. Only the requested JSON/Markdown deliverables were written in the campaign directory.
