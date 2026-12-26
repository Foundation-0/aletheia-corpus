VERDICT: FAIL

**RTX 3080 (`sm_86`) Stage-2 GPU authorization remains blocked.** All explicitly listed Round 4 counterexamples are now rejected. Independent testing exposed additional reproducible failure modes in three of the five items.

## 1. R4 Disposition Table

| Defect | Disposition | Independent verification |
|---|---|---|
| R2-4 | **RESOLVED** | Corrupted head lookup rejected in FP64, FP32 and BF16. External null mutations had no effect. Forged producer bounds and shared-helper faults rejected. |
| R3-1 | **RESOLVED** | Full 4096/128/5 benchmark rejected missing and empty masks on both sides, plus offsetting per-query count mutations. |
| R2-8 | **STILL OPEN** | All listed R4 mutations rejected. Unreachable training histories and impossible pruning telemetry still receive finalized `PASS`. |
| R2-10 | **STILL OPEN** | Initial probe and ordinary final-boundary regressions pass. A delayed in-flight monitor measurement can still escape final aggregation. |
| R2-11 | **STILL OPEN** | Thread and process serialization work. All listed pending-record mutations rejected. A recorded per-seed scientific failure can still be overwritten with `PASS`. |

## 2. Remaining / Newly Introduced Blocking Defects

### R2-8 — Unreachable training histories can change the scientific verdict

**Locations:** `train_and_falsify_stage2.py:1347–1352, 1383–1402, 3140–3150, 3159–3167`

The runner stops as soon as the final required checkpoint exists. Under the immutable protocol, the same-data checkpoint precedes every equal-work target. Consequently, successful training must satisfy:

```python
seen_examples == max(eq_work_examples_actual, eq_time_examples_actual)
```

The validator currently permits `>=`.

I reproduced a scientific verdict reversal using the passing fixture with consistent evaluation denominators and two-seed finalization.

| Llama measurement | Original | Mutated |
|---|---:|---:|
| Training steps | 396 | 396 |
| Seen examples | 6,336 | 6,336 |
| Equal-work examples | 6,176 | 6,176 |
| Equal-time examples | 6,336 | 6,176 |
| Equal-time LM256 | 1.26 | 1.40 |
| FC-Net v2 LM256 | 1.25 | 1.25 |
| KG-V2-1 | FAIL | **PASS** |
| Finalized status | FAIL | **PASS** |

The mutation substituted the equal-work evaluation and matching FLOPs for the equal-time checkpoint. Both checkpoints then reported identical evaluations, satisfying the new equality check.

The resulting history is unreachable. Training cannot continue for another ten accepted batches after both required checkpoints exist.

An additional accepted training step beyond both checkpoints was independently admitted on **all five arms**. Changing only `train_only_s` from `139.8` to `280.0` also passed despite equal-time being the final checkpoint.

**Minimal fix:** Require exact stopping-count equality. When equal-time is the final checkpoint, require `train_only_s == eq_time_train_s`. When training continues to equal-work, require strictly greater total training duration.

### R2-8 — Contradictory pruning evidence remains admissible

**Locations:** `architecture_v2.py:1083–1117`; `train_and_falsify_stage2.py:808–811, 868–885, 926–945, 1508–1521, 1612–1625`

The raw per-query token counts are independently reconstructed. Cluster pruning counts still rely on producer telemetry, and the kill gate accepts any positive cluster ratio through `1.0`.

I exercised a controlled BF16 fixture through the full benchmark and corrupted only the exported diagnostic cluster count.

| Measurement | Clean | Corrupted |
|---|---:|---:|
| Certificate queries | 288 | 288 |
| Certificate violations | 0 | 0 |
| Pruned token contributions | 4,386,816 | 4,386,816 |
| Token pruning ratio | 96.9094% | 96.9094% |
| Cluster pruning ratio | 98.4375% | **100%** |
| `timed_selection_exact` | True | True |
| `timed_pruned_exact` | True | True |
| `pruning_enabled_gate` | True | **True** |

The corresponding contradictory record passed kill-gate evaluation and two-seed finalization.

With 128 clusters and two mandatory retained clusters, the maximum cluster pruning ratio is `126/128 = 0.984375`. Empty clusters cannot increase this ceiling.

I also verified that an `exact_eager` record carrying positive certified delta, positive pruning counts and `pruning_enabled_gate=True` remains admissible.

**Minimal fix:** Reconstruct dropped and total nonempty cluster counts from the existing masks and cardinalities. Require agreement with reported cluster telemetry, enforce the mathematical ceiling, and reject positive pruning evidence in exact-eager records.

### R2-10 — Monitor shutdown can return before an acquired measurement is recorded

**Locations:** `train_and_falsify_stage2.py:527–538, 556–567, 3206–3209, 3223–3232`

The ordinary shutdown and NVML initialization fixes work correctly. However, `stop()` performs a bounded thread join without checking whether the worker terminated.

I reproduced this through `_run_single_gpu_arm` using CPU training surrogates and an injected NVML backend. The worker acquired an over-limit reading immediately before shutdown and delayed its return by 2.35 seconds. Subsequent synchronous readings returned 900 MiB.

| Delayed measurement | Runner peak | Monitor eventual peak | Finalization using reported evidence |
|---|---:|---:|---|
| 7,000 MiB | **900 MiB** | 7,000 MiB | PASS |
| NaN | **900 MiB** | NaN | PASS |

In both cases the monitor sample count increased after the runner returned.

This is a reproducible shutdown race involving an acquired measurement. The accepted sampled-only monitoring scope does not address it.

**Minimal fix:** After the bounded join, check `thr.is_alive()`. If the worker remains active, fail closed by raising an exception or permanently poisoning the monitor peak. Publish the final measurement only after successful worker termination.

### R2-11 — Contradictory per-seed failures can be promoted

**Locations:** `train_and_falsify_stage2.py:1997–2010, 2036–2038, 3335–3342`

The finalizer recomputes each seed’s gates and unconditionally overwrites its existing `kill_gates` record.

I supplied a pending two-seed record containing:

- `overall_status="PENDING_POST_EXIT_VRAM_PASS"`
- `finalized=False`
- Valid run ID, metadata and guarded return code
- Seed 370 explicitly recording `status="FAIL"` and `KG_V2_1_core_and_ood_quality=False`

The actual serialized transaction produced:

| Measurement | Result |
|---|---|
| Prior seed 370 status | FAIL |
| Persisted seed 370 status | **PASS** |
| Overall finalized status | **PASS** |
| Return code | **0** |

The runner itself cannot legitimately emit this combination. Lines 3340–3341 require both seed statuses to pass before assigning the pending-pass status.

The new locking implementation correctly serializes competing callers. The remaining defect concerns transaction validation.

**Minimal fix:** Preserve and validate existing per-seed results before replacement. For pending-pass records, require both recorded seed verdicts and all four gate flags to agree with independently recomputed passing results. Update the positive finalizer fixture accordingly.

## 3. Non-Blocking Notes

### Integrity and reproducibility

| Verification | Result |
|---|---|
| SHA256SUMS before and after | **5/5 PASS** |
| `-I -B` | Byte-identical receipt and stdout |
| `-I -O -B` | Byte-identical receipt and stdout |
| `-I -B -W error` | Byte-identical receipt and stdout |
| Bare AST `assert` statements | **0** |
| Shell syntax and empty CUDA visibility rejection | **PASS** |

Verified stdout SHA-256:

`19302b8ad4d9dc75d2a3bdd8eb21427c3e8e479851c81e8f5ed36ceeddfc4e8b`

### Previously resolved regressions

| Items | Independent result |
|---|---|
| R2-1/2/3 | **PASS** — 3,200 exact-rational enclosure comparisons, 3,000 high-precision suffix comparisons and length-dependent accumulation checks through 65,536 tokens. |
| R2-5, B6 | **PASS** — Zero prefix forward and complete-loss gradient differences across three seeds at length 256. Nonzero position-7 index-query gradients confirmed. |
| R2-6, B5 | **PASS** — Final timed-output NaN detected across all six paths. Full 128-step static replay and repeatability verified. |
| R2-7 | **PASS** — Independent dispatch tracing found zero scalar extractions, `nonzero` and `lift_fresh` operations across all six decode paths. |
| R2-9, B11 | **PASS** — All five exact work targets reached under both simulated stopping orders. Model, AdamW, RNG and rejected-batch restoration verified. |
| B4, B7 | **PASS** — Causal denominator `4,526,720`, live contributions `70,272`, maximum prunable `4,454,272`. Archive reset and mismatch rejection verified. |
| B9 | **PASS** — Independent operator-level MAC accounting matched all five arms at lengths 40 and 256, including padding and triangular solves. |

All 1,176 additional required-field removal and NaN mutations were rejected.

The normal R2-10 boundary cases `[1,1,7000]` and `[1,1,NaN]` were correctly rejected by the runner. Initial NVML probe poisoning also worked.

Thread and process concurrency tests using in-memory records and real `flock` serialization produced exactly one commit per race. The atomic writer’s flush, `fsync`, and replacement ordering was verified.

### Ordinary full-window CPU observation

Seed 370 with hash-verified WikiText validation data reproduced 288 certificate checks, zero violations, 579,041 pruned contributions and `12.7916%` token pruning. Eligibility was correctly disabled.

Untrained BF16 CPU static replay showed exact repeatability, although some graph-versus-eager argmax agreements fell below 99%. These observations do not establish trained CUDA performance or independently constitute a release blocker.

All verification was read-only and CPU-only. No GPU workloads were executed.

## 4. Summary Checklist

| Verification dimension | Verdict |
|---|---|
| 1. Causal integrity | **PASS** — Forward causality and auxiliary-gradient regressions pass. |
| 2. Certified pruning bounds | **PASS** — Independent head selection, cloned storage, numerical helpers and mathematical enclosure checks pass. |
| 3. CUDA-Graph static decode soundness and fairness | **PASS** — CPU replay, timed-output validation, synchronization tracing and R3-1 evidence coverage pass. |
| 4. Equal-work, equal-time, MAC and kill-gate accounting | **FAIL** — Unreachable checkpoint histories and contradictory pruning records remain admissible. |
| 5. Host safety, determinism and 3× R4 parity | **FAIL** — Reproducibility passes. Delayed monitor measurements and contradictory seed verdicts remain unresolved. |

**Final release recommendation: BLOCK the RTX 3080 Stage-2 GPU run pending correction and independent re-verification of R2-8, R2-10 and R2-11.**
