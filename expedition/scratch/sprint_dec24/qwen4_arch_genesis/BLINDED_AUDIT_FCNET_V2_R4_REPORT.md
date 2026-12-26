VERDICT: FAIL

**GPU authorization: BLOCKED.** One of the six remaining defects is fully resolved. Five retain independently reproducible failure modes despite passing the supplied regression suite.

## 1. R3 Disposition Table

| Defect | Disposition | Independent verification |
|---|---|---|
| R2-4 | **STILL OPEN** | Original counterexamples rejected. Corrupted shared head-index lookup still certifies `0.25` dropped mass against `δ=0.001`. |
| R3-1 | **STILL OPEN** | Forced-dense execution and individual mask/count faults detected. Missing masks on both sides still enable pruning at full benchmark dimensions. |
| R2-7 | **RESOLVED** | Independent dispatch tracing found zero scalar extractions, `nonzero`, and `lift_fresh` operations across all six decode paths. |
| R2-8 | **STILL OPEN** | All previous mutations rejected, but contradictory training, graph, pruning and monitoring records still receive overall and finalized `PASS`. |
| R2-10 | **STILL OPEN** | Separate ceilings, NaN propagation and 50 Hz sampling work. Actual runner aggregation discards a final monitor sample, including `7000 MiB` and NaN. |
| R2-11 | **STILL OPEN** | Sequential failure promotion is blocked and shell timeouts are bounded. Concurrent finalization and contradictory pending records still permit promotion. |

## 2. Remaining / Newly Introduced Blocking Defects

### R2-4 — Shared head lookup defeats independent certification

**Locations:** `architecture_v2.py:483–491, 940–943, 1084–1086, 1109–1112, 1204–1211`

The verifier obtains its selected heads through the same mutable `_head_idx_cache` used by the producer.

I constructed four heads with three singleton chronological clusters. Requested heads `(0,1)` have zero scores and a final value of one. Heads `(2,3)` have a final score of `−20` and zero values. I corrupted the cached mapping for `(0,1)` to point to `(2,3)`.

| Measurement | FP64 | BF16 |
|---|---:|---:|
| True requested-head dropped mass | 0.25 | 0.25 |
| Actual output error | 0.25 | 0.25 |
| Certified error bound | 0.002000 | 0.024097 |
| Verifier result | `(True, 0.0)` | `(True, 0.0)` |

The verifier independently performs arithmetic on the wrong heads.

Two additional weaknesses were confirmed.

- `architecture_v2.py:471–472` retains aliases to same-dtype null inputs. Mutating an external null value changed the archive output from `0` to `250` while cached `v_max` remained zero.
- `architecture_v2.py:1205–1207` still trusts producer-side numerical helpers. Substituting a certificate bound of `1024` caused a deliberately incorrect output to pass verification.

**Minimal fix:** Clone null inputs, independently reconstruct and validate requested head indices, and independently establish the numerical reference and error allowance.

### R3-1 — Missing selection evidence compares equal

**Locations:** `architecture_v2.py:1750–1752, 1785–1787, 1807–1809`; `train_and_falsify_stage2.py:670–673, 699–705, 752–757, 774–786`

Both mask buffers are initialized to zero. Missing masks skip the copy operation while still advancing the query counter. Consequently, missing evidence on both sides compares equal.

I exercised a controlled BF16 FC fixture through the actual 4,096-token prefill, five repetitions and 128-step benchmark, replacing exported selection masks with `None` on both paths.

| Measurement | Observed |
|---|---:|
| Timed archive queries | 1,440 |
| Diagnostic certificate queries | 288 |
| Captured valid selection masks | **0** |
| Diagnostic pruned contributions | 4,386,208 |
| Pruning ratio | 96.8959% |
| `timed_selection_exact` | **True** |
| `timed_pruned_exact` | **True** |
| `pruning_enabled_gate` | **True** |

A separate smaller experiment changed two timed per-query counts from `[192,113]` to `[193,112]`. Their per-step sum remained unchanged, and both exactness flags and pruning eligibility remained true.

These are evidence-coverage fault injections. They establish that the benchmark can admit incomplete or contradictory selection telemetry.

**Minimal fix:** Require every expected mask to exist with its exact expected shape and Boolean dtype. Record explicit validity and raw counts per query, verify counts against independently reconstructed mask cardinalities, and reject missing entries before comparing buffers.

### R2-8 — Contradictory scientific records remain admissible

**Locations:** `train_and_falsify_stage2.py:1211–1249, 1274–1293, 1301–1419, 1426–1470, 1488–1524`

I verified the supplied passing fixture, extended it with runner metadata, and applied independent mutations. Each following mutation individually passed both kill-gate evaluation and two-seed finalization.

| Mutation | Result |
|---|---|
| Zero training steps, zero seen examples and zero training duration with positive checkpoint FLOPs | PASS |
| Llama equal-time checkpoint containing exactly one example with matching FLOPs | PASS |
| Identical equal-work and equal-time checkpoints reporting incompatible LM evaluations | PASS |
| CUDA graph record identifying its mode as `exact_static_cpu` | PASS |
| Graph maximum logit error zero with argmax agreement `127/128` | PASS |
| Graph argmax agreement `0.9999`, impossible for the repeatable 128-step protocol | PASS |
| Positive token pruning with zero cluster pruning | PASS |
| Pruning ratio `0.72` with recorded eligibility threshold `0.90` | PASS |
| Physical monitor backend `cpu_noop` or sample count zero | PASS |
| Post-teardown allocator reservation `7000 MiB` | PASS |

The zero-error graph example is particularly direct. Identical finite logits cannot produce different deterministic argmax results under the validated ID protocol.

The revised strict boundaries themselves work. The next representable duration above `140`, raw speed below `1.8×`, and `4,454,273` pruned contributions were rejected.

**Minimal fix:** Cross-check training totals and reachable checkpoint counts, enforce checkpoint consistency, validate decode modes and mathematically possible agreement metrics, enforce pruning telemetry consistency, and require valid physical monitoring and teardown evidence.

### R2-10 — Physical samples are discarded at monitor boundaries

**Locations:** `train_and_falsify_stage2.py:467, 546–551, 2753–2755, 2769–2778`

The runner invokes `vram_mon.stop()` twice. Each invocation samples physical usage, but only the first return value enters the final aggregation.

Using the actual runner control flow with CPU training surrogates and an injected monitor produced the following results.

| Physical samples, MiB | Monitor final peak | Runner reported peak |
|---|---:|---:|
| `[1,1,1,7000]` | 7000 | **1** |
| `[1,1,1,NaN]` | NaN | **1** |

The runner reported four samples in both cases, including the discarded measurement.

The NVML initialization probe at line 467 also discards its first reading. A mocked NVML sequence beginning with either `7000` or NaN subsequently reported a peak of `1`.

**Minimal fix:** Stop the monitor exactly once through guaranteed cleanup, aggregate its final recorded peak, make shutdown idempotent, and incorporate the initial NVML measurement into validated aggregation.

The declared sampled-only physical monitoring scope is acceptable. This defect concerns measurements actually taken and subsequently discarded.

### R2-11 — Finalization is not transactionally one-shot

**Locations:** `train_and_falsify_stage2.py:1734–1740, 1755–1769, 1787–1807, 1825–1839, 2842–2854, 2897–2899`

The read, validation and atomic replacement sequence has no exclusive ownership or compare-and-set protection.

I exercised the actual finalization function with coordinated in-memory reads and writes. Two callers read the same pending record before either committed.

| Order | Persisted status |
|---|---|
| Initial | `PENDING_POST_EXIT_VRAM_PASS` |
| First finalizer, `run_rc=124` | `FAIL_INCOMPLETE_OR_CRASHED` |
| Stale second finalizer, `run_rc=0` | **`PASS`** |

Sequential refinalization correctly fails. Concurrent finalization permits the failed record to be overwritten.

Additional independent CLI and dictionary tests accepted pending records containing preexisting `guarded_run_rc=124`, integer `finalized=1`, missing `finalized`, or contradictory recorded expected seeds.

The normal shell protections at `run_stage2_gpu.sh:59,76–81` correctly use `timeout -k 5` and explicitly propagate the intended run ID and seeds.

**Minimal fix:** Serialize the entire read-validation-commit transaction, strictly require `finalized is False`, reject preexisting terminal evidence, validate recorded seed metadata, and require an explicitly supplied guarded return code.

## 3. Non-Blocking Notes

### Integrity and reproducibility

| Check | Result |
|---|---|
| SHA256SUMS before and after verification | **5/5 PASS** |
| `-I -B` | Byte-identical receipt and stdout |
| `-I -O -B` | Byte-identical receipt and stdout |
| `-I -B -W error` | Byte-identical receipt and stdout |
| Bare AST `assert` statements | **0** |
| Shell syntax and explicit-empty CUDA visibility rejection | PASS |

Verified stdout SHA-256 is `3882459d41a77fb7dd640b703952f251f559f4b6748d517e34b10ba6799282b1`.

The CPU interpreter required an in-memory temporary-directory setting for dependency initialization under the read-only sandbox. No snapshot files were modified and no GPU workloads were executed.

### Previously resolved core regressions

| Items | Independent result |
|---|---|
| R2-1, R2-2, R2-3 | **PASS** — 3,200 exact-rational enclosure comparisons, 3,000 high-precision suffix comparisons and length-dependent accumulation checks passed. |
| R2-5, B6 | **PASS** — Zero prefix forward and complete-loss gradient differences across three seeds at length 256, with nonzero position-7 gradients. |
| R2-6, B5 | **PASS** — Final timed-output NaN detected on all six paths. Full 128-step static replay and repeatability verified. |
| R2-9, B11 | **PASS** — Exact work targets reached under both simulated schedules. Model, AdamW, RNG and rejected-batch restoration verified. |
| B4, B7 | **PASS** — Causal denominator `4,526,720`, live contributions `70,272`, maximum prunable `4,454,272`. Archive reset and mismatch rejection verified. |
| B9 | **PASS** — Independent operator-level MAC counts matched all five arms at lengths 40 and 256, including padding and triangular solves. |

An additional 420 negative gate tests covering required field removal, invalid measurements and counter corruption were rejected.

### Ordinary full-window CPU observation

Seed 370 with hash-verified WikiText validation data reproduced 288 certificate checks, zero ordinary certificate violations, 579,041 pruned contributions per repetition and a `12.7916%` pruning ratio. Pruning eligibility was correctly disabled.

These untrained CPU observations do not establish trained CUDA performance or hardware-level synchronization behavior.

## 4. Summary Checklist

| Verification dimension | Verdict |
|---|---|
| 1. Causal integrity | **PASS** — Forward causality and auxiliary-gradient regressions pass. |
| 2. Certified pruning bounds | **FAIL** — Shared head selection permits false independent certification. |
| 3. CUDA-Graph static decode soundness and fairness | **FAIL** — Synchronization traces pass, but sparse selection evidence remains fail-open. |
| 4. Equal-work, equal-time, MAC and kill-gate accounting | **FAIL** — Work collection and MAC accounting pass, but contradictory scientific evidence remains admissible. |
| 5. Host safety, determinism and 3× R4 parity | **FAIL** — Reproducibility passes, but monitor aggregation and transactional finalization remain defective. |

**Final release recommendation: BLOCK the RTX 3080 (`sm_86`) Stage-2 GPU run pending correction and independent re-verification of the five remaining blocking findings.**
