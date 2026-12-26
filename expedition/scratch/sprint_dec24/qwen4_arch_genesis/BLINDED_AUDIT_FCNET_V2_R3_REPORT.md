VERDICT: FAIL

**Block the GPU slot.** Six Round 2 defects are resolved. Five remain open, and an additional defect disconnects measured sparse throughput from the certified pruning evidence.

All verification was read-only and CPU-only. No files were modified and no GPU workloads were executed.

## 1. R2 Disposition Table

| Defect | Disposition | Independent verification |
|---|---|---|
| R2-1 | **RESOLVED** | Original subnormal example returns `1.5810100666920344e-22 ≥ 1.581010066691989e-22`. All 3,000 additional exact-rational enclosure comparisons passed. |
| R2-2 | **RESOLVED** | Original `N=4096` example gives zero dense–sparse disagreement against the revised `1.45663e-11` bound. Length-dependent allowance confirmed. |
| R2-3 | **RESOLVED** | Original `δ=2⁻¹⁰⁷³`, score `−746` example prunes zero tokens. All 3,200 additional high-precision log-bound comparisons passed. |
| R2-4 | **STILL OPEN** | Direct `m_lb` corruption is rejected, but nonfinite independent dot bounds, corrupted cluster cardinalities and shared-helper faults can still produce false certification. |
| R2-5 | **RESOLVED** | Complete-loss index-query and final-router prefix gradient differences are exactly `0.0` at lengths 20 and 256 across three seeds, with nonzero position-7 gradients. |
| R2-6 | **RESOLVED** | Injecting NaN into timed output 640/640 was detected on all six paths. Finite perturbations and false certificate flags were also detected. Timed selection attribution remains separately defective. |
| R2-7 | **STILL OPEN** | All six paths trace zero scalar extractions and zero `nonzero` operations. FC eager and sparse still construct device tensors from Python data inside timed steps. |
| R2-8 | **STILL OPEN** | Supplied mutations are rejected, but independent contradictory records still receive overall `PASS`, including impossible pruning counts and insufficient raw speed. |
| R2-9 | **RESOLVED** | Actual runner control flow with CPU surrogates reached every exact work target under simulated 1-second and 0.25-second steps. Equal-work model states matched across both schedules. |
| R2-10 | **STILL OPEN** | The allocator headroom and sampled threshold checks work. Physical peaks between samples remain unenforced, and nonfinite samples can disappear during aggregation. |
| R2-11 | **STILL OPEN** | Normal stale-ID, missing-seed, crashed-run and 50 MiB checks work. Empty expected-seed overrides and refinalization of failed records still permit `PASS`. |

## 2. Remaining / Newly Introduced Blocking Defects

### R2-4 — Independent certificate verification remains fail-open

**Locations:** `architecture_v2.py:535–547, 985–1001, 1018–1046`

Three independent counterexamples succeeded.

| Counterexample | Actual dropped mass | Budget | Verifier |
|---|---:|---:|---|
| Nonfinite independent dot bound with stale enclosure | `0.16667297` | `0.001` | `(True, 0.0)` |
| Corrupted cluster cardinality | `0.00333172` | `0.001` | `(True, 0.0)` |
| Shared retained-bound helper returning `1024` | `0.25` | `0.001` | `(True, 0.0)` |

The first case uses three two-token chronological clusters, zero values and `q=[1e200,0]`. The final cluster initially contains two `[-1e-199,0]` keys. Changing its final key through the aliased input tensor to `[0,-1e200]` leaves the cached upper bound at approximately `−10`.

The independent dot enclosure becomes `NaN`. Line 1000 accepts it because comparison against `NaN` returns false.

The second case uses 128 zero-score tokens and 64 score-`−5` tokens. Changing the final cached cardinality from 64 to 1 causes both selection and verification to underestimate dropped mass.

The third case demonstrates that the supposedly independent retained-bound calculation reuses the faulty producer helper.

**Minimal fix:** Reject every nonfinite valid-token enclosure, reconstruct cardinalities from `clus_mask`, verify the actual selection and telemetry, prevent mutable input aliasing, and independently establish the retained lower bound without relying exclusively on the producer's implementation.

### R3-1 — Timed sparse execution is disconnected from certified pruning evidence

**Locations:** `architecture_v2.py:869–878, 908–934, 1582–1597, 1636–1645`; `train_and_falsify_stage2.py:512–532, 547–576, 608–627`

I exercised the real 4,096-token prefill, five repetitions and 128-step benchmark using a controlled BF16 FC fixture. I forced dense selection during the timed queries while preserving ordinary sparse diagnostic execution.

| Measurement | Observed |
|---|---:|
| Timed archive queries | 1,440 |
| Actual timed pruned contributions | **0** |
| Reported diagnostic pruned contributions | 2,773,367 |
| Reported pruning ratio | **61.2666%** |
| Timed repeat difference | `0.0` |
| Timed versus diagnostic difference | `0.0` |
| Timed certificate flags | `True` |
| `pruning_enabled_gate` | **`True`** |

The timed certificate flag records preliminary numerical validity. It does not establish that the timed selection matches the independently verified diagnostic selection.

This is a fault-injection demonstration of missing evidence coverage.

**Minimal fix:** Preserve per-query selection masks or equivalently verifiable selection evidence and raw pruning counts for every timed repetition. Validate them against certified replay before admitting sparse throughput or pruning eligibility.

### R2-7 — Hidden host synchronization remains in FC decoding

**Locations:** `architecture_v2.py:648, 828, 833, 871–872, 1561`; `train_and_falsify_stage2.py:1223–1237`

An expanded `TorchDispatchMode` trace produced the following results.

| Decode path | Scalar / nonzero | Python-data tensor constructions, ordinary / release |
|---|---:|---:|
| Llama eager | 0 / 0 | 0 / 0 |
| Llama static | 0 / 0 | 0 / 0 |
| Qwen eager | 0 / 0 | 0 / 0 |
| FC exact eager | 0 / 0 | **7 / 11** |
| FC sparse | 0 / 0 | **3 / 6** |
| FC static | 0 / 0 | 0 / 0 |

The remaining `torch.tensor(..., device=self.device)` calls construct Boolean telemetry, counters and head-index tensors from host data. Inspection of the installed Torch constructor implementation confirms a blocking device-transfer path.

The existing tracer overlooks these operations. The counts above are CPU-observed constructor counts. Actual CUDA stall durations remain unmeasured.

**Minimal fix:** Preallocate reusable device constants and head indices, use device-native initialization for telemetry, and extend tracing to detect Python-originated device transfers.

### R2-8 — Kill gates still admit contradictory evidence

**Locations:** `train_and_falsify_stage2.py:896–905, 954–969, 997–1033, 1061–1110, 1114–1136`

I reproduced all supplied negative tests and constructed an additional independent five-arm fixture. Each mutation below independently produced both a passing kill-gate result and a passing two-seed finalization.

| Mutation | Result |
|---|---|
| Empty `fc_static_deep` equal-work and equal-time evaluations | PASS |
| Missing Qwen equal-time example count | PASS |
| Llama equal-time examples and FLOPs both zero | PASS |
| Equal-time duration `140.0000005` seconds | PASS |
| FC sparse reports all 4,526,720 causal contributions pruned | PASS |
| Ablation graph reports nonfinite timed outputs | PASS |
| Integrity record names the wrong arm and contains nonfinite temperatures | PASS |
| Aggregate device peak zero despite positive decode measurements | PASS |
| Reserved peak `6100 MiB`, exceeding declared allocator ceiling | PASS |
| FC raw graph windows `1799.999`, recorded median `1800`, baseline `1000` | PASS |

The last case directly violates the speed threshold. The raw speed ratio is `1.799999`, and changing the stored median to its correct value causes rejection.

The 100% pruning case is also physically impossible because 70,272 live-token contributions are always retained.

**Minimal fix:** Validate all required evaluation contents and training counters, enforce exact slot limits, recompute speed directly from raw windows, constrain pruning to eligible clustered contributions, cross-check aggregate memory measurements, and validate every executed benchmark record.

### R2-10 — Physical VRAM ceiling remains incompletely enforced

**Locations:** `train_and_falsify_stage2.py:393–412, 530–531, 752–753, 2087–2090, 2128–2151, 2173–2181`

The 5,632 MiB allocator budget is correctly configured. Direct threshold testing accepts 6,144 MiB and rejects 6,144.001 MiB.

However, physical device usage remains sampled intermittently. Training samples every 64 accepted steps, evaluation samples after the phase, and decode samples after timed windows.

A transient 7,000 MiB physical usage event between training samples is invisible to this accounting.

I also injected physical measurement sequences into the actual eager and static benchmark functions.

| Physical samples, MiB | Reported peak |
|---|---:|
| `[NaN, 1, 1]` | **1** |
| `[7000, 1, 1]` | 7000 |

Ordinary Python `max()` silently discards the first nonfinite sample in these sequences.

**Minimal fix:** Validate each measurement before aggregation, enforce the allocator-specific ceiling separately, monitor physical usage throughout all phases, and establish a conservative resource budget covering external allocations. Explicitly distinguish sampled peaks from a guaranteed physical ceiling.

### R2-11 — Finalization can still certify incomplete or previously failed runs

**Locations:** `train_and_falsify_stage2.py:1323–1389, 2295–2298, 2314–2324`; `run_stage2_gpu.sh:59, 76–81`

I tested the actual CLI finalization path with intercepted in-memory reads and writes.

| Input | Return code | Status |
|---|---:|---|
| Empty seeds with `--expected-seeds ""` | **0** | **PASS** |
| Only seed 370 with expected-seed override | **0** | **PASS** |
| Missing run ID with CLI default | **0** | **PASS** |
| Existing `FAIL_SCIENTIFIC_GATES` marker with otherwise passing records and `run_rc=0` | **0** | **PASS** |
| Correctly supplied `run_rc=124` | 1 | FAIL |
| Same failed record finalized again with `run_rc=0` | **0** | **PASS** |
| Post-exit VRAM 50 MiB | 1 | FAIL |

The standard shell invocation supplies the intended seed list and run ID, which improves normal execution safety. The finalizer itself remains permissive.

Additionally, both shell `timeout` calls lack a forced-kill interval. A CPU subprocess ignoring `SIGTERM` persisted beyond its nominal timeout in an independent test.

**Minimal fix:** Require a nonempty matching run ID, hard-code the immutable seed set for scientific finalization, require the correct pending-completion marker, prohibit promotion of terminal failure records, validate protocol metadata, and add bounded forced termination to both subprocesses.

## 3. Non-Blocking Notes

### Reproducibility and integrity

All five SHA-256 entries matched before and after verification.

| R4 mode | Receipt | Stdout |
|---|---|---|
| `-I -B` | Byte-identical | Match |
| `-I -O -B` | Byte-identical | Match |
| `-I -B -W error` | Byte-identical | Match |

Verified stdout SHA-256 is `7bb171a2919dc72ec1345619223352fd56f42d7957c4a7abcf41ec98262de59a`.

Both Python files contain zero AST `assert` statements. Shell syntax and explicit-empty CUDA visibility rejection pass.

### Previously resolved defects

| Item | Independent regression result |
|---|---|
| B4 | **PASS** — 4,526,720 causal contributions, including 70,272 live contributions. Diagnostic certification failure disables pruning. |
| B5 | **PASS** — Full 128-step static validation and repeatability checks execute. |
| B6 | **PASS** — MoE auxiliary prefix-gradient difference exactly zero. |
| B7 | **PASS** — Chronological rebuild, empty rebuild, remainder, telemetry reset and length-mismatch rejection pass. |
| B9 | **PASS** — Independent operator-level MAC counts match at `T=40` and `T=256`, including both triangular solves and padding. |
| B11 | **PASS** — Weights, AdamW state, RNGs and rejected batches restore correctly. Gradients clear and NaN gradients prevent updates. |

### Full-window CPU observations

Using seed 370 and hash-verified WikiText validation data, the untrained BF16 CPU static decoders produced:

| Arm | Argmax agreement | Maximum logit error | Repeat difference |
|---|---:|---:|---:|
| Llama | 126/128 | 0.0234375 | 0 |
| FC Static Deep | 128/128 | 0.015625 | 0 |
| FC v2 No Comp | 124/128 | 0.0703125 | 0 |
| FC-Net v2 | 124/128 | 0.0625 | 0 |

The ordinary sparse replay independently reproduced 288 certificate queries, zero diagnostic violations, 579,041 pruned contributions and a `12.7916%` pruning ratio. Eligibility was correctly disabled.

These untrained CPU results do not determine trained CUDA performance. CUDA Graph capture, hardware synchronization behavior, CUDA RNG restoration and actual physical VRAM usage remain unverified.

## 4. Summary Checklist

| Verification dimension | Verdict |
|---|---|
| 1. Causal integrity | **PASS** — All five forward causality checks and Qwen auxiliary-gradient regressions pass. |
| 2. Certified pruning bounds | **FAIL** — Independent certificate verification admits excessive dropped mass. |
| 3. CUDA-Graph static decode soundness and fairness | **FAIL** — Timed selection evidence is incomplete and asymmetric device-transfer synchronization remains. |
| 4. Equal-work, equal-time, MAC and kill-gate accounting | **FAIL** — Work collection and MACs pass, but contradictory scientific records remain admissible. |
| 5. Host safety, determinism and 3× R4 parity | **FAIL** — Reproducibility passes, while physical VRAM enforcement and finalization remain incomplete. |

**Final release recommendation: BLOCK GPU authorization pending correction and independent re-verification of the six blocking findings.**
