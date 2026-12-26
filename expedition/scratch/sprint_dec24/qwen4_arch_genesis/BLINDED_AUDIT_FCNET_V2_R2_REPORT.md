VERDICT: FAIL

**Do not authorize the preregistered GPU run yet.** The revision fixes several Round 1 defects, but independent CPU checks exposed remaining numerical, causal, validation, accounting, and resource-enforcement failures.

All five SHA-256 checks passed. All three R4 modes reproduced the supplied receipt byte for byte, with identical stdout hashes and zero bare asserts.

No files were modified. No GPU workloads were run.

# 1. R1 Disposition Table

| Blocker | Disposition | Independent verification |
|---|---|---|
| B1 | **STILL OPEN** | All three original FP64 counterexamples pass. New subnormal-radius and FP64 accumulation counterexamples invalidate the general enclosure and error-bound claims. |
| B2 | **STILL OPEN** | The BF16 `2^65` example correctly prunes zero tokens. Upward dropped-mass rounding remains unsound for supported subnormal budgets. |
| B3 | **STILL OPEN** | All 288 diagnostic queries were checked. Dual-cast and `8192` logit-error rejection work. Retained-mass verification is missing, and timed outputs escape validation. |
| B4 | **RESOLVED** | Independently confirmed exactly 4,526,720 causal contributions, including 70,272 live-token contributions. The enable flag requires successful certification. |
| B5 | **RESOLVED** | The benchmark executes full 128-step validation and restored-window repeatability checks. The separate evidence-validation defect is covered under B8. |
| B6 | **RESOLVED** | The original 20-token MoE suffix mutation gives exactly zero prefix auxiliary-gradient difference. A separate Qwen indexer loss remains noncausal. |
| B7 | **RESOLVED** | Chronological rebuild from 16 unit-valued tokens to one zero-valued token returns exactly zero. Empty rebuild, remainder handling, telemetry reset, and mismatched-length rejection pass. |
| B8 | **STILL OPEN** | All 17 supplied negative mutations are rejected. Additional malformed and contradictory records still receive overall `PASS`. |
| B9 | **RESOLVED** | Independent operator tracing reproduces both triangular solves and padded execution counts at `T=40` and `T=256`. Llama's backend-dependent estimate remains qualified. |
| B10 | **STILL OPEN** | Partial-batch rounding passes, with maximum error `0.00579724%`. A time-dependent safety break can still abandon equal-work collection. |
| B11 | **RESOLVED** | CPU simulation restored weights, AdamW moments, step counters, data RNG, and Torch RNG. Rejected batches replay identically, gradients clear, and NaN gradients prevent optimizer updates. CUDA RNG restoration was inspected statically. |
| B12 | **STILL OPEN** | The speed expression is correct and explicit argmax synchronization is removed. FC sparse and Qwen eager decoding retain substantial per-token host synchronization. |
| B13 | **STILL OPEN** | The allocator fraction and 50 MiB rejection boundary are implemented. Physical device VRAM remains unenforced, and incomplete runs can acquire a passing JSON verdict. |

# 2. Remaining / Newly Introduced Blocking Defects

## R2-1 — Subnormal cluster centers invalidate the ball enclosure

**Location:** `architecture_v2.py:453–469, 621–637`

The radius is computed around the scaled center before rounding that center back into FP64. The radius allowance does not cover the resulting multidimensional subnormal rounding error.

I reproduced this with a 32-dimensional chronological cluster containing two keys, `0` and `u·1`, where `u = 2⁻¹⁰⁷⁴`, and query `q = 1e300·1`.

| Quantity | Observed |
|---|---:|
| Stored center | Zero |
| Stored radius | `5u` |
| Required radius around stored center | `√32 u` |
| Returned upper bound | `1.3974286741026688e-22` |
| Actual maximum dot | `1.581010066691989e-22` |

The returned upper bound is approximately **11.61% too small**. Combining it with the valid box enclosure using `minimum` propagates the defect.

**Minimal fix:** Enclose distances to the actual stored center, including coordinate-wise rounding error. Disable the ball enclosure when its rounding error cannot be bounded conservatively.

## R2-2 — FP64 accumulation allowance does not scale with attention length

**Location:** `architecture_v2.py:576–596, 681–685, 831–836`

The accumulation allowance depends on `dk + dv`. It ignores the number of terms accumulated by softmax and the value reductions.

I reproduced a scalar FP64 example with three chronological clusters of 1,365 tokens each, all values equal to one, null score −100, and query one. The first cluster contains scores −37, the second contains one zero and otherwise −37, and the third contains −100.

At `δ=1e-16`:

| Quantity | Observed |
|---|---:|
| Dense output | `1.0000000000000167` |
| Sparse output | `1.0000000000000338` |
| Absolute difference | `1.709743457922741e-14` |
| Certified bound | `1.4410854715202094e-14` |
| `last_cert_ok` | `True` |

The subsequent diagnostic verifier correctly rejected the result. The bound itself is insufficient.

**Minimal fix:** Derive a reduction-length-dependent forward-error allowance covering score formation, softmax, and value accumulation, or explicitly restrict the certified numerical domain.

## R2-3 — Underflow still permits excessive dropped probability mass

**Location:** `architecture_v2.py:784–815`

`torch.exp(diff_up)` can round to zero before multiplication by cluster cardinality. Applying `nextafter` after that multiplication cannot recover the missing cardinality factor.

I constructed three 64-token chronological clusters with null score zero. The first two each contain one score −40 and 63 scores −900. The third contains 64 scores −746.

| Quantity | Observed |
|---|---:|
| Requested `δ` | `9.88131291682493e-324` |
| Exact dropped mass | `6.64502278090130e-323` |
| Excess over budget | **6.72484×** |
| Tokens pruned | 64 |
| Independent verifier result | `True` |

This counterexample concerns the advertised general certificate. It does not establish excessive dropped mass at the benchmark's fixed `δ=1e-3`.

**Minimal fix:** Round the exponential upward before cardinality multiplication, including the underflow case, or perform the comparison using a rigorously enclosed log-domain calculation.

## R2-4 — The local verifier never verifies the retained-mass lower bound

**Location:** `architecture_v2.py:767–776, 839–892`

`verify_query_certificate()` checks cluster upper bounds and numerical output disagreement. It never examines `last_m_lb`, reconstructs the retained set, or independently establishes dropped probability mass.

An in-memory fault-injection test replaced the retained lower bound with `1024` for three zero-logit singleton clusters and a zero-logit null entry. All values were zero.

The archive pruned one token with exact probability mass `0.25` at `δ=0.001`. Verification returned **`(True, 0.0)`**.

The original BF16 cancellation case also illustrates the limitation of the numerical reference. The revised implementation correctly prunes zero tokens, but both numerical outputs remain zero against exact attention output `0.96`, and verification succeeds.

**Minimal fix:** Retain the actual selection mask, independently validate the retained denominator with conservative arithmetic, and verify the dropped-mass inequality. Clearly distinguish numerical FP64-reference agreement from exact-real attention certification.

## R2-5 — Qwen’s indexer auxiliary loss still couples future targets to prefix gradients

**Location:** `architecture_v2.py:1780–1789, 1901`

The MoE correction works. However, the indexer auxiliary loss averages over `has_any`, whose cardinality depends on the entire sequence's targets and retrieval matches.

I used a 21-token sequence `0…20`, replacing token 8 with zero, then changed only tokens 11 onward to zero. Inputs and next-token targets through the first ten positions remained identical.

| Measurement | Observed |
|---|---:|
| Prefix forward-logit difference | `0.0` |
| Prefix index-projection difference | `0.0` |
| Original index-query gradient maximum at position 7 | `0.00452816` |
| Mutated gradient maximum | `0.000411651` |
| Maximum gradient difference | **`0.00411651`** |

The gradient changed by exactly a factor of 11, up to FP64 rounding.

**Minimal fix:** Compute masked per-position indexer losses with a fixed normalization such as `B*T`, assigning zero contribution to unmatched rows. Extend the causal auxiliary-gradient regression to the complete Qwen loss.

## R2-6 — Timed decode outputs are discarded without verification

**Location:** `train_and_falsify_stage2.py:444–462, 474–526, 635–664`

The timed loops populate `out_ids`, but the harness never checks those outputs. All numerical evidence comes from separate reruns.

I injected NaNs into every timed output while leaving the diagnostic executions unchanged.

| CPU benchmark | Corrupted timed outputs | Reported result |
|---|---:|---|
| FC sparse | 128/128 | `all_finite=True`, `local_attention_cert_ok=True` |
| FC static | 128/128 | `graph_all_finite=True`, `graph_repeat_max_diff=0.0` |

A separate one-step sparse fixture also returned `pruning_enabled_gate=True` despite its timed output being NaN.

These are fault-injection demonstrations of missing validation coverage, not claims that normal CUDA execution produces NaNs.

**Minimal fix:** Preserve timed-window outputs and per-query certificate evidence on-device, then validate them after synchronization. Require agreement with the certified diagnostic replay before admitting throughput measurements.

## R2-7 — Decode timing still contains asymmetric host synchronization

**Location:** `architecture_v2.py:426–427, 567–574, 738–748, 758–820, 1834, 1849–1855`

The explicit per-token `.argmax().item()` has been removed. However, archive telemetry, pruning decisions, and dynamic expert dispatch remain host-dependent.

Independent CPU operator tracing of one ordinary decode step yielded:

| Path | Scalar extraction operations | `nonzero` operations |
|---|---:|---:|
| Llama eager | 0 | 0 |
| Llama static | 0 | 0 |
| Qwen eager | 8 | 32 |
| FC-Net v2 exact eager | 6 | 0 |
| FC-Net v2 sparse | 20 | 0 |
| FC-Net v2 static | 0 | 0 |

The FC `.item()` calls directly require device-to-host scalar extraction on CUDA. Qwen's variable-length `torch.where` expert selection also requires host-visible output sizes.

This violates the preregistered zero-host-sync protocol. Qwen's only eligible speed path is affected.

**Minimal fix:** Keep archive telemetry and selection decisions in device tensors, use bounded static-shape selection, and implement fixed-shape expert dispatch for decoding. Verify synchronization behavior before admitting the speed comparison.

## R2-8 — Kill gates still accept incomplete and contradictory evidence

**Location:** `train_and_falsify_stage2.py:818–827, 852–938, 940–953, 955–986`

I independently reproduced the supplied passing fixture and all 17 expected rejection cases. Starting from the same passing fixture, the following additional mutations each returned overall **PASS**.

| Mutation | Result |
|---|---|
| Llama graph `decode_steps=validated_steps=16` | PASS |
| FC sparse `decode_steps=validated_steps=1` | PASS |
| Qwen eager `validated_steps=0`, prefill length 1 | PASS |
| Sparse certificate queries reduced from 288 to 1 | PASS |
| Sparse `local_cert_max_ratio=1.1` | PASS |
| Sparse `pruned_token_evals=0` with reported ratio `0.72` | PASS |
| Sparse `all_finite=False` with stale `sparse_all_finite=True` | PASS |
| Qwen `eq_time_train_s=141` | PASS |
| FC equal-work example count reduced to 1 | PASS |
| Missing `fc_static_deep` equal-work FLOPs | PASS |
| Llama graph raw throughput windows all `3000` with stale median `1000` | PASS |
| Device VRAM `7000 MiB` | PASS |

The relative VRAM comparison also adds an undeclared `0.001 MiB` tolerance at line 951.

**Minimal fix:** Validate against the immutable protocol dimensions and recompute derived evidence. Require 4096-token prefill, 128-step coverage, five repetitions, 288 certificate calls, 4,526,720 causal contributions, consistent raw counts and medians, valid slot durations, and complete five-arm work records.

## R2-9 — Equal-work collection remains dependent on the time limit

**Location:** `train_and_falsify_stage2.py:1736–1739, 1748–1760, 818–827`

The partial-batch implementation correctly minimizes the integer work-budget error.

| Arm | Examples | Final batch | Relative error |
|---|---:|---:|---:|
| Llama | 6,176 | 16 | 0% |
| Qwen4 Mini | 10,132 | 4 | 0.00216544% |
| FC Static Deep | 6,934 | 6 | 0.00431855% |
| FC v2 No Comp | 6,709 | 5 | 0.00579724% |
| FC-Net v2 | 6,735 | 15 | 0.00451144% |

However, the loop stops once accumulated train time exceeds `2.5 * slot_seconds` after equal-time closure.

Using the actual runner control flow with a CPU surrogate model and simulated one-second steps, the prescribed 140-second slot produced:

- Equal-time snapshot at 2,240 examples.
- Termination at 5,616 examples.
- `eq_work_examples_actual=None`.
- Required FC Static Deep target of 6,934 examples.

The kill gates can still pass with this ablation's missing work record.

**Minimal fix:** Continue until both checkpoints exist, subject to the external safety deadline. Treat any incomplete required checkpoint as an explicit incomplete-run failure across all five arms.

## R2-10 — Physical VRAM enforcement remains incomplete

**Location:** `train_and_falsify_stage2.py:377–386, 1763–1764, 1784–1785, 1795–1807, 1821, 1843–1847`

The PyTorch allocator fraction is correctly configured before model allocation. Allocated and reserved peaks are checked.

Physical device usage is sampled only at selected phase boundaries. Its measurements are never compared against the 6144 MiB ceiling. The reported `device_used_peak_mib` also excludes decode measurements.

A passing fixture with `device_used_peak_mib=7000` or sparse `device_used_vram_mib=7000` still passes.

Furthermore, the allocator ceiling consumes the entire nominal budget, leaving no explicit allowance for external CUDA allocations.

**Minimal fix:** Reserve allocator headroom, enforce physical device usage during all phases, include decode in the device-level peak, and reject every missing, nonfinite, or excessive measurement.

## R2-11 — Post-exit finalization can certify incomplete or failed runs

**Location:** `run_stage2_gpu.sh:19–25, 40–83, 85–100`; `train_and_falsify_stage2.py:1876–1907, 1910–1932`

The selected-GPU exit trap and 50 MiB boundary substantially improve Round 1 behavior. The finalizer still accepts incomplete evidence.

I exercised the actual Python finalizer with in-memory JSON and intercepted writes.

| Input | Post-exit VRAM | Return code | Overall status |
|---|---:|---:|---|
| Empty JSON object | 2 MiB | 0 | **PASS** |
| Empty `seeds` mapping | 2 MiB | 0 | **PASS** |
| Only seed 370, passing arms | 2 MiB | 0 | **PASS** |
| Missing target FLOPs and an equal-work record | 2 MiB | 0 | **PASS** |
| Passing fixture | 50 MiB | 1 | FAIL |

A timeout after completing seed 370 can therefore cause the shell to preserve a failure exit status while the finalizer writes a passing scientific verdict.

Additional failure paths:

- The trap finalizes any existing output file, including stale results from a prior run.
- A missing JSON file does not force failure after an otherwise successful guard return.
- The finalizer subprocess has no timeout.
- `${CUDA_VISIBLE_DEVICES:-0}` converts explicit empty visibility to GPU 0 before the empty-value check.

**Minimal fix:** Bind results to a unique run identifier, require exactly seeds 370 and 371 and all required protocol metadata, propagate the guarded-process outcome into finalization, reject missing or stale JSON, and bound both exit-check subprocesses.

# 3. Non-Blocking Notes

### N1 — Reproducibility and integrity checks pass

All five entries in `SHA256SUMS` matched before and after testing.

| R4 mode | Receipt | Stdout |
|---|---|---|
| `-I -B` | Byte-identical | Match |
| `-I -O -B` | Byte-identical | Match |
| `-I -B -W error` | Byte-identical | Match |

Verified stdout SHA-256:

`58fa59da9ae7e6ae2e3f09d5c24c49500098ed1e1c714414f18e86fa3f3756b0`

Both Python files contain zero AST `assert` statements. The shell script passes `bash -n`.

The fully read-only environment prevents a Torch dependency from probing writable temporary directories. I used an in-memory `tempfile.tempdir` setting to suppress that probe and captured the reports in memory. No source changes were made.

### N2 — Full-window BF16 validation now exposes the original disagreement

Using seed 370, the hash-verified WikiText validation prefix, 4096-byte prefill, and 128-byte continuation:

| Arm | First 16 | Full 128 | Max logit error | Repeat difference |
|---|---:|---:|---:|---:|
| Llama | 16/16 | **126/128** | 0.0234375 | 0 |
| FC Static Deep | 16/16 | 128/128 | 0.015625 | 0 |
| FC v2 No Comp | 14/16 | **124/128** | 0.0703125 | 0 |
| FC-Net v2 | 16/16 | **124/128** | 0.0625 | 0 |

All 32 FC-Net v2 compiler releases occurred at the correct positions. Both principal arms fail the 99% argmax criterion in this untrained CPU experiment. CUDA behavior remains unverified.

### N3 — Full causal denominator and ordinary forward causality pass

The independent 4K sparse replay produced:

- 256 attention queries and 32 compiler queries.
- Exactly 4,526,720 causal token contributions.
- 579,041 pruned contributions, corresponding to `12.7916%`.
- Zero diagnostic certificate violations.
- Correctly disabled pruning eligibility.

Independent FP64 suffix mutation at length 256 produced exactly zero prefix-logit differences across all five arms and zero FC entropy-row differences. Maximum streaming disagreement across a 75-token prefill and 128-token continuation was below `2.14e-14`.

### N4 — MAC corrections and rollback behavior are substantially improved

Independent CPU operation tracing reproduced the following executed forward MACs at `T=256`.

| Arm | Triangular solve MACs | Executed MACs |
|---|---:|---:|
| Qwen4 Mini | 3,047,424 | 196,902,912 |
| FC Static Deep | 2,031,616 | 265,945,088 |
| FC v2 No Comp | 2,031,616 | 282,656,768 |
| FC-Net v2 | 2,031,616 | 282,697,728 |

Llama's dense execution count is 321,650,688 MACs. The documented triangular estimate remains 279,871,488 MACs.

The rollback helper satisfies Round 1's gradient-clearing requirement. It does discard preexisting gradients instead of restoring their previous contents. Clearing gradients before snapshot capture would make the snapshot boundary unambiguous.

### N5 — Dual-cast and end-to-end safeguards work

I reproduced a BF16 dense–sparse output difference of `0.0078125`. The revised dual-cast bound was `0.00996582`, covering the discrepancy.

I also reproduced a BF16 scaled-LM-head example with perfect argmax agreement and maximum logit error `8192`. The new numerical tolerance correctly disables eligibility.

### N6 — GPU-specific behavior remains unverified

Actual CUDA Graph capture, CUDA RNG restoration, kernel determinism, allocator behavior, physical GPU memory consumption, and the guarded 2400-second execution have not been exercised.

The default output path remains unwritable inside this immutable snapshot. A writable external output path is necessary for a future authorized run.

# 4. Summary Checklist

| Verification dimension | Verdict | Principal reason |
|---|---|---|
| 1. Causal integrity | **FAIL** | Qwen indexer auxiliary-gradient coupling remains. |
| 2. Certified pruning bounds | **FAIL** | Invalid subnormal enclosure, insufficient accumulation allowance, dropped-mass underflow, and incomplete verification. |
| 3. CUDA-Graph static decode soundness and fairness | **FAIL** | Timed outputs escape validation, synchronization remains asymmetric, and shortened records pass. |
| 4. Equal-work, equal-time, MAC and kill-gate accounting | **FAIL** | Time-dependent work abandonment and multiple fail-open evidence checks remain. |
| 5. Host safety, determinism and 3× R4 parity | **FAIL** | CPU reproducibility passes, but physical VRAM enforcement and finalization integrity remain incomplete. |

**Release recommendation: BLOCK the GPU slot.** The corrected receipt and improved regression suite establish meaningful progress, but the remaining counterexamples prevent scientific and resource-safety authorization.
