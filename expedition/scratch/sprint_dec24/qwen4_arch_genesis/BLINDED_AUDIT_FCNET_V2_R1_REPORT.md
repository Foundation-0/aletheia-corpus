VERDICT: FAIL

**Do not authorize the preregistered GPU run yet.** I found blocking mathematical, accounting, validation, and resource-enforcement defects.

All five SHA-256 checks passed. I reproduced the supplied CPU receipt and stdout hash in all three Python modes, with GPU visibility disabled and filesystem writes blocked. Independent adversarial checks exposed failures that the supplied self-test misses. No files were modified and no GPU workloads were run.

# 1. Blocking Bugs

## B1 — FP64 enclosure and error certificate are mathematically unsound

**Location:** `architecture_v2.py:350–356, 389–394, 458–475, 492–510, 595–606`

The Higham allowances assume ordinary relative-error arithmetic. They do not cover underflow in norm computation, overflow in intermediate quantities, or NaN propagation through the enclosure.

I reproduced three finite-input counterexamples on CPU.

| Counterexample | Observed result |
|---|---|
| FP64 `q=(1e-200,0)`, cluster keys `(1,0),(-1,0)` | Returned upper bound `9.88e-324`, actual maximum dot `1e-200` |
| FP64 values containing `(1e-200,0)`, singleton clusters with logits `0,0,-10` | `v_max=0`, dense–sparse error `1.5133e-205`, certified bound `3.1467e-308` |
| FP64 `q=(1e-200,0)`, three clusters each containing keys `(±1e200,0)` | NaN upper bounds, two tokens pruned, output error approximately `0.0419` against bound `0.002` |

The first example fails because `q_norm` underflows to zero. Taking `minimum(u_box,u_ball)` selects the invalid ball enclosure. Two `nextafter` operations cannot repair that error.

The third example is especially dangerous because comparisons against NaN at line 604 evaluate false and can authorize pruning.

**Minimal fix:** Use scaled, outward-enclosed norm calculations, including for `v_max`. Disable an enclosure whenever its arithmetic assumptions are violated. Require finite bounds for every nonempty cluster and finite mass calculations before pruning. On failure, use dense attention and mark certification failed. Account explicitly for underflow in the remaining arithmetic or enforce a proven input domain.

## B2 — The retained-mass denominator is not a rigorous lower bound

**Location:** `architecture_v2.py:584–604`

`m_lb` is computed from ordinary rounded FP64 dot products followed by `logsumexp` and `logaddexp`. No downward error allowance is applied. An overestimated denominator can authorize excessive pruning.

**Reproduced BF16 counterexample**, using 32-dimensional heads:

- Query starts with `(1,1,1,1)` and contains zeros elsewhere.
- Null key starts with `(2^65,-1024,-2^65,1024)`.
- Twenty-four keys form three equal spherical clusters along orthogonal coordinates outside those first four dimensions.
- Null value is zero. Every clustered value is one.

All inputs are exactly representable in BF16.

The exact null dot is zero. The implementation's FP64 matrix multiplication returned `1024`. It consequently pruned eight tokens at `δ=0.001`, although their true probability mass is `8/25=0.32`.

The exact dense and retained-only outputs are `0.96` and `16/17`. Their difference is `0.0188235`, exceeding the reported BF16 certificate of `0.00590625`.

Both numerical implementations returned zero, so comparing their outputs alone failed to expose the error.

**Minimal fix:** Construct a conservative lower bound from retained dot products with explicitly downward-rounded error allowances. A downward-enclosed maximum retained score is sufficient, albeit looser than a rigorously enclosed log-sum-exp. Round dropped mass upward and reject arithmetic outside the proven domain.

## B3 — `certified_bound_ok` does not certify the measured decode or final logits

**Location:** `architecture_v2.py:463–475, 1143–1175`, `train_and_falsify_stage2.py:420–456, 653–678`

The certificate bounds a local attention-value approximation under fixed query and archive inputs. It does not propagate errors through subsequent projections, RMSNorm, recurrent state, compiler releases, or the LM head.

The benchmark tests one random query per prefill archive. It never certifies the actual sequence of decode queries, including compiler queries and live-tail states.

I also reproduced a BF16 model-level example with `certified_bound_ok=True`, perfect argmax agreement, and maximum logit error `8192` after scaling the LM head by `2^20`. This particular example independently failed the pruning threshold.

The preregistration only requires finite logit error, so it currently supplies no meaningful numerical upper bound on final-logit disagreement.

Additionally, the cast allowance covers one output rounding. With BF16 dense and sparse outputs, I reproduced a difference of `0.0078125` against a returned bound of `0.005998535` for a one-dimensional value head.

**Minimal fix:** Validate every actual pruning decision against a rigorous local certificate, including compiler queries. Account for both output casts when comparing rounded outputs. Report local attention certification separately from end-to-end logit error and preregister a numerical logit tolerance if an end-to-end guarantee is required.

## B4 — Token pruning denominator excludes live causal tokens

**Location:** `architecture_v2.py:534–550, 561–564, 1144–1149, 1167–1171`, `train_and_falsify_stage2.py:406–410, 459–461`

`last_total_clustered_tokens` counts only clustered prefill entries. Live tokens participate in attention at every step but contribute nothing to the denominator.

For the prescribed FC-Net v2 benchmark, including both attention layers and the two compiler retrieval heads:

| Quantity | Count |
|---|---:|
| Current denominator | 4,456,448 |
| Missing live-token contributions | 70,272 |
| Correct denominator | 4,526,720 |

A reported pruning ratio of exactly `50%` therefore corresponds to **49.2238%** of valid causal token contributions.

The current gate can falsely pass.

Furthermore, `prune_auto_gate` at `architecture_v2.py:657` is unused. The benchmark performs pruning before computing its eligibility flag, which also omits `certified_bound_ok`.

**Minimal fix:** At every query, accumulate `Hq * self.total_tokens`, including the no-cluster case and chronological remainder. Exclude only the synthetic null entry. Use this denominator throughout telemetry and gate evaluation. Require successful certification for the enable flag.

## B5 — Graph validation covers 16 steps while timing 128

**Location:** `train_and_falsify_stage2.py:541–563, 565–585, 595–605`

This is a demonstrated validation defect.

I tested the actual static decoder bodies on CPU using BF16, seed 370, the verified WikiText validation prefix of 4096 bytes, and the complete 128-byte continuation.

| Arm | Static/eager first 16 | Static/eager full 128 |
|---|---:|---:|
| `llama` | 16/16 | **126/128** |
| `fc_static_deep` | 16/16 | 128/128 |
| `fc_v2_no_comp` | 14/16 | 124/128 |
| `fc_net_v2` | 16/16 | **124/128** |

Both principal graph arms would pass the existing prefix check and fail the full-window 99% requirement in this CPU experiment.

These are untrained CPU results. They establish the inadequacy of the validation procedure, without establishing CUDA-specific drift.

**Minimal fix:** Set `n_chk = decode_steps`. Validate all 128 outputs and positions after restoring the baseline state, including every compiler release. Reject any nonfinite logits. Require actual successful graph capture on GPU and verify repeatability across restored windows.

## B6 — Strict causal-loss claim fails for Qwen router auxiliary loss

**Location:** `architecture_v2.py:1525–1531, 1590–1595`

Qwen's load-balancing loss multiplies whole-batch/whole-sequence mean expert assignments by whole-batch/whole-sequence mean routing probabilities.

Consequently, a future token's expert assignment influences the gradient of an earlier token's router logits.

I reproduced this by changing only the second half of a 20-token MoE input. The first output stayed identical, while the maximum prefix auxiliary-gradient difference was `0.00468322`.

This is a standard global load-balancing objective, but it violates the requested strict loss-level causality. I found no corresponding forward-logit leak.

**Minimal fix:** Compute the balancing statistic independently at each position across batch elements, or use causal cumulative routing statistics. Keep the ordinary next-token supervision separate from the auxiliary-causality assertion.

## B7 — Reused chronological archives can retain future or previous-sequence tokens

**Location:** `architecture_v2.py:378–409`

`build_prefill_clusters()` clears the tail but leaves existing clustered tensors intact when chronological mode is requested with a new prefix shorter than `block_size`.

**Reproduced counterexample:** Build a 16-token chronological archive containing unit values, then rebuild it with one zero-valued token. A zero query returned `0.8888889` instead of zero. The archive reported one total token while retaining sixteen old clustered tokens.

This affects the optional chronological path. The standard fresh spherical-archive benchmark avoids this particular condition.

**Minimal fix:** Reset every cluster tensor, count, bound, telemetry field, and `v_max` to its null-only initial state at the start of every rebuild. Require matching key and value sequence lengths.

## B8 — Kill gates accept invalid evidence and concealed NaNs

**Location:** `train_and_falsify_stage2.py:726–792, 1197–1217`

I constructed a passing five-arm fixture and mutated individual fields independently.

| Mutation | Returned overall status |
|---|---|
| Llama evaluation VRAM = NaN | **PASS** |
| Qwen eager throughput = NaN | **PASS** |
| FC sparse throughput = NaN | **PASS** |
| FC sparse peak VRAM = NaN | **PASS** |
| Llama graph capture flag = `False` | **PASS** |
| Qwen eager finite-output flag = `False` | **PASS** |
| Missing teardown allocation field | **PASS** |
| Copy accuracy = positive infinity | **PASS** |
| Sparse `certified_delta=0.1` | **PASS** |
| Nonempty dead-tensor list with stale integrity pass flag | **PASS** |

Python's ordinary `max()` can conceal a NaN depending on argument order. Missing teardown evidence defaults to zero. Several integrity and capture fields are trusted or ignored.

The existing negative tests start from a fixture whose speed/quality gates already fail, making several rejection tests inconclusive.

**Minimal fix:** Validate all required fields individually before aggregation. Require finite, correctly ranged metrics, positive throughputs, explicit graph capture, `δ=1e-3`, complete validation coverage, empty dead-tensor lists, genuine Boolean flags, and explicitly present zero teardown bytes. Start adversarial tests from a verified all-gates-passing fixture.

## B9 — Executed MAC ledger omits both triangular solves

**Location:** `architecture_v2.py:149–169, 2052–2096`

Each recurrent chunk executes two unit-lower-triangular solves. Their multiply-accumulate work is absent from `exec_macs`.

I independently traced the CPU tensor operations at `T=256`. Counting the triangular solves by their mathematical multiply-accumulate work gives:

| Arm | Reported exec MACs | Missing solve MACs | Corrected count |
|---|---:|---:|---:|
| `qwen4_mini` | 193,855,488 | 3,047,424 | 196,902,912 |
| `fc_static_deep` | 263,913,472 | 2,031,616 | 265,945,088 |
| `fc_v2_no_comp` | 280,625,152 | 2,031,616 | 282,656,768 |
| `fc_net_v2` | 280,666,112 | 2,031,616 | 282,697,728 |

Llama's executed attention also assumes exactly triangular work despite relying on backend-selected SDPA kernels. A dense implementation would add 41,779,200 MACs relative to the stated count.

The algorithmic counts at 256 are consistent with the chosen mathematical accounting convention.

**Minimal fix:** Add `layers * heads * chunks * chunk_size * (chunk_size-1) * head_dim` for the two solves. Account for padded chunks. Specify the SDPA backend and distinguish mathematical, kernel-estimated, and measured hardware work.

## B10 — Equal-work snapshots exceed the exact preregistered budget

**Location:** `train_and_falsify_stage2.py:1316–1341, 1422–1423`

The harness snapshots the first completed batch crossing the FLOP target.

For the exact target of `10,370,917,859,328` algorithmic FLOPs:

| Arm | Snapshot examples | Budget overshoot |
|---|---:|---:|
| `llama` | 6,176 | 0% |
| `qwen4_mini` | 10,144 | 0.12060% |
| `fc_static_deep` | 6,944 | 0.13989% |
| `fc_v2_no_comp` | 6,720 | 0.15815% |
| `fc_net_v2` | 6,736 | 0.01034% |

Exact equality is impossible with these fixed per-example charges and integer example counts.

Training also terminates at the time limit regardless of whether the work checkpoint was reached.

**Minimal fix:** Preregister an explicit work-budget tolerance and rounding rule, use a partial final batch when necessary, and enforce the rule against actual recorded work. Keep equal-work collection independent of the equal-time stopping condition.

## B11 — Equal-time rollback restores checkpoint weights only

**Location:** `train_and_falsify_stage2.py:1282–1326, 1346–1364`

The prospective step advances the data RNG, performs backward propagation, mutates optimizer state and model weights, and only then checks for timeout.

On overshoot, the code selects the old CPU model snapshot. It does not restore the optimizer, RNG, gradients, or live model immediately.

The subsequent evaluation does reload the selected weights, so I found no direct contamination of the reported checkpoint from the rejected update. The stronger clean-rollback claim is false.

The early stopping rule `train_only_s + max_step_s > slot_seconds` also lets an unusually slow earlier step shorten the usable training slot.

**Minimal fix:** Restore model, optimizer, relevant RNG states and counters, and clear gradients on rejection. Remove the worst-ever-step stopping heuristic. Reject nonfinite gradient norms before `opt.step()`.

## B12 — Decode timing and speed gate use inconsistent measurement protocols

**Location:** `train_and_falsify_stage2.py:386–415, 536–563, 776–783`

Eager and sparse timing includes a host-synchronizing `.argmax().item()` on every token. Graph timing keeps argmax outputs on-device and synchronizes only at window boundaries.

This disadvantages Qwen's only eligible decode path. The eager first repetition also includes extra instrumentation.

The speed gate additionally includes Llama eager throughput, although the preregistered denominator specifies `max(llama_graph, qwen4_eager)`.

**Minimal fix:** Preload identical continuation tensors and retain argmax results on-device for every throughput measurement. Synchronize at the same window boundaries and collect latency diagnostics separately. Implement the preregistered speed expression exactly.

## B13 — VRAM limit and post-exit integrity are incompletely enforced

**Location:** `run_stage2_gpu.sh:12, 19–49`, `train_and_falsify_stage2.py:1344–1384, 1457–1472`

The harness checks peak PyTorch **allocated** memory after operations complete. It has no enforceable 6144 MiB allocator ceiling and does not include all reserved or external CUDA allocations.

Additional failure paths include:

- `set -e` skips the post-exit VRAM check after an OOM, timeout, or other guarded-process failure.
- `head -n 1` checks only the first physical GPU.
- The final `nvidia-smi` invocation is outside the guarded timeout.
- The JSON kill-gate verdict is persisted before the shell checks physical post-exit VRAM.
- Failed scientific gates still allow normal process exit.
- The default output JSON cannot be written inside this read-only snapshot.

**Minimal fix:** Apply an allocator ceiling before GPU model allocation with appropriate headroom, monitor reserved and device-level memory, and fail immediately on violations. Use a bounded exit trap that preserves the original failure status, checks the selected GPU, and finalizes the overall verdict only after teardown. Validate output-path writability before starting training.

# 2. Non-Blocking Findings / Tightening Notes

**N1 — FC causal masks and compiler indexing are correct.**  
`architecture_v2.py:750–763, 893–924, 1095–1117, 1144–1175`

I independently mutated suffixes at length 256. All five arms produced exactly unchanged FP64 prefix logits. FC attention entropy rows, prefix keys, and compiler inputs were also unchanged. The `0.005` coefficient and averaging across attention layers are correct. Whole-sequence scalar losses naturally change when suffix terms change.

**N2 — The supplied entropy test checks logits instead of entropy.**  
`train_and_falsify_stage2.py:905–913`

`ent_prefix_leak` measures a logits difference. Expose and compare per-token entropy contributions directly. My independent entropy checks passed.

**N3 — Normal spherical clustering is prefix-safe.**  
`architecture_v2.py:411–450, 1056–1084, 1144–1145`

The spherical K-means path fits the supplied prefill prefix only. Later steps append to the live tail. Training and ordinary parallel evaluation do not consult these fitted clusters. Empty-cluster masking and variable-cardinality counting are structurally correct.

**N4 — FP64 streaming parity is strong.**  
`architecture_v2.py:1003–1183, 1622–2004`

Independent 75-token prefill and 128-step continuation tests gave maximum FP64 eager-versus-parallel error below `2e-14` across all five arms. Static snapshot restoration reproduced outputs exactly. BF16 parity requires the separate full-window checks in B5.

**N5 — No obvious stale-address graph defect found.**  
`architecture_v2.py:1707–1750, 1940–2004`

Both decoders retain persistent buffers, update positions in place, and restore captured state through `copy_`. FC selects the release graph using the advancing host counter. Warmup stream dependencies are present. Actual capture compatibility, workspace behavior, and 8 GiB `sm_86` fit remain unverified without GPU execution.

**N6 — Parameter counts match. Baseline tuning remains unproven.**  
`architecture_v2.py:951–970, 1257–1265, 1570–1572`, `train_and_falsify_stage2.py:1253–1257, 1298–1300, 1425–1428`

All five parameter counts reproduce, with maximum deviation `0.0303237%`. The runtime guard permits `0.5%`, substantially looser than the design. Llama RoPE offsets and cache masks are correct. Qwen's internal linear layers largely use default initialization, and its expert dispatch uses Python loops and dynamic indexing. These choices warrant baseline sensitivity measurements.

**N7 — The advertised KV sizes are idealized.**  
`architecture_v2.py:433–450, 555–558, 617–628`, `FC_NET_V2_DESIGN_AND_PREREG.md:10–14`

The archive stores padded FP64 keys and values. In my untrained 4K BF16 FC-Net v2 test, the two archive KV tensors occupied approximately **104.60 MB**, excluding metadata and clones. Logical token pruning does not release those resident tensors. The claimed `<=2.1 MB` pruned cache is not implemented.

**N8 — CPU determinism and invocation hygiene pass.**  
`run_stage2_gpu.sh:8–25`, `train_and_falsify_stage2.py:803–808`

Both Python files contain zero AST `assert` statements. The launcher uses `-I -B`, exports `PYTHONDONTWRITEBYTECODE=1`, and correctly invokes the heavy-pool, GPU-idle, 12 GiB host-memory, 2400-second guard. GPU deterministic algorithms are not enabled by the training entry point.

**N9 — Hardware convergence claims remain external to this snapshot.**  
`FC_NET_V2_DESIGN_AND_PREREG.md:16–18`, `architecture_v2.py:230–254`

The rigid-clock diagnostic reproduces the stated `+3` slack. The supplied implementation does not contain the cited PCIe pipeline, `cp.async` kernels, or Latest-Plan Pooling implementation. Their reported hardware results cannot be independently validated from these six files.

# 3. Summary Checklist

| Review dimension | Verdict | Principal reason |
|---|---|---|
| 1. Causal integrity and streaming parity | **FAIL** | Qwen auxiliary gradient coupling, stale chronological rebuild, BF16 disagreement |
| 2. Certified pruning and accounting | **FAIL** | Reproduced invalid numerical bounds and inflated pruning denominator |
| 3. CUDA-Graph decode correctness and fairness | **FAIL** | Incomplete parity coverage and inconsistent timing |
| 4. Equal-work, equal-time, MAC and baseline fairness | **FAIL** | Missing solve MACs, budget overshoot, incomplete rollback and fail-open gates |
| 5. Host safety, hygiene and determinism | **FAIL** | No hard VRAM ceiling and incomplete failure-path teardown enforcement |

**Release recommendation:** Block the GPU slot pending correction and independent rerun of the adversarial CPU tests, followed by a separately authorized GPU capture and resource-safety smoke test.
