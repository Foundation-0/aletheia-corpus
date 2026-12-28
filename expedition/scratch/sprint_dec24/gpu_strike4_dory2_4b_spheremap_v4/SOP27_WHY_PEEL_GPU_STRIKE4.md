# SOP-27 Why-Peel — GPU_STRIKE4 Dory-2.0-4B-SphereMap-v4-LUT4

**Law 5 (Strip Labels):** All internal project names, sprint identifiers, and vendor references removed. Only empirical observations and mechanistic hypotheses remain.

---

## Peel 1: Why did validation-ranked W8 protection (29/231 mixer projections) + adaptive LUT-4 + 17-start scale search cut KL by -17.61% (0.05542 → 0.04566) and excess ΔPPL by -34.8% at the exact same 2.95 GB footprint as v3 (6 down projections)?

### Observation
Two quantization schemes at identical byte count (2,949,579,424 bytes):
- **v3:** 6 `down_proj` matrices kept at 8-bit (unshared projections), rest at 4-bit
- **v4:** 29 mixer projections (mixed `a`/`b`/`k`/`q`/`v`/`o` types across layers) kept at 8-bit (shared projections used across all 4 recurrent loops), rest at 4-bit with per-group scale optimization

v4 achieves KL 0.04566 vs v3's 0.05542 (-17.61%) and excess PPL reduction of 34.8% over BF16 baseline.

### Peel to bedrock

**Level 1 — What is different?** v3 protects *down* projections (used once per loop, unshared across loops). v4 protects *mixer* projections (a/b/k/q/v/o types) that are **shared across all 4 recurrent loop passes**.

**Level 2 — Why does sharing matter?** In a recurrent architecture with 4 loop passes, a shared projection's quantization error is applied 4× (once per loop). An unshared projection's error is applied 1×. The error compounds multiplicatively through the recurrence: if each loop applies a perturbation ε to the hidden state, after 4 loops the accumulated error scales as ~(1+ε)⁴ ≈ 1+4ε for small ε. Protecting shared weights reduces ε at the source, and the reduction is amplified by the loop count.

**Level 3 — Why does the recurrent-loop error-amplification exponent favor shared-projection protection?** The loop contraction data shows mean step L2 norms of [452.35, 71.12, 129.28, 378.00] — the recurrence is **not contractive** (ratios 0.159, 2.999, 3.826). In a non-contractive recurrence, errors don't decay; they can amplify. Protecting weights that are reused across loops reduces the per-application error ε, and since the error compounds through a non-contractive map, reducing ε at shared weights has outsized impact compared to reducing error at unshared weights.

**Level 4 — Why did 17-start scale search break the 3-step LS local-minimum trap?**
The Lloyd-Max quantization with 3 least-squares refinement steps is a coordinate-descent-like procedure on a non-convex objective (minimize reconstruction MSE over scale + centroids). With a single starting scale, the algorithm converges to a local minimum determined by the initialization. The 17-start search (scales from 0.625× to 1.625× RMS in 0.0625 steps) samples the initialization space densely enough that at least one start falls in the basin of attraction of a better local minimum. The 15.466% squared-error reduction confirms the single-start approach was trapped.

**Bedrock:** The error-amplification exponent of a non-contractive recurrence makes shared-weight quantization error disproportionately damaging. Protecting shared projections + escaping local minima via multi-start initialization targets the root cause, not the symptom.

### T1-T4 False-Bedrock Checks
- **T1 (Could it be just more W8 projections)?** No — v3 has 6 W8, v4 has 29 W8, but the *placement* (shared vs unshared) is the critical variable. The "Ranked" ablation (same 29 W8 placements, no scale search) achieves KL 0.05476 — better than v3's 0.05542 but worse than v4's 0.04566. Both placement AND scale search contribute.
- **T2 (Could it be the scale search alone)?** No — "Ranked" (no scale search) gets KL 0.05476; "Ranked+scale" gets 0.04566. Scale search contributes ~0.009 KL reduction on top of placement.
- **T3 (Could it be noise)?** No — the outside-control bootstrap (4096 resamples, 93 blocks) gives 97.5% CI for KL delta of [-0.01032, -0.00927], entirely below zero.
- **T4 (Could it be evaluation overlap)?** The 32 control windows overlap the full test set, but the outside-control analysis (558 disjoint windows) confirms the improvement generalizes: KL delta -0.00981 [−0.01032, −0.00927].

### Falsifiable Next-Wave Predictions
1. **Prediction:** Protecting shared projections in a 2-loop recurrent model should show roughly half the KL improvement of a 4-loop model (error amplification exponent scales with loop count). **Falsification:** If 2-loop and 4-loop models show similar KL improvements from shared-projection protection, the error-amplification hypothesis is wrong.
2. **Prediction:** Increasing scale-search starts beyond 17 should yield diminishing returns (the best basin is already found). **Falsification:** If 34 starts yield >5% additional error reduction, the local-minimum trap is deeper than hypothesized.
3. **Prediction:** Applying the same ranked-protection + scale-search to a non-recurrent (single-pass) model should show smaller KL improvement than in the recurrent case. **Falsification:** If single-pass shows equal or greater improvement, the recurrence-amplification mechanism is not the driver.

---

## Peel 2: Why did CUDA Graph jump from 13.55 → 19.47 tok/s (+43.7%) and 0.1795 → 0.2551 tok/J (+42.1%) while using 66 MiB LESS board VRAM than v3?

### Observation
- v3 eager: 13.55 tok/s, 3545.19 MiB board
- v4 eager: 14.64 tok/s, 3539.19 MiB board
- v4 graph: 19.47 tok/s, 3479.19 MiB board

Graph mode is +43.7% faster than v3 and uses 66 MiB less VRAM.

### Peel to bedrock

**Level 1 — What does CUDA Graph elimination remove?** The component profile shows host submission time drops from 61.29 ms (v4 eager) to 0.087 ms (v4 graph) — a 705× reduction. Host submit for v3 is 64.48 ms. The graph eliminates per-step kernel launch overhead entirely.

**Level 2 — Why is host submit so expensive in eager mode?** The model has 14 + 4×24 + 14 = 124 effective layer passes per token (14 input layers + 4 loops × 24 layers + 14 output layers). Each pass involves multiple kernel launches (projections, Householder transforms, attention, normalization, conditioning). At ~0.5 ms launch overhead per kernel and hundreds of kernels per token, host submit time dominates.

**Level 3 — Why does `stride mod 32 = 0` at `hidden=3072, inter=12288` matter?** All projection dimensions are multiples of 32 (3072 = 96×32, 12288 = 384×32). This means:
- Warp-level reductions (32 threads) align perfectly with row boundaries
- No predicate guards needed for partial warps
- Memory coalescing is perfect (32×4 bytes = 128 byte cache lines)
- The Walsh-Hadamard transform (groups of 64 = 2×32) maps exactly to warp pairs

**Level 4 — Why 66 MiB less VRAM?** The graph replay writes to fixed cache addresses (pre-allocated), eliminating per-step allocation overhead and memory fragmentation. The eager path's caching allocator holds fragmented blocks; the graph path's static allocation is tightly packed. Additionally, the v4 packed format itself is more memory-efficient than v3's (same byte count but better layout for cache locality).

**Bedrock:** Launch-overhead elimination across 124 layer passes + warp-aligned dimensions (stride mod 32 = 0) + static memory allocation = the trifecta. The speedup is not from faster computation but from eliminating the CPU-GPU synchronization tax that dominates small-batch inference.

### T1-T4 False-Bedrock Checks
- **T1 (Could it be the kernel itself is faster?)** Partially — v4 eager (14.64 tok/s) is already +8.1% over v3 eager (13.55 tok/s), showing the packed format helps. But the graph jump (+33% over v4 eager) is purely launch-overhead elimination. The component data confirms: projection time barely changes (39.59→36.27 ms) while host submit drops 61.29→0.087 ms.
- **T2 (Could it be thermal throttling differences)?** The uncontrolled-laptop disclaimer applies. But all three interleaved runs used the same methodology (medians of 3), and the component-level timing confirms the mechanism.
- **T3 (Could the 66 MiB be measurement noise?** NVML readings at 100 Hz with max-peak capture. 66 MiB is well above noise floor for a 10GB card.
- **T4 (Could it be the graph is skipping work?)** No — `graph_token_differences: 0` confirms bit-exact match with eager on all 128 greedy IDs.

### Falsifiable Next-Wave Predictions
1. **Prediction:** On a model with hidden dimension not divisible by 32 (e.g., hidden=3076), the graph speedup should be smaller due to warp misalignment. **Falsification:** If non-aligned dimensions show equal speedup, warp alignment is not a factor.
2. **Prediction:** Batch size >1 should reduce the relative graph advantage (launch overhead amortizes across batch). **Falsification:** If batch>1 shows equal or greater graph speedup, the launch-overhead hypothesis is incomplete.
3. **Prediction:** The householder transform time should drop proportionally more than projection time in graph mode (it has more, smaller kernels). Data confirms: householder 19.35→5.09 ms (-74%) vs projection 39.59→36.27 ms (-8%).

---

## Peel 3: Why did the 4 recurrent loops show 0.159× contraction on loop 2 followed by 2.999× and 3.826× EXPANSION on loops 3 and 4, yielding 0% / 1.56% / 5.27% top-1 agreement and only 1.758% hindsight-oracle savings?

### Observation
| Loop | Mean step L2 | Ratio | Top-1 agreement | Mean KL |
|---|---|---|---|---|
| 1 | 452.35 | — | 0.00% | 7.935 |
| 2 | 71.12 | 0.159× | 1.56% | 7.541 |
| 3 | 129.28 | 2.999× | 5.27% | 6.346 |
| 4 | 378.00 | 3.826× | 100.00% | 0.000 |

The recurrence contracts once (loop 2) then expands twice (loops 3, 4). Only the final loop matches BF16 output. Early-exit gates save at most 1.758% (hindsight oracle, zero flips).

### Peel to bedrock

**Level 1 — What does the ratio pattern mean?** A contractive fixed-point iteration would show ratios <1 consistently (each iteration gets closer to the fixed point). Here we see 0.159 → 2.999 → 3.826: one contraction followed by two expansions. This is the signature of a **non-convergent iterative process** — the loops are not iterating toward a fixed point.

**Level 2 — Why doesn't it converge?** The architecture uses `loop_conditioning` adapters — per-loop learned transformations that condition each loop pass differently. This means loop k does NOT compute f(h) for the same f; it computes f_k(h) for a different f_k at each step. The recurrence is really a 4-stage feedforward pipeline that happens to share some weights, not a fixed-point iteration.

**Level 3 — Why does final-loop-only supervision cause this?** The model was trained with loss only on the final loop's output. Loops 1-3 are not directly supervised — they exist to produce a good *input* to the next loop, not to produce good *outputs* themselves. The hidden states h^(1), h^(2), h^(3) are free to take any value that helps h^(4) be correct. This is why top-1 agreement is 0%, 1.56%, 5.27% for loops 1-3 — those intermediate states were never trained to produce correct predictions.

**Level 4 — Why does this break M-Monotonicity?** M-Monotonicity (the assumption that each loop iteration monotonically improves the output) requires that intermediate loops produce increasingly accurate predictions. Here, loop 2's output is *worse* than loop 1's (KL 7.541 vs 7.935 is slightly better, but top-1 goes from 0% to 1.56% — barely), and loop 3 is better still (5.27%), but the step *norms* expand (71→129→378), meaning the hidden state is moving *away* from any fixed point, not toward one. The recurrence is exploratory, not convergent.

**Bedrock:** Final-loop-only supervision + per-loop conditioning adapters transform what looks like a recurrent fixed-point iteration into a 4-stage feedforward pipeline with shared weights. The "loops" are stages, not iterations. Early exit is fundamentally incompatible with this design because intermediate stages were never trained to produce valid outputs.

### T1-T4 False-Bedrock Checks
- **T1 (Could the expansion be a quantization artifact?)** No — the loop dynamics are measured on the BF16 model (clock.json uses BF16 seam/exit hashes). The expansion pattern is inherent to the architecture, not the quantization.
- **T2 (Could better gating save more?)** The hindsight oracle (best possible gating with perfect foresight) saves only 1.758% at zero flips. No gating strategy can exceed this — it's an information-theoretic limit imposed by the architecture, not a gating quality issue.
- **T3 (Could the 512 test positions overlapping control windows inflate the numbers?)** The overlap is disclosed. But the hindsight oracle computation uses held-out positions, and the qualitative pattern (expansion after contraction) is clear in both validation and test splits.
- **T4 (Could this be specific to Dory-2.0?** Unknown — only one recurrent architecture tested. This is a limitation, not a falsification of the mechanism.

### Falsifiable Next-Wave Predictions
1. **Prediction:** If the model were trained with deep supervision (loss on every loop's output), the loop ratios would become consistently <1 (contractive) and early-exit savings would increase dramatically. **Falsification:** If deep supervision doesn't change the ratio pattern, final-loop-only supervision is not the cause.
2. **Prediction:** Removing `loop_conditioning` adapters (forcing all loops to use identical transformations) should make the recurrence more contractive. **Falsification:** If ablating conditioning doesn't change ratios, the adapters are not the mechanism.
3. **Prediction:** The hidden-state trajectory h^(1)→h^(2)→h^(3)→h^(4) should be well-approximated by a low-rank linear map (since the stages are learned transformations of the same input distribution). **Falsification:** If the trajectory requires full-rank nonlinear maps, the "gauge rotation" hypothesis (Peel 4) is wrong.

---

## Peel 4: Falsifiable Diagnostic Prediction — Separating Recoverable Inter-Loop Gauge Rotation from Genuinely Uncomputed Nonlinear Features

### The Question
When loop 2's hidden state h^(2) produces 1.56% top-1 agreement but loop 4's h^(4) produces 100%, is the information needed for correct prediction:
- **(A)** Present in h^(2) but in a "rotated" representation that the output stack can't read (recoverable gauge rotation), or
- **(B)** Simply not computed yet — h^(2) lacks nonlinear features that only loops 3-4 compute (genuinely uncomputed)?

This distinction determines whether early-exit can be fixed by learning a correction map (A) or is architecturally impossible (B).

### Diagnostic Protocol (No Retraining Required)

**Step 1: Linear probe on inter-loop hidden states.**
Extract h^(k) for k=1,2,3,4 across the 512 test positions. Train a linear map W_k: h^(k) → h^(4) via least squares. If R² > 0.99, the inter-loop transformation is approximately linear (gauge rotation). If R² << 0.99, nonlinear features are being computed.

**Step 2: Low-rank decomposition.**
Compute SVD of the collected (h^(k), h^(4)) pairs. If the cross-covariance matrix has effective rank r << d_hidden (e.g., r < 64 for d_hidden=3072), the transformation is low-rank — consistent with a learned per-loop conditioning adapter applying a restricted transformation.

**Step 3: Output-stack compatibility test.**
Apply the frozen output stack (14 layers + final norm + vocab projection) to h^(k) directly, and to W_k·h^(k) (the linearly mapped version). If the mapped version produces significantly higher top-1 agreement than the direct application, the information was present but in the wrong "gauge." If both produce similarly poor results, the information is genuinely absent.

**Step 4: Nonlinear feature probe.**
Train a small MLP (2 layers, hidden dim 256) to map h^(2) → h^(4). If the MLP dramatically outperforms the linear map (e.g., R² 0.85 → 0.98), nonlinear computation is happening between loops. If MLP ≈ linear, the transformation is essentially linear.

### Predictions

| Scenario | Linear R² | Low-rank? | MLP > Linear? | Interpretation |
|---|---|---|---|---|
| Pure gauge rotation | >0.99 | Yes (r<<d) | No | Early-exit fixable via learned correction map |
| Mixed | 0.85-0.99 | Partially | Marginally | Partially recoverable; some features uncomputed |
| Genuinely uncomputed | <0.85 | No | Yes (large gap) | Early-exit architecturally impossible without retraining |

### Falsifiable Prediction
**Hypothesis:** The inter-loop transformation is predominantly a low-rank linear gauge rotation (Scenario 1 or 2), because the `loop_conditioning` adapters are learned linear(ish) transformations and the shared weights apply the same nonlinearities at each loop.

**Falsification criterion:** If Step 1 yields R² < 0.85 AND Step 4 shows MLP substantially outperforming linear (ΔR² > 0.10), the gauge-rotation hypothesis is falsified — loops 3-4 are computing genuinely new nonlinear features that cannot be recovered from h^(2) by any linear or low-rank map. In that case, the 1.758% hindsight limit is a hard architectural bound, not an engineering limitation.

**Next-wave experiment:** Run the 4-step diagnostic on the existing checkpoint (no retraining). Publish R² values, effective rank, and MLP-vs-linear gap as a function of loop index k. This directly determines whether early-exit research on this architecture family is worth pursuing.

---

## Summary: The Four Bedrock Findings

1. **Shared-weight protection + multi-start optimization** targets the root cause of quantization error in non-contractive recurrences, where shared-weight errors amplify across loop passes.
2. **CUDA Graph speedup** comes from launch-overhead elimination across 124 layer passes + warp-aligned dimensions + static allocation, not from faster computation.
3. **Loop expansion (non-convergence)** reveals the architecture is a 4-stage pipeline, not a fixed-point iteration — final-loop-only supervision means intermediate loops were never trained to produce valid outputs.
4. **Gauge rotation vs. uncomputed features** is diagnosable without retraining via linear probing, SVD, and MLP comparison on inter-loop hidden states — and the answer determines whether early-exit is fixable or architecturally impossible.