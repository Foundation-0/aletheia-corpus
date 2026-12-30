# VERDICT: KILLED_STAGE1

**The frozen runner rejected the BF16 teacher before search.** The guarded process exited 1 with [`ValueError: base weight payload drift`](checks_gpu/stage.stderr). Neither rotated arm ran a proposal. No held-out rows were scored. This verdict closes the attempt under the all-gates rule. The relative performance of RSI, random search and unrotated LUT4 remains unknown. The runner emitted no decision.

## Input failure and initial SOP-25 / SOP-27 diagnosis

The [config](stage1_c.json) pins LiquidAI/LFM3-1.7B revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. The file size (3,457,635,448 bytes), safetensors header digest and six metadata hashes matched. The full file digest failed.

| Identifier | Value |
|---|---|
| Frozen `base.weight_sha256` and shared Xet blob name | `2b9d5a54a773ac33ffd53bd50baf170ebeb718cd94ea271a8ef4c89a01b582f5` |
| SHA-256 of the bytes, confirmed by sha256sum and Python hashlib | `135922caef64e81e52af88ede8b7c3ddaa9d6da220a9737fb3065275dbfb4330` |
| SHA-256 of the header | `60682abe5f8219f359542a3c9355f81a1a871022444e83e827392c9ef0cf04bd` |

**Why the CPU scaffold passed.** The [dry run](pilot_c_stage1.py#L390) calls `model_pins()` with its default `full=False`. The [stage](stage1_runtime.py#L334) calls `model_pins(full=True)`, which additionally [hashes every byte](pilot_c_stage1.py#L85). That check precedes output directory creation, model loading and the exception handler that writes a kill receipt.

**Why the pin differs.** The [snapshot link chain](checks_gpu/payload.log) goes through a repository blob named for the observed SHA-256 to a shared blob named for the frozen value. The [installed cache implementation](checks_gpu/cache_layout.log) uses Xet hashes for that final path. The [earlier SphereMap source manifest](../../gpu_strike20_gauss_seidel_deconv/deliverable/pins.json#L15) independently records the observed SHA-256. This supports a mix-up between the cache identifier and file digest. The evidence does not establish who selected the pin or any effect of rotation on quality.

**Discriminating check for a future preregistration.** Independently validate the revision's published weight digest against the bytes, record the Xet identifier separately, then require the full payload check in CPU preflight. The current digest mismatch is reproducible without CUDA. Changing a pin requires a separately authorized preregistration. The frozen files and cached teacher were left unchanged.

## Search and held-out evidence

A dash means unmeasured throughout. There were zero calibration evaluations. No packed models, angles or search trace were produced under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1/`. The directory was absent before and after execution.

| Calibration condition | Token-weighted forward KL | Proposals evaluated | Accepted proposals | Final 16 angles (π/16 units) |
|---|---:|---:|---:|---|
| Unrotated LUT4, T = I | — | N/A | N/A | N/A |
| Fixed signs and H₆₄/8, θ = 0 | — | N/A | N/A | Initial vector only, 16 zeros |
| rot_rsi | — | 0/64 | — | — |
| rot_random | — | 0/64 | — | — |

The fixed Hadamard-plus-sign gain would be KL(I) − KL(θ = 0). The additional Givens gain for each search would be KL(θ = 0) − KL(best angles). Neither component can be estimated. There is no basis for calling a win, tie or loss.

| Study | Scored | rot_rsi KL | rot_random KL | unrotated_lut4 KL | BF16 teacher NLL | rot_rsi NLL | rot_random NLL | unrotated_lut4 NLL |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| GSM8K | 0/96 | — | — | — | — | — | — | — |
| ARC-C | 0/96 | — | — | — | — | — | — | — |
| C4 en | 0/96 | — | — | — | — | — | — | — |

| Study | ΔKL random | [49] random | ΔNLL random | ΔKL unrotated | [49] unrotated | ΔNLL unrotated | gⱼ |
|---|---:|---:|---:|---:|---:|---:|---:|
| GSM8K | — | — | — | — | — | — | — |
| ARC-C | — | — | — | — | — | — | — |
| C4 en | — | — | — | — | — | — | — |

Deltas are control minus RSI in nats, averaged equally across rows. Both controls use the same 2,000 paired resamples per study, with zero-based sorted bound [49]. Each gⱼ is the smaller ΔKL. **Macro ΔKL is undefined.** Promotion requires its three-study mean ≥ 0.0002, all six gains and bounds > 0 and all six ΔNLL ≥ 0.

## Post156, lineage and cold reload

Offline CPU [`zoo_replay_c.py --measured`](checks_gpu/measured.stderr) exited 1 at missing `decision.json`. None of the six CAT comparisons, TURTLE score, applicable positive count, vetoes, label, effective lineages or lineage verdict exists. The required score ≥ 0.18, ≥ 3 applicable positives, zero vetoes, `supported` label and `accepted` study lineage remain unverified. [Post156 fixtures](checks_gpu/fixtures.json) reproduced their pinned synthetic result byte for byte.

The [CPU GSM8K study loader](checks_gpu/cold.stderr) exited 1 at missing `freeze.json` before any computation. The [independent inventory](checks_gpu/cold_reload.json) found none of the three packed safetensors, angle metadata or study receipts. Decoded-weight equality, frozen S₁₆ parity and CPU/GPU study deltas therefore remain unverified. Both CPU entry points used the specified venv with `-I -B`, CUDA hidden, HF offline and bytecode disabled.

## Math, invariance and latency

The [CPU dry run](checks_gpu/dry.json) reproduced the pinned bytes, including zero shared 64-byte fragments across the checked input partitions. A [separate CPU fixture](checks_gpu/synthetic_math.json) exercised the frozen math gate on four sign draws using a repeated synthetic 17×128 matrix and checked Torch decode against NumPy before and after relabeling. These values cannot certify the unbuilt models.

| Check | Required | Frozen arms | Synthetic CPU fixture |
|---|---:|---:|---:|
| ‖TᵀT − I‖∞ | < 1e−6 | — | 3.558698076022729e−16 |
| FP32 normalized identity error | ≤ 1e−5 | — | 4.444307493932039e−7 |
| Dense inverse-fold normalized error | ≤ 1e−5 | — | 6.615238820044262e−7 |
| SwiGLU noncommutation max absolute difference | > 0 | — | 1.6439082622528076 |
| S₁₆ decoded weight max absolute difference | bitwise, 0.0 | — | 0.0 |
| S₁₆ logit max absolute difference | bitwise, 0.0 | — | 0.0 (dry run) |
| Finite teacher and packed state | true | — | N/A |

| Arm | Median 128-token forward (s) | Forward throughput ratio | Median cached decode (s) | Cached latency ratio |
|---|---:|---:|---:|---:|
| rot_rsi | — | — | — | — |
| rot_random | — | — | — | — |
| unrotated_lut4 | — | — | — | — |

No timing samples exist. Both rotated arms require ≥ 95% of unrotated forward throughput. Cached latency is reported relative to unrotated when measured.

## Execution and verification

[Preflight](checks_gpu/preflight.log) and [postflight](checks_gpu/recheck.log) passed all 16 manifest entries. The three requested file digests matched, as did the raw concatenation `5629ae56154372f227dddb40101ee63ce659d00d9ee95c7b3133ebd1c46b6596`. The scaffold line was appended to the [audit log](../../../../verification/AUDIT_LOG.md#L11711) by 04:22:14.237206951 UTC on 2026-12-29, before the [guarded launch](checks_gpu/launch.sh) at 04:22:14.240996616 UTC. The RTX 3080 Laptop GPU was idle at 2 MiB, 0% with no compute processes.

| Measurement | Result |
|---|---|
| [Guarded wall time](checks_gpu/wall.log) | 7.463 s, exit 1 |
| Stage elapsed < 2,100 s and peak PyTorch reserved ≤ 6.5 GiB | Neither measured by the runner |
| [External NVML](checks_gpu/nvml.csv) | 8 samples over 7.011 s, peak 4 MiB used, peak 0% utilization |
| GPU board power | Time-weighted mean 13.415044929396663 W, peak 13.48 W |
| Sampled energy | 94.05288 J = 0.0261258 Wh, trapezoidal integral over observed timestamps only, including idle draw |
| [Expedition inventory](checks_gpu/inventory.log) | WEIGHTS=0 new files. Both sorted NUL-delimited lists contained 1,344 paths and matched byte for byte, SHA-256 `474e01c58db9a1422d668f329876bee1e72bde8c15b49c222d54f248bd9af822` |
| [GPU teardown](checks_gpu/teardown.log) | 2 MiB used, 0% utilization, zero compute processes, [fresh-process allocation](checks_gpu/torch_teardown.json) 0 bytes |

[Attempt metrics](checks_gpu/metrics.json) and [verification code](checks_gpu/verify_attempt.py) preserve the evidence. No Stage 2 or publication occurred. The independent CPU Why-Peel and cross-family blinded audit remain pending.
