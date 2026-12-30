# VERDICT: KILLED_STAGE1

## LPI-420 · Blueprint A · Qwen2.5-1.5B-Instruct with enuminous/RSI

**Coordinate search earned 194 more utility points than uniform search over 36,864 held-out bytes.** That gives a macro ΔU of **+0.005262586805555555**, below the required +0.01. ARC-C passed every study gate. GSM8K lost 21 points and exceeded the false-emit limit. C4 en gained 102 points, but its bootstrap lower endpoint was negative.

The [frozen decision](checks_gpu/decision.json) was `KILL`. [Offline replay](checks_gpu/measured.json) reproduced it exactly. TURTLE cleared the score threshold at 0.18814593874983834, with only two positive groups and a GSM8K veto. The label was `notSupported` and the lineage status was `proposed`. All resource, integrity and reload checks passed. Stage 2 and publication remain on hold for the independent CPU Why-Peel and cross-family blinded audit.

## Held-out results

Each study scored 96 locked windows of 128 next-byte predictions, N = 12,288. The policy emits at maximum softmax probability ≥ 0.67. C and W count correct and wrong emissions. Utility is (C − 2W)/N, correct rate is C/N, false rate is W/N, coverage is (C + W)/N, and accuracy among emissions is C/(C + W). The task is next-byte prediction on the selected texts.

| Study | Arm | C | W | U | ΔU vs uniform | ΔU vs grad | Correct rate | Accuracy among emissions |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| GSM8K | `rsi_coord` | 3438 | 1772 | -0.008626302 | -0.001708984 | +0.039469401 | 0.279785156 | 0.659884837 |
| GSM8K | `uniform_search` | 3401 | 1743 | -0.006917318 | +0.000000000 | +0.041178385 | 0.276774089 | 0.661158631 |
| GSM8K | `grad_only` | 3557 | 2074 | -0.048095703 | -0.041178385 | +0.000000000 | 0.289469401 | 0.631681762 |
| ARC-C | `rsi_coord` | 3227 | 1439 | 0.028401693 | +0.009195964 | +0.049723307 | 0.262613932 | 0.691598800 |
| ARC-C | `uniform_search` | 3156 | 1460 | 0.019205729 | +0.000000000 | +0.040527344 | 0.256835938 | 0.683708839 |
| ARC-C | `grad_only` | 3340 | 1801 | -0.021321615 | -0.040527344 | +0.000000000 | 0.271809896 | 0.649679051 |
| C4 en | `rsi_coord` | 2485 | 1411 | -0.027425130 | +0.008300781 | +0.069498698 | 0.202229818 | 0.637833676 |
| C4 en | `uniform_search` | 2403 | 1421 | -0.035725911 | +0.000000000 | +0.061197917 | 0.195556641 | 0.628399582 |
| C4 en | `grad_only` | 2545 | 1868 | -0.096923828 | -0.061197917 | +0.000000000 | 0.207112630 | 0.576705189 |

### Paired differences, uncertainty and safety

All differences below use `uniform_search` as reference. The sole registered gⱼ = gⱼₖ is U(rsi_coord) − U(uniform_search) in study j. The [49] column uses the 50th smallest of 2,000 paired 96-row resamples with PCG64 seeds 1985, 2974 and 3397 for GSM8K, ARC-C and C4 en. The grad-only endpoint and the reference self-comparison are descriptive. Only the RSI rows determine promotion. [Full-precision metrics](checks_gpu/metrics.json) include both reference contrasts.

| Study | Arm | gⱼ | [49] vs uniform | False | Δfalse | Coverage | Δcoverage |
|---|---|---:|---:|---:|---:|---:|---:|
| GSM8K | `rsi_coord` | -0.001708984 | -0.010579427 | 0.144205729 | +0.002360026 | 0.423990885 | +0.005371094 |
| GSM8K | `uniform_search` | — | +0.000000000 | 0.141845703 | +0.000000000 | 0.418619792 | +0.000000000 |
| GSM8K | `grad_only` | — | -0.054036458 | 0.168782552 | +0.026936849 | 0.458251953 | +0.039632161 |
| ARC-C | `rsi_coord` | +0.009195964 | +0.000081380 | 0.117106120 | -0.001708984 | 0.379720052 | +0.004069010 |
| ARC-C | `uniform_search` | — | +0.000000000 | 0.118815104 | +0.000000000 | 0.375651042 | +0.000000000 |
| ARC-C | `grad_only` | — | -0.054606120 | 0.146565755 | +0.027750651 | 0.418375651 | +0.042724609 |
| C4 en | `rsi_coord` | +0.008300781 | -0.000325521 | 0.114827474 | -0.000813802 | 0.317057292 | +0.005859375 |
| C4 en | `uniform_search` | — | +0.000000000 | 0.115641276 | +0.000000000 | 0.311197917 | +0.000000000 |
| C4 en | `grad_only` | — | -0.073811849 | 0.152018229 | +0.036376953 | 0.359130859 | +0.047932943 |

| Required condition | Observed | Result |
|---|---|---|
| Macro gain ≥ 0.01 | 194 / 36,864 | Fail |
| Every gain > 0 | −21, +113, +102 points in study order | Fail on GSM8K |
| Every [49] > 0 | −130, +1, −4 points, each divided by 12,288 | Fail on GSM8K and C4 en |
| Every Δfalse ≤ 0.002 | +29, −21, −10 wrong emissions, each divided by 12,288 | Fail on GSM8K |
| Every Δcoverage ≥ −0.01 | +66, +50, +72 emissions, each divided by 12,288 | Pass |
| TURTLE ≥ 0.18 | 0.18814593874983834 | Pass |
| ≥ 3 applicable positives, zero vetoes, supported | 2 positives, 1 veto, notSupported | Fail |
| Accepted lineage gate with ≥ 3 qualifying lineages | proposed, 2 of 3 qualify | Fail |
| Peak reserved ≤ 6.5 GiB and stage < 2,100 s | 2.9765625 GiB and 62.90265865801484 s | Pass |
| Frozen hashes, fit/search budgets, finite state, 0 overlap, cold difference ≤ 1e-5 | All matched, finite, 0 shared 64-byte fragments, 0.0 difference | Pass |

## Calibration search

The frozen BF16 backbone supplied features for one shared 14,336-parameter FP32 rank-8 head. AdamW ran 128 updates at batch 8 on WikiText-2 rows [0,1024). Both searches started from eight ones and used 16,384 positions on rows [1024,1152). Each made 65 evaluations including initialization. PCG64(420) drew the coordinates, replacement indices and full vectors in order. A proposal had to improve U by more than 1e-12. The grid was {0, 0.5, 1, 1.5, 2}.

| Arm | Initial U | Best U | Accepted | Final a₀ through a₇ |
|---|---:|---:|---:|---|
| `rsi_coord` | -0.0841064453125 | -0.0106201171875 | 8/64 | [0.5, 1, 2, 0, 0.5, 1, 1.5, 0] |
| `uniform_search` | -0.0841064453125 | -0.0242919921875 | 3/64 | [0, 1, 1.5, 0, 2, 0.5, 1.5, 0] |

Every accepted improvement appears below, with one-based proposal numbers. The incumbent stayed fixed at all other steps. The [complete trajectory](checks_gpu/trajectory.csv) includes every candidate and rejection from the [freeze receipt](checks_gpu/freeze.json). The descriptive `grad_only` arm kept all gains at one.

| Arm | Step | ΔU from incumbent | New calibration U | Accepted gains |
|---|---:|---:|---:|---|
| `rsi_coord` | 1 | +0.01947021484375 | -0.06463623046875 | [1, 1, 1, 1, 0, 1, 1, 1] |
| `rsi_coord` | 2 | +0.0006103515625 | -0.06402587890625 | [1, 1, 1, 1, 0, 1, 1.5, 1] |
| `rsi_coord` | 16 | +0.03558349609375 | -0.0284423828125 | [1, 1, 1, 0, 0, 1, 1.5, 1] |
| `rsi_coord` | 22 | +0.00439453125 | -0.0240478515625 | [1, 1, 2, 0, 0, 1, 1.5, 1] |
| `rsi_coord` | 34 | +0.0057373046875 | -0.018310546875 | [1, 1, 2, 0, 0, 1, 1.5, 0.5] |
| `rsi_coord` | 38 | +0.000244140625 | -0.01806640625 | [0.5, 1, 2, 0, 0, 1, 1.5, 0.5] |
| `rsi_coord` | 42 | +0.00103759765625 | -0.01702880859375 | [0.5, 1, 2, 0, 0, 1, 1.5, 0] |
| `rsi_coord` | 46 | +0.00640869140625 | -0.0106201171875 | [0.5, 1, 2, 0, 0.5, 1, 1.5, 0] |
| `uniform_search` | 4 | +0.01739501953125 | -0.06671142578125 | [0.5, 1, 0.5, 1, 0, 1.5, 0, 1] |
| `uniform_search` | 32 | +0.01202392578125 | -0.0546875 | [0, 1, 1.5, 0.5, 2, 0, 1.5, 0.5] |
| `uniform_search` | 54 | +0.0303955078125 | -0.0242919921875 | [0, 1, 1.5, 0, 2, 0.5, 1.5, 0] |

## Initial SOP-25 and SOP-27 diagnosis

**Calibration advantage and transfer.** Coordinate search ended 224/16,384 = 0.013671875 ahead on calibration. Its largest jump came at step 16 when it set a₃ from 1 to 0 with the other seven gains fixed. Both searches ultimately zeroed a₃ and a₇ and set a₆ to 1.5. They differed on a₀, a₂, a₄ and a₅. Coordinate search could retain earlier improvements while changing a single gain. Its calibration advantage shrank on held-out data and reversed on GSM8K. This single proposal sequence cannot establish that either operator generally wins.

**Why both searches beat the unsearched head.** Across all studies, RSI gave up 292 correct emissions relative to grad-only and avoided 1,121 wrong emissions, earning 2 × 1,121 − 292 = 1,950 extra points. Uniform gave up 482 correct and avoided 1,119 wrong for +1,756 points. The two-point penalty for errors made greater abstention valuable against grad-only. Both searched heads still had negative absolute utility on GSM8K and C4 en.

**Why the comparison with uniform split by study.** The [independent logit replay](checks_gpu/cold_reload.json) tracked transitions at the same byte positions. “Added” means uniform abstained and RSI emitted. “Dropped” means the reverse.

| Study | Added C / W | Dropped C / W | Wrong → correct while both emitted | Net ΔC / ΔW | ΔC − 2ΔW |
|---|---:|---:|---:|---:|---:|
| GSM8K | 176 / 299 | 139 / 270 | 0 | +37 / +29 | −21 |
| ARC-C | 228 / 249 | 158 / 269 | 1 | +71 / −21 | +113 |
| C4 en | 178 / 219 | 96 / 229 | 0 | +82 / −10 | +102 |

Changes across the 0.67 emission threshold accounted for 191 of the 194 net points. One wrong-to-correct switch on ARC-C supplied the remaining three. No correct-to-wrong switches occurred where both emitted. On GSM8K the 37 additional correct emissions could not offset the 58-point penalty for 29 additional errors. On ARC-C and C4 en, RSI increased correct emissions while reducing errors. ARC-C cleared the bootstrap gate by just one point. This decomposition accounts for the measured difference. It leaves the cause of the domain-specific confidence changes open for independent audit.

## Guarded execution and verification

On 2026-12-29 UTC, [preflight](checks_gpu/preflight.log) confirmed that the release path was absent, the RTX 3080 Laptop GPU was idle at 2 MiB and 0% with no processes, and all 15 [manifest](SHA256SUMS_A) entries passed. The [preregistration row](checks_gpu/preregistration.log) was appended and read back in the [audit log](../../../../verification/AUDIT_LOG.md) at 04:13:21.735450 UTC, before the [guarded launch](checks_gpu/launch.sh) at 04:13:39.590786693 UTC. The guard required an idle GPU and 10 GiB available host memory, with a 2,200 s timeout. It exited 0. The guard's stdout matched the decision byte for byte.

| Measurement | Result |
|---|---|
| GPU | NVIDIA GeForce RTX 3080 Laptop GPU, 8,192 MiB reported by nvidia-smi, 8,277,196,800 bytes visible to PyTorch |
| [Guard wall time](checks_gpu/time.log) and runner time | 63.236 s and 62.90265865801484 s |
| Peak PyTorch reserved | 2.9765625 GiB in the fit and each of the three study workers, allocator cap 5.5 GiB |
| [External NVML](checks_gpu/nvml.csv) | 64 samples over 63.034 s, 3,283 MiB peak used, 100% peak utilization |
| [Power and energy](checks_gpu/telemetry.json) | 45.01890625 W sample mean, 45.48811101944982 W time-weighted mean, 79.63 W peak, 2,867.29759 J or 0.7964715527777778 Wh |
| [Teardown](checks_gpu/teardown.log) | 2 MiB (< 50 MiB), 0% utilization, zero compute processes, fresh-process `torch.cuda.memory_allocated() == 0` bytes |
| [WEIGHTS=0](checks_gpu/weights.json) | 1,344 files and symlinks [before](checks_gpu/weights.before.tsv) and [after](checks_gpu/weights.after.tsv), byte-identical inventories of absolute path, size, mtime and inode |

The external 1 s logger ran around the guard and received its stop signal on command exit. GPU energy is the trapezoidal sum of successive power pairs using the recorded timestamp differences, without extrapolation, idle subtraction or host CPU power. It covers the interval from the first sample just before the guard started to the last sample before exit, including idle periods. The wall time includes CPU work. NVML device memory and the PyTorch allocator peak are separate measurements.

The runner checked finite backbone parameters, hidden states, gradients, optimizer moments, adapters, logits and calibration scores. [Input verification](checks_gpu/start.json) found zero shared 64-byte fragments across the 12 frozen partitions. The [postflight check](checks_gpu/postflight.log) passed all original manifest entries and all 12 [external files](checks_gpu/frozen.sha256). The three new adapters and three feature files remain exclusively under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1/`. The pinned base stayed in its existing cache.

### Offline CPU reproduction

The [replay commands](checks_gpu/replay.sh) ran in separate isolated processes with CUDA hidden, HF offline and bytecode disabled. [Measured Zoo](checks_gpu/measured.json) matched every corresponding decision field. The [GSM8K](checks_gpu/replay_gsm.json), [ARC-C](checks_gpu/replay_arc.json) and [C4 en](checks_gpu/replay_web.json) receipts each matched the frozen scores, counts and ordered FP32 logit hashes for all arms, with cold reload max_abs_diff = 0.0. Calibration serialization also yielded 0.0 for each arm.

The [independent CPU check](checks_gpu/cold_reload.py) imported neither preregistered script. It rebuilt the locked byte labels and tied projection, read the frozen adapters and hash-verified features, then compared the loaded logits against logits reconstructed by folding each gain vector into the grad-only B matrix. The [receipt](checks_gpu/cold_reload.json) records **max_abs_logit_diff = 0.0** over 28,311,552 logits, all nine frozen logit hashes and 864 matching arm-row counts. This tests the frozen readout on captured features. The CPU check did not rerun the GPU backbone.

### SHA-256 receipts

| Artifact | SHA-256 |
|---|---|
| Config | `389dff38bb0ab9879b86bd3bd70851990b04ff7403fd3195f9de7bbaa367aca7` |
| Runner | `55d0a93f980711f91384ebd1c5eda30f9925205954cd235416e0c7b17a7005c5` |
| Raw config + runner | `4d00df84401bb900d8d9b7659443e4193ed3b33774cbe4929baa4a6fd165c548` |
| Replay | `13e53fb43a7aaa013ab5f56f7fe40d01f799f03ce853ed080864a39776e3beb0` |
| Manifest | `8165d4071ab494d79e668f6200bce4f173b8211e374944aafca4879c12f827c6` |
| Freeze | `3c22faf11cfb0e4c9de23929f52d01a714371cdf162f5557d3fd6dcf8a92c40c` |
| Decision | `463a546d4fcb58620724b7b68a67f331af1aa421ea3832b4e9a8890d5ca1303e` |
| Measured Zoo | `e6a94f3ba1e8086d6c2d41d25433d6f6102be054a6941995bbf2d73b14918665` |
| Independent cold reload | `2a9c07bfef76a5a6c2afa368ca18e5385b921df209b3e8c6bd2f66f10846d7af` |
| Weight inventory | `b3d51de16c3e33f6ce8503397785abc8b32de54246efe592514bce2a575ecc49` |

## Complete Post156 Zoo and lineage results

Post156 revision `12907c58c851b70be7a4d9c62547b9feacfb6bfe` used CAT on −U, with RSI as full and uniform as ablated. CAT penalty is ablated minus full. Last-bit differences from integer-count gains reflect floating-point subtraction. TURTLE used tanh(gⱼ/0.02) with the registered population-dispersion penalty. The [verification script](checks_gpu/metrics.py) repeated the study-scope `lineage_applicability_gate.py` assessment (SHA-256 `25dc2e74cad381168fed9a630c48f62e9756aa82022c70742ea08c0fc0863753`) and included the full gate output below. All three premises were verified.

```json
{
  "CAT": {
    "arc": {
      "label": "removalHurt",
      "penalty": 0.009195963541666664
    },
    "gsm": {
      "label": "removalHelped",
      "penalty": -0.0017089843750000009
    },
    "web": {
      "label": "removalHurt",
      "penalty": 0.008300781250000003
    }
  },
  "CAT_inputs": {
    "arc": {
      "ablated": -0.019205729166666668,
      "full": -0.028401692708333332
    },
    "gsm": {
      "ablated": 0.006917317708333333,
      "full": 0.008626302083333334
    },
    "web": {
      "ablated": 0.035725911458333336,
      "full": 0.027425130208333332
    }
  },
  "TURTLE": {
    "evidence_groups": [
      {
        "applicable": true,
        "id": "study:a-document-interior",
        "polarity": "positive",
        "veto_on_failure": true
      },
      {
        "applicable": true,
        "id": "study:a-primary-question-opening",
        "polarity": "negative",
        "veto_on_failure": true
      },
      {
        "applicable": true,
        "id": "study:a-science-question-ending",
        "polarity": "positive",
        "veto_on_failure": true
      }
    ],
    "invariant_score": 0.18814593874983834,
    "minimum_groups": 3,
    "support_threshold": 0.18
  },
  "lineage": {
    "effective_lineages": 3,
    "groups": [
      [
        "study:a-document-interior",
        [
          "web"
        ]
      ],
      [
        "study:a-primary-question-opening",
        [
          "gsm"
        ]
      ],
      [
        "study:a-science-question-ending",
        [
          "arc"
        ]
      ]
    ],
    "qualifying_lineages": 2,
    "status": "proposed",
    "unresolved_splits": []
  },
  "numeric_pass": false,
  "outcome": "KILL",
  "vetoes": 1,
  "zoo_verdict": {
    "groups": 3,
    "label": "notSupported",
    "negative_groups": 1,
    "positive_groups": 2,
    "veto": true
  }
}
```
