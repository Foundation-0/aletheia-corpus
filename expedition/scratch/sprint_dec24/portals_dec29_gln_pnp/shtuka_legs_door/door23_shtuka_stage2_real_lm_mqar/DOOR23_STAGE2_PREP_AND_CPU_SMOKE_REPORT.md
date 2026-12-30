# Door 23 | Stage 2 preparation and CPU smoke

**CPU_SMOKE_ONLY · stage2_pass = false.** All 16 unit tests passed. All three verifier modes produced identical bytes, as did two end-to-end CPU receipts. No GPU execution, board polling, host guard invocation, network access or Lean build took place. Door 8B's existing [GPU receipt](../door8b_shtuka_reversible_gpu/gpu/STAGE1_VERDICT.json) and [layer](../door8b_shtuka_reversible_gpu/shtuka_logdet_su2_layer.py) were read only.

**What the abbreviated run showed.** RoPE had the lowest validation bpb at all nine seed and length combinations. Hybrid beat Pure in all nine. Neither candidate cleared the recall criteria. All nine real-text expansions had exactly zero logit and loss shock. Differential beat Freeze and Full Scratch in three seeds and lost to Single Cosine in all three. These are two-update LM and recall checks and a five-update growth check. All five GPU gates remain unmeasured.

The [preregistration](PREREG_DOOR23_STAGE2.md) defines the complete decision rules. The [CPU receipt](STAGE1_VERDICT.json) contains full-precision scores, nulls, signed differences, individual gradient checks, FLOP components and source digests. The [replay audit](verification/PREP_CHECKS.txt) and [unit test log](verification/UNIT_TESTS.txt) document the checks.

## Reproducibility

Prep used Python 3.12.16, torch 2.15.0+cu132, PyArrow 26.0.1 and one PyTorch CPU thread with CUDA hidden. CPU receipt timing and energy fields are null. The smoke ran 15 LM fits, 60 untimed inference checks, 15 recall fits with 90 scored cells and two matched nulls each, and 12 growth trials. Neither replay required dropping fields. The runner writes INCOMPLETE first, then fsyncs and atomically replaces the receipt. No temporary receipt remained.

| Artifact | Bytes | SHA-256 |
|---|---:|---|
| Each of [base](verification/R4_BASE.json), [optimized](verification/R4_OPT.json), [warnings as errors](verification/R4_STRICT.json) | 4542 | `404270bc0e69d3e9a37ac6f7e71c444c827f5ec93c5221a55b7b2de52f121b7d` |
| [First smoke](verification/CPU_FIRST.json) and [replay](STAGE1_VERDICT.json) | 122840 | `7b5084ea6819e466ae11d896ad6934946b56321814f741f93b5137890e10510a` |
| Each stdout | 5759 | `83c0d0d8e50d23f9ae7df53c3d356dd376cc76747e8510f3e936b462d830439e` |

The verifier ran with `-I -B`, `-I -O -B` and `-I -B -W error`. An AST check found zero bare asserts in the eight Python files. The runner reproduced the standalone oracle exactly.

| Prefix length | Worst absolute error vs sequential FP64 | Worst ‖QᵀQ − I‖F |
|---:|---:|---:|
| 16 | 3.447642014653418e-7 | 4.791597802977776e-7 |
| 64 | 7.408013243392908e-7 | 5.463871843858215e-7 |
| 256 | 1.3629637589662735e-6 | 5.464387982101471e-7 |
| 1024 | 3.2104778045424776e-6 | 6.078876140236389e-7 |

Across 2303, 2311 and 2333 the largest metric residual was 2.384185791015625e-7. All 216 rational triples passed. All 90 model, seed and perturbation combinations gave exactly zero earlier-logit change. In six Pure/Hybrid probes, outgoing weights and incoming gradients started at zero. The minimum outgoing gradient norm was 0.013931181281805038. After one outgoing update the minimum per-head incoming gradient norm was 0.0002660007739905268.

## Corpus and split audit

A bounded offline search of the three requested roots found the complete Salesforce WikiText-2 raw v1 snapshot in the Hugging Face cache. English Wikipedia contributors supplied the text. The [protocol](PREREG_DOOR23_STAGE2.md#pinned-real-text) records the local card, its differing CC BY-SA versions and the Merity et al. attribution. Only code, measurements and hashes are included here.

**Train** · 600 articles · 10898044 body bytes

`[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/train-00000-of-00001.parquet`  
File SHA-256 `e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7`  
Ordered body ID digest `cbacd942d531505bd833a43f96615b26c55bbb7afddc225f98c0e412a9e66bb1`

**Validation** · 60 articles · 1142520 body bytes

`[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/validation-00000-of-00001.parquet`  
File SHA-256 `204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c`  
Ordered body ID digest `fc72bc170404e6718c8ff5638e3a984d1261c7d4ce74d9f413e4c378ad9783ca`

**Test** · 60 articles · 1286073 body bytes

`[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/test-00000-of-00001.parquet`  
File SHA-256 `5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91`  
Ordered body ID digest `f4e58f00654df4a5e9c5988a2a747b87b375e2d374ba3ce4992d8547020e83bd`

Every pair of splits shared zero case-folded article titles and zero normalized body hashes. Single-level titles require blank rows on both sides to exclude equation fragments and table legends. Each window stays inside one body. An exact 64-byte match at offset 0, 1, 64 or 65 against any held-out offset removed 62 windows. The remaining 84,778 training windows contain no 128-byte substring from validation or test. Shorter shared phrases remain possible.

| Ordered selection | SHA-256 |
|---|---|
| 84,778 × 129 train bytes | `2981e8f4f93244d532dd5f2f076822d4319d9815a8992713b68742952d42d647` |
| 60 × 2,049 validation bytes | `7c508c189ad5912add44132c82a71d6260829cb5ab1f3082a0972784f0b4f2a7` |

Test was used only to check separation. GPU evaluation will score the same 61,440 validation targets at each length. Smoke used 2,048 targets from the first two articles.

## Matched model audit

One full forward, batch one, MAC counted as two FLOP. These are modeled scalar operations. The [model code](shtuka_stage2_models.py) and protocol specify every component. The attention model counts the full square for RoPE and padded tiles for Hybrid. Actual kernel work can differ.

| Model | Parameters | FLOP 128 | FLOP 512 | FLOP 1024 | FLOP 2048 |
|---|---:|---:|---:|---:|---:|
| ShtukaLogDetSU2_Pure | 139584 | 35513920 | 145833920 | 295723456 | 599696832 |
| ShtukaLogDetSU2_Hybrid | 139584 | 38819648 | 159056832 | 322169280 | 652588480 |
| Control_RoPE_Transformer | 139584 | 40945536 | 272309760 | 834026496 | 2825680896 |
| Control_DiagLinearSSM | 139584 | 32147712 | 128982912 | 258358656 | 517503360 |
| Control_UncalibratedSU2 | 139584 | 35379328 | 145699328 | 295588864 | 599562240 |

All five have 139,584 trainable parameters, a spread of 0%. Hybrid pays for its three local heads by reducing SwiGLU width from 192 to 128. The Uncalibrated control uses the Pure model with the Gram calibration disabled. A unit test copied the weights and reproduced its output exactly by turning off that one operation.

## A | Real text after two updates

Lower bpb is better. Δ8 is W8A8 minus FP32 bpb with symmetric per-channel quantize/dequantize on the linear projections and embedding weights. Activation scales come from training alone. This measures numerical error. No INT8 acceleration was tested. Display values are rounded to nine decimal places. Exact binary64 results are serialized in the CPU receipt.

| Seed | Arm | bpb 128 | bpb 512 | bpb 1024 | Δ8 128 | Δ8 512 | Δ8 1024 |
|---:|---|---:|---:|---:|---:|---:|---:|
| 2303 | Pure | 7.867466064 | 7.870832796 | 7.867419972 | 0.001346280 | 0.000590932 | 0.000823453 |
| 2303 | Hybrid | 7.800714093 | 7.797353552 | 7.805136799 | 0.001095186 | 0.000213258 | 0.000736086 |
| 2303 | RoPE | 7.633367407 | 7.642102750 | 7.642526515 | 0.002334149 | 0.001333210 | 0.001009882 |
| 2303 | Diag | 7.666489202 | 7.665423597 | 7.665237856 | 0.001646218 | 0.001622140 | 0.001615261 |
| 2303 | Uncal | 7.876367886 | 7.871824104 | 7.871005467 | 0.001934461 | 0.001018137 | 0.003153474 |
| 2311 | Pure | 7.814575207 | 7.811758131 | 7.811763635 | 0.002554974 | 0.002064480 | 0.004519016 |
| 2311 | Hybrid | 7.671455373 | 7.669142550 | 7.671236611 | 0.000460914 | 0.000418262 | -0.001417137 |
| 2311 | RoPE | 7.522419335 | 7.521906139 | 7.520338345 | 0.001800314 | 0.001631083 | 0.001152284 |
| 2311 | Diag | 7.623959268 | 7.623503170 | 7.623434377 | 0.003172048 | 0.003258039 | 0.003289684 |
| 2311 | Uncal | 7.818149695 | 7.819159577 | 7.812307788 | 0.001093122 | 0.002332773 | 0.000479488 |
| 2333 | Pure | 7.845167481 | 7.843499249 | 7.849003382 | 0.000515948 | -0.000438900 | -0.002445593 |
| 2333 | Hybrid | 7.696718248 | 7.700867158 | 7.709162225 | 0.003866858 | 0.001975737 | -0.003899879 |
| 2333 | RoPE | 7.648771549 | 7.653280934 | 7.650545034 | 0.003267670 | 0.001954411 | 0.001689558 |
| 2333 | Diag | 7.669086140 | 7.668220723 | 7.668059747 | 0.002061040 | 0.002004630 | 0.002039026 |
| 2333 | Uncal | 7.847863481 | 7.851576243 | 7.855511206 | 0.000687931 | 0.005373426 | 0.002983555 |

At L=1024 Pure trailed RoPE by 0.198458348 to 0.291425290 bpb. Hybrid trailed by 0.058617191 to 0.162610284. Diag also beat both calibrated arms in every smoke cell.

## B | Recall after two updates

Each cell gives correct / random-label / scrambled-input hit counts, each out of 16. A random uniform predictor expects one hit. Q8 requires the query and stored factor pairs to have the same ordered quaternion product. The semantic table check excludes repeats even if factors, query order or filler change. A CPU test of the full planned tables excluded one duplicate in the 2333 Q8 L=128 pool before scoring. Every retained evaluation table was disjoint from training and earlier evaluation tables for that seed.

| Seed | Arm | MQAR 128 | MQAR 512 | MQAR 1024 | Q8 128 | Q8 512 | Q8 1024 |
|---:|---|---:|---:|---:|---:|---:|---:|
| 2303 | Pure | 0/1/0 | 1/0/1 | 2/2/2 | 0/1/0 | 0/1/0 | 1/1/1 |
| 2303 | Hybrid | 0/1/0 | 1/0/1 | 2/2/2 | 0/1/0 | 0/1/0 | 1/0/2 |
| 2303 | RoPE | 0/1/0 | 1/0/1 | 2/2/2 | 0/0/0 | 0/1/0 | 1/0/1 |
| 2303 | Diag | 0/1/0 | 1/0/1 | 2/2/2 | 0/1/0 | 0/1/0 | 1/0/1 |
| 2303 | Uncal | 0/1/0 | 1/0/1 | 1/2/1 | 0/2/0 | 0/1/0 | 1/1/1 |
| 2311 | Pure | 1/1/1 | 1/1/1 | 0/3/0 | 1/1/1 | 1/0/2 | 1/2/1 |
| 2311 | Hybrid | 1/1/1 | 1/1/1 | 0/3/0 | 1/2/1 | 0/0/0 | 0/4/0 |
| 2311 | RoPE | 1/1/1 | 1/1/1 | 0/3/0 | 1/2/1 | 1/0/1 | 0/3/0 |
| 2311 | Diag | 1/1/1 | 1/1/1 | 0/1/0 | 1/2/1 | 1/0/1 | 0/3/0 |
| 2311 | Uncal | 1/1/1 | 1/1/1 | 0/3/0 | 1/2/1 | 1/0/1 | 0/1/0 |
| 2333 | Pure | 0/0/1 | 2/1/1 | 0/1/1 | 1/1/0 | 0/0/0 | 0/0/0 |
| 2333 | Hybrid | 1/0/1 | 1/0/1 | 0/1/0 | 1/1/1 | 0/1/0 | 0/0/0 |
| 2333 | RoPE | 1/0/1 | 1/0/1 | 0/1/0 | 1/0/1 | 1/0/1 | 0/0/0 |
| 2333 | Diag | 1/0/1 | 1/0/1 | 0/1/0 | 1/1/1 | 2/0/2 | 0/0/0 |
| 2333 | Uncal | 0/0/1 | 0/2/0 | 1/1/1 | 1/2/0 | 2/1/2 | 0/0/0 |

## C | Growth after five updates

All policies completed two steps before the split and three after it. Every step advantage was zero by design. All nine births gave |ΔL₀| = 0.0 and maximum absolute logit difference = 0.0. Growth moved from 123,200 to 139,584 parameters. Freeze kept 16,384 trainable after birth. Scratch used 139,584 from step zero. Δscratch is Differential minus Full Scratch.

| Seed | Differential | Freeze | Single Cosine | Full Scratch | Δscratch |
|---:|---:|---:|---:|---:|---:|
| 2303 | 7.486734998747717 | 7.747519859487632 | 7.482640435795975 | 7.517136715906037 | -0.03040171715832063 |
| 2311 | 7.509308065638762 | 7.777047904779569 | 7.501167782808124 | 7.5643844776816715 | -0.055076412042909695 |
| 2333 | 7.553417488001451 | 7.804523165150807 | 7.5462430597380585 | 7.595538790920167 | -0.04212130291871574 |

## Guarded GPU handoff

The hardware budget remains unverified. The design reserves about 120 seconds for warmup and inference windows plus 108 seconds for growth. The 6,720 fixed training updates, evaluation and overhead must fit the remainder. The runner checks an internal 580-second ceiling, the guard limits the child to 595 seconds, and the allocator cap is 3.5 GiB. A valid result requires allocated, reserved and sampled board peaks below 4 GiB and zero live tensor bytes at exit.

The GPU run will integrate nvidia-smi board power, including baseline draw, over each synchronized wall interval. A sampled board peak can miss a brief spike. The allocator peaks supplement it. Inference uses FP32, batch four, fully resident inputs and complete forward passes. No measured throughput, energy efficiency, VRAM, equal-time growth advantage or Stage 2 result is available from prep.

The [preregistration manifest](PREREG_SHA256SUMS) SHA-256 is `d960b0861d7807aa4ff43bfbd5b9f060be67f92571dde513660ae56cc109f786`. Preserve this digest separately. [SHA256SUMS](SHA256SUMS) also covers the report and verification evidence. The active worker log and future GPU output are outside both seals.

**Later GPU slot only.** Run this in Bash on the target host with the assigned laptop GPU at index 0. The guard path and flags were checked against its local source. The subshell confines the CUDA visibility change to this launch.

```bash
(
  set -euo pipefail
  cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door23_shtuka_stage2_real_lm_mqar
  export CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1
  export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
  py=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
  guard=[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py
  printf '%s  PREREG_SHA256SUMS\n' d960b0861d7807aa4ff43bfbd5b9f060be67f92571dde513660ae56cc109f786 | sha256sum -c -
  sha256sum -c PREREG_SHA256SUMS
  sha256sum -c SHA256SUMS
  "$py" -I -B "$guard" --exec --pool heavy --min-mem-gib 12 --require-gpu-idle --timeout-seconds 595 -- \
    "$py" -I -B run_door23_gpu_bench.py --device cuda
)
```

The GPU target is `gpu/STAGE1_VERDICT.json`. Preserve the first receipt. The benchmark returns 0 for a GPU pass, 1 for a scientific kill and 2 for an invalid run. A guard failure or an incomplete receipt provides no pass evidence.

## Reproduce the CPU checks

From this directory, the following commands keep CUDA hidden. The smoke rewrites only the CPU receipt. Compare it with the sealed first copy.

```bash
(
  set -euo pipefail
  export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1
  export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
  py=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
  sha256sum -c PREREG_SHA256SUMS
  "$py" -I -B verify_door23_exact.py | cmp - verification/R4_BASE.json
  "$py" -I -O -B verify_door23_exact.py | cmp - verification/R4_BASE.json
  "$py" -I -B -W error verify_door23_exact.py | cmp - verification/R4_BASE.json
  "$py" -I -B -W error test_door23.py
  "$py" -I -B run_door23_gpu_bench.py --device cpu --smoke | cmp - verification/CPU_STDOUT.json
  cmp STAGE1_VERDICT.json verification/CPU_FIRST.json
  sha256sum -c SHA256SUMS
)
```
