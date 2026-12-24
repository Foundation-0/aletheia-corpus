---
license: apache-2.0
base_model:
  - PrincetonPLI/Goedel-Prover-V3
  - ahrazzle/Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs
base_model_relation: quantized
library_name: transformers
pipeline_tag: text-generation
language:
  - en
datasets:
  - Salesforce/wikitext
tags:
  - lean4
  - theorem-proving
  - formal-verification
  - quantization
  - nvfp4
  - joint1b-46
  - selective-gdn
  - honex-24b
  - tubeguard
  - moissanite-labs
  - safetensors
---

# Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs

## In plain words

Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs is a text-only language model that writes formal proofs in Lean 4. It is a compressed copy of Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs, which itself descends from Goedel-Prover-V3. Only the feed-forward (MLP) layers are compressed to 4-bit floating point; the layers that pass information between tokens stay at full BF16 precision, because earlier tests showed that compressing those broke long proofs. It is for people generating Lean proofs on a CUDA GPU, and it is not a general chat model or a substitute for checking proofs with Lean itself. It needs GPU memory for a 31.47 GB checkpoint, plus the uncompressed BF16 model if you use the escalation path. The honest trade-off is quality: alone it solves 23 of 80 test theorems against 29 of 80 for the uncompressed model, and it reaches 27 of 80 only when the small Hone-X 24B controller routes the uncertain steps to the BF16 fallback.

| Quick read | Result |
| :--- | :--- |
| What it does | Writes Lean 4 proofs; text only |
| Checkpoint size | 31.47 GB (29.31 GiB) across 8 shards |
| Kept at full precision | 208 token-mixing matrices (144 GDN, 64 full attention), BF16 |
| Compressed | 192 MLP matrices in NVFP4, 5.5625 bits per weight, 8.6578 bpw over the 400-matrix backbone |
| Storage saved | 1.8481x on the linear backbone, 1.7095x on the whole checkpoint |
| Proof quality | 23/80 alone, 27/80 with Hone-X escalation, vs 29/80 uncompressed |
| Decode speed | 134.24 tok/s in the published cold-reload check |
| Hardware | NVIDIA H200 (141 GB) for the published runs |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Selective token-mixing preservation.** Only the MLP layers are compressed. The 144 GDN recurrent matrices and 64 full-attention projections stay in exact BF16, because compressing them dropped live Lean Pass@1 from 29/80 to 19/80. It is like shrinking a warehouse's shelves while leaving the aisles and the index exactly as they were.
- **Joint1b x 4/6 NVFP4 packing.** Weights are stored as 4-bit floating point blocks with a shared scale, and each block can spend 4 or 6 bits adaptively (5.5625 bits per weight on average, 22.2619 dB SQNR). The packing is bit-exact: the same bytes always unpack to the same numbers.
- **Hone-X 24B TubeGuard.** A 24-byte controller that uses fixed-point integers, not floating point, watches how far apart the model's top two next-token choices are and escalates only the uncertain steps to the uncompressed BF16 model, at a 5% target budget (4.79% realised). It works like a smoke alarm that calls the fire brigade only when the reading is genuinely bad.
- **Causal escalation without peeking.** The escalation decision uses only information available before the token is generated, so the fallback path never sees the answer it is checking.
- **Spherical rescue probe (tested, not bundled).** A 320.25 KiB int8 direction bank was compared with a matched random null. It beat the null by 3 theorems but missed the preregistered threshold by 1, so the vectors are not included in this checkpoint.

A selectively quantised text-only (`ViT`-stripped) checkpoint of `ahrazzle/Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` (derived from `PrincetonPLI/Goedel-Prover-V3`) that compresses all 192 dense MLP projections (`17.11B` parameters) with bit-exact `Joint1b x 4/6` NVFP4 (`5.5625 bpw`, `22.2619 dB` SQNR) while leaving every token-mixing projection untouched in BF16: all 144 Gated-DeltaNet (`GDN`) recurrent matrices across 48 layers and all 64 Full-Attention projections across 16 layers.

When paired with the zero-float, 24-byte `Hone-X 24B` `TubeGuard` causal escalation controller at a `5%` target escalation budget (`4.79%` realised, zero BF16 peeking), the checkpoint recovers **27 / 80** (`33.75%`, **93.1% of BF16 `29/80`**) on live autoregressive Lean `4.36.0` (`leanchecker --fresh`, zero axioms), matches BF16's exact statement-tampering count (`29` vs `29`), eliminates tactic loops (`0` vs `1`), and cuts linear backbone storage by **1.8481x** (`26.33 GB` vs `48.65 GB`, `8.6578 bpw` across all 400 linear matrices; `31.47 GB` vs `53.80 GB` total checkpoint, **1.7095x**).

## Why Selective Token-Mixing Preservation Matters

Quantising all 400 linear matrices of `Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` with `Joint1b x 4/6` preserves held-out WikiText-2 perplexity cleanly (`8.5983` vs `8.4030` BF16) yet drops live autoregressive Lean `4.36.0` Pass@1 from `29/80` to `19/80`. Isolating the three architectural subsystems on the exact same 80-theorem Pure-Init benchmark reveals why:

1. **Keeping only the 48 GDN recurrent layers in BF16 is not enough.** Quantising MLPs plus the 16 Full-Attention layers (`Arm C`, `7.9379 bpw`, `2.0156x`) stays stuck at `19/80` standalone and only reaches `20/80` even with `Hone-X 24B 5%` escalation. Quantisation noise in the 64 `q/k/v/o_proj` matrices corrupts long-range attention routing in multi-step proof contexts.
2. **Keeping both GDN and Full-Attention in BF16 unlocks causal `5%` escalation.** Quantising only the 192 memoryless MLP projections (`Arm B`, `8.6578 bpw`, `1.8481x`) lowers the teacher-forced proof token flip rate vs BF16 to `1.62%` (`68/4,208` tokens) with a negative-margin flip AUROC of `0.9844`. Standalone Pass@1 rises from `19/80` to `23/80` (`+4`, outperforming matched stock `Goedel-Prover-V3` MLP-only at `21/80`), and stacking `Hone-X 24B 5%` lifts Pass@1 to **27/80** (`93.1%` of BF16, two-sided exact McNemar `p = 0.7266` vs BF16, `mean_first_mismatch_pos = 32.81` vs `10.44` for All-400).
3. **Standalone vs hybrid honesty.** Without the `Hone-X 24B 5%` BF16 escalation path, standalone `MLP-Only` sits at `23/80` (`79.3%` of BF16). The `93.1%` recovery (`27/80`) requires pairing this packed checkpoint with a BF16 fallback path on the `4.79%` of decode tokens flagged causally by `Hone-X 24B` from quantized top-2 logit margins alone.

## Verified Benchmark Results (NVIDIA H200, Live Lean `4.36.0` + `leanchecker --fresh`)

All 9 arms were evaluated in one controlled H200 run on the exact same 80 held-out Pure-Init Lean `4.36.0` theorems (`max_new_tokens=384`, greedy decoding, zero axioms, `0/0/0` dev/test/cal overlap) and held-out WikiText-2 test (`64 x 512`, `sha256=c5b5caea5bd655cb...`).

| Arm | Quantisation Scope (400 Linear Matrices) | Linear bpw (Comp.) | WT2 PPL | Lean `4.36.0` Pass@1 | Retention vs BF16 | `ERR_STATEMENT_TAMPERED` | Tactic Loops | `mean_first_diff` vs BF16 | Realised Esc. |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Arm 0` (`V3.2Sleep` BF16) | `0` quantised / `400` BF16 | `16.0000` (`1.0000x`) | `8.4030` | **29 / 80** (`36.25%`) | `100.0%` | `29` | `1` | ref | `0.00%` |
| **`Arm D` (`MLP-Only` + `Hone-X 24B 5%`)** | **`192` MLP q / `144` GDN + `64` Attn BF16** | **`8.6578` (`1.8481x`)** | **`8.5116`** | **27 / 80 (`33.75%`)** | **`93.1%`** | **`29`** | **`0`** | **`32.81`** | **`4.79%`** |
| `Arm B` (`MLP-Only` standalone) | `192` MLP q / `144` GDN + `64` Attn BF16 | `8.6578` (`1.8481x`) | `8.5116` | **23 / 80** (`28.75%`) | `79.3%` | `35` | `0` | `19.77` | `0.00%` |
| `Arm S` (Stock `Goedel-Prover-V3` `MLP-Only`) | `192` MLP q / `208` BF16 (no sleep LoRA) | `8.6578` (`1.8481x`) | `8.5394` | `21 / 80` (`26.25%`) | `72.4%` | `31` | `2` | `13.30` | `0.00%` |
| `Arm D_alt` (`MLP+Attn` + `Hone-X 24B 5%`) | `256` q / `144` GDN BF16 | `7.9379` (`2.0156x`) | `8.5216` | `20 / 80` (`25.00%`) | `69.0%` | `30` | `2` | `23.73` | `4.93%` |
| `Arm C` (`MLP+Attn` standalone) | `256` q / `144` GDN BF16 | `7.9379` (`2.0156x`) | `8.5216` | `19 / 80` (`23.75%`) | `65.5%` | `35` | `0` | `10.16` | `0.00%` |
| `Arm A` (`All-400` standalone) | `400` q / `0` BF16 | `5.5625` (`2.8764x`) | `8.5983` | `19 / 80` (`23.75%`) | `65.5%` | `37` | `0` | `10.44` | `0.00%` |
| `Arm E` (`All-400` + `320 KiB` Spherical Rescue `10%`) | `400` q + `320.25 KiB` int8 vectors (0 BF16) | `5.5625` (`2.8764x`) | `8.5983` | `21 / 80` (`26.25%`) | `72.4%` | `35` | `0` | `9.79` | `9.95%` |
| `Arm E_null` (`All-400` + Random Orthogonal Null `10%`) | `400` q + `320.25 KiB` Haar-orth null (0 BF16) | `5.5625` (`2.8764x`) | `8.5983` | `18 / 80` (`22.50%`) | `62.1%` | `40` | `0` | `9.64` | `9.92%` |

Note on the zero-BF16 spherical steering probe (`Arm E` vs `Arm E_null`): norm-preserving spherical secant steering with a `320.25 KiB` disjoint-calibrated `int8` direction bank beat the matched-norm Haar-random orthogonal null by `+3` theorems (`21/80` vs `18/80`) and All-400 unsteered by `+2` (`21/80` vs `19/80`), missing our preregistered `+3`-over-both threshold by 1 theorem; those vectors are therefore NOT bundled into this checkpoint.

## Packed Checkpoint Footprint & Cold-Subprocess Verification

Before upload, all export tensors were freed (`torch.cuda.memory_allocated() == 0`) and a fresh `python3 -I -B` subprocess reloaded the saved shards strictly from local NVMe:

- **Shards:** `8` `.safetensors` files, max shard `4.4975 GB` (`<= 4.5 GB`), total `.safetensors` on disk `31.4707 GB`.
- **400-Linear Backbone Footprint:** `26,327,123,456 B` (`8.65776 bpw`, **`1.8481x`** vs BF16 `48,653,926,400 B`), comprising `192` packed `Joint1b x 4/6` MLP matrices (`1,152` packed buffers, `11.899 GB`, `22.2619 dB` SQNR, `41.975%` bypass, `39.710%` 4/6-adaptive) and `208` exact BF16 token-mixing matrices (`144` GDN + `64` Full-Attention, `14.428 GB`).
- **Full Model Tensor Footprint:** `31,470,484,992 B` (`31.47 GB` / `29.31 GiB`) vs `53,797,287,936 B` (`53.80 GB` / `50.10 GiB`) BF16 (**`1.7095x`**).
- **208/208 Token-Mixing Bit-Identity:** Every preserved BF16 GDN and Full-Attention matrix matched its pre-export SHA-256 hash bit-for-bit after disk reload.
- **Cold-Reload Held-Out WikiText-2 Parity:** `PPL = 8.511642` vs reference `8.511642` (`|diff| = 0.0 <= 0.01`, `0` NaN/Inf).
- **Cold-Reload Live Lean `4.36.0` Parity (Length-Sorted Batch 3, 26 Theorems):** `15/26` exact solved-set match against the H200 study receipt (`0` forbidden axioms, `0` tactic loops, `0` NaN/Inf, `134.24 tok/s`).

## Quickstart

```python
import json
from pathlib import Path
from huggingface_hub import snapshot_download
# The repository ships one *_loader.py; import its packed-checkpoint loader:
from <loader module> import <packed-checkpoint loader>
from honex_24b_ctrl import HoneX24Config, HoneX24TubeGuardController, P05_Q16

local_dir = Path(snapshot_download("ahrazzle/Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs"))
# Set keep_packed_on_gpu=True for lowest VRAM (dequantises MLP blocks on the fly),
# or keep_packed_on_gpu=False to unpack 192 MLP matrices into BF16 on load.
state_dict, meta = <packed-checkpoint loader>(
    local_dir, device="cuda", keep_packed_on_gpu=True
)
print(meta["quant_scope"], meta["n_quant_matrices"], meta["n_uncompressed_tensors"])

# Zero-float 24-byte causal Hone-X 24B controller (5% target budget, tau0 calibrated on dev_val_16)
hx_cfg = json.loads((local_dir / "honex24b_tubeguard_config.json").read_text())
controller = HoneX24TubeGuardController(
    cfg=HoneX24Config(p_star_q16=P05_Q16),
    tau0_q32=int(hx_cfg["calibrated_tau0_q32_5pct"]),
)
```

## Energy Efficiency & Power Profile

Board-level GPU power was sampled at `10 Hz` via NVML (`nvmlDeviceGetPowerUsage`) on uncontrolled cloud `NVIDIA H200` (`141 GB` HBM3e) nodes across two separate runs: the 9-arm Lean `4.36.0` study (host driver `595.112.13`) and the subsequent export + cold-reload verification job (host driver `580.196.11`).

| Measured Phase (Uncontrolled Cloud H200) | Avg Power (`W`) | Peak Power (`W`) | Wall Time (`s`) | Energy (`Wh`) | Tokens | `J / tok` | `tok / J` | Peak Temp (`C`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Export & `Joint1b x 4/6` Packing | `160.279` | `257.298` | `102.17` | `4.54872` | `—` | `—` | `—` | `40.0` |
| Cold-Reload WT2 + Batch-3 Live Decode | `466.133` | `674.607` | `57.84` | `7.48979` | `38,032` | `0.708962` | `1.4105` | `61.0` |
| Combined Export + Cold-Reload Verify | `270.849` | `—` | `160.01` | `12.03851` | `38,032` | `1.13953` | `0.8776` | `—` |
| Study `Arm B` (`MLP-Only` 80-thm decode) | `509.731` | `690.426` | `112.66` | `15.95157` | `22,895` | `2.508218` | `0.3987` | `68.0` |
| Study `Arm D` (`MLP-Only + Hone-X 5%` 80-thm) | `343.871` | `840.281` | `280.63` | `26.80539` | `22,783` | `4.235588` | `0.2361` | `61.0` |

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits). Board-level GPU power is sampled via NVML `nvmlDeviceGetPowerUsage` at `10 Hz` (trapezoidal integration over wall time) and excludes host CPU, DRAM, NIC, storage, and datacenter PUE overhead. Board-rail GPU energy per token sits orders of magnitude above the Landauer physical erasure floor ($k_B T \ln 2 \approx 2.87 \times 10^{-21}\ \text{J/bit}$ at $300\ \text{K}$) because CMOS capacitance switching, HBM/SRAM data movement, and static leakage dominate real hardware dissipation.

## Limitations & Scope

- **Dual-path requirement for `93.1%` retention:** Standalone `MLP-Only` retains `23/80` (`79.3%`); achieving `27/80` (`93.1%`) uses `Hone-X 24B` to route `4.79%` of low-margin decode steps to an uncompressed BF16 fallback path (`ahrazzle/Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs`).
- **Eager PyTorch dequantisation path:** The reference loader unpacks `Joint1b x 4/6` blocks via standard PyTorch ops rather than a fused Blackwell FP4 tensor-core kernel, so wall-clock throughput reflects reference emulation rather than native FP4 kernel speed.
- **Formal scope:** Verified on 80 held-out Pure-Init Lean `4.36.0` theorems (`leanchecker --fresh`, zero forbidden axioms) and WikiText-2 (`64 x 512`). Mathlib-heavy or multi-turn proof-search workloads have not been benchmarked on this checkpoint.

## Provenance & Licence

Derived from `PrincetonPLI/Goedel-Prover-V3` (`a3c768ef80fa`) and `ahrazzle/Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` (`06726556b10b`), distributed under **Apache License 2.0** (`LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt` included). Complete SHA-256 checksums for every shard, config, script, and verification receipt are recorded in `SHA256SUMS`.
