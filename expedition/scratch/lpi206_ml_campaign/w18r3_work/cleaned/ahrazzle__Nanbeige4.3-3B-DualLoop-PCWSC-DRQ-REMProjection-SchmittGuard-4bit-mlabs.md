---
library_name: transformers
license: apache-2.0
license_link: https://huggingface.co/Nanbeige/Nanbeige4.3-3B/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs
  - Nanbeige/Nanbeige4.3-3B
language:
  - en
tags:
  - nanbeige
  - looped-transformer
  - dual-loop
  - pc-wsc
  - drq
  - rem-projection
  - schmitt-guard
  - 4-bit
  - quantization
  - post-training-quantization
  - triton
  - safetensors
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs">v1 Parent</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">Moissanite Quant</a> |
  <a href="https://github.com/Foundation-0/bi0">bi0</a> |
  <a href="https://github.com/Foundation-0/aletheia">Aletheia</a> |
  <a href="https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs

## In plain words

Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs is a 4-bit compressed copy of Nanbeige's 4.3-3B model, a "looped" transformer that runs the same 22 layers twice, with two extra stabilisation mechanisms stacked on top. It is built from the v1 4-bit checkpoint without re-quantising anything: the packed weights stay bit-identical, and the release adds a small input projector at 88 sites plus a runtime guard that watches the boundary between the two loops. It is for research on how looped models amplify off-manifold perturbations and for low-VRAM inference (3.4742 GiB), not as a new model or a broad reasoning benchmark. It loads through transformers with trust_remote_code=True, and a Triton kernel gives 10.59 tok/s decode on an L4. The honest trade-off: WikiText-2 perplexity improves from 31.8153 to 31.1992 and KL divergence from 0.193105 to 0.190704, but C4 perplexity moves slightly the other way (48.1813 to 49.1356) and the 16-prompt exact check drops from 9/16 to 8/16, so the gain is not uniform. The guard latches on gross injected perturbations but not on mild in-manifold ones.

| Quick read | Result |
| :--- | :--- |
| Base | ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs (4-bit), from Nanbeige/Nanbeige4.3-3B |
| What is added | 88 rank-64 input projectors plus a zero-parameter runtime guard |
| Checkpoint size | 3.7304 GB (3.4742 GiB) |
| Weight precision | 4-bit packed decoder linears, 16-bit embeddings, head and norms |
| Quality, WikiText-2 | 31.1992 perplexity (v1: 31.8153, 16-bit: 31.7334) |
| Quality, C4 | 49.1356 perplexity (v1: 48.1813) |
| Prompt suite | 8/16 exact (v1 and 16-bit: 9/16) |
| Adversarial robustness | DreamAmp -9.53%, AdvGain -17.17% vs v1 |
| Decode speed on L4 | 10.59 tok/s with Triton, 1.17 tok/s in plain PyTorch |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **REM input projector:** at each of the 88 places where a layer reads its input, a small fixed matrix subtracts 30% of the input along 64 directions that the model should not need. Those directions are chosen from where the second loop drifts off the calibrated data, so the model is nudged back toward what it was trained on.
- **Schmitt multi-band loop guard:** a zero-parameter runtime check compares the first and second loop states and looks for four warning signs (too much growth, too little change, repeating angles, loss of alignment). Like a thermostat with a high and low threshold, it only acts after the signal stays bad for a few blocks, then damps the second loop toward the first.
- **Bit-frozen parent weights:** none of the 4-bit weights are re-quantised, so the only differences from v1 are the added projectors and the guard, which keeps the comparison clean.
- **Matched-null controls:** random projection bases in the same orthogonal complement were tested alongside, and they made the drift measures worse, which is evidence the chosen directions are doing real work rather than any projection helping.

`Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs` compounds two verified Dual-Loop stabilisation mechanisms directly onto [`ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs`](https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs) (commit `71b4ecaa68c575f3c743703535d219310cadf8ef`) without re-quantising its packed 4-bit weights: a factorised Hessian-orthogonal `REM(eps=0.30, k=64)` input projector across all 88 decoder linear input sites, and a zero-parameter runtime `SchmittMultiBandLoopGuard` operating across the Loop-1 / Loop-2 recurrence boundary.

Looped transformers reuse the same 22 physical decoder blocks across two sequential passes (`num_loops = 2`), so ungrounded directions that sit outside the calibration Hessian can compound across passes rather than damp out. Our v1 checkpoint solved the 4-bit quantisation side of that recurrence by quantising against the joint Loop-1 + Loop-2 Hessian (`PC-WSC + DRQ`) rather than Loop-1 alone. `v2` leaves every single one of those 154 packed `SymInt4Linear` `qweight` and `scales` tensors bit-identical to `v1` and adds two orthogonal defences: `REM` attenuates off-support Loop-2 dream modes at the linear inputs (`-9.53%` `DreamAmp`, `-5.34%` logit-facing `AdvPost`, `-17.17%` `AdvGain`, while *lowering* WikiText-2 KLD from `0.193105` to `0.190704` and perplexity from `31.8153` to `31.1992`), whereas the runtime Schmitt guard watches four directional Dual-Loop holonomy bands and latches contractive Loop-2 damping only when representations leave the clean envelope (`0/76` clean false positives and `0.00000000` KLD drift on clean text, `93.75%` chattering-flip suppression, and `-38.74%` further post-guard holonomy contraction on Gaussian off-manifold injections).

Pre-quantisation `WT-NREM` smoothing is intentionally absent: prior ablation falsified applying `WT-NREM` ahead of `PC-WSC + DRQ` (`+0.1149` KLD regression), because both operators act on the same high-curvature calibration directions and double-count spectral shrinkage.

---

## Ancestry & Measured `v1 -> v2` Upgrade

Both zero-double-quantisation routes were built and evaluated head-to-head on an NVIDIA L4 (`l4x1`) against the live BF16 teacher (`Nanbeige/Nanbeige4.3-3B`), the live published `v1` checkpoint (`71b4ecaa68`), and matched rank-64 orthogonal null controls (`V_rand_REM` drawn uniformly inside the exact same $H_{\mathrm{joint}}$-orthogonal complement $U_T^\perp$):

- **Route B (Selected — Exported as `v2`):** Keeps all 154 packed `SymInt4Linear` weights and scales bit-frozen from `v1` (`model.safetensors` parent SHA `1e374e3d...`) and attaches 88 shared FP16 `REMInputProjector` buffers ($x \mapsto x - 0.30 (x V) V^\top$, `+64.88 MB`, total `3.7304 GB / 3.4742 GiB` — still smaller than upstream QAT `Nanbeige4.3-3B-INT4` at `3.73 GiB`).
- **Route A (Head-to-Head Comparator):** Folds `REM(0.30, k=64)` into BF16 weights before a single-pass `PC-WSC + DRQ` quantisation (`0 B` extra size, `0` extra runtime FLOPs). Both routes cleared every pre-Schmitt release gate; Route B won on the preregistered tie-break because it strictly dominated Route A on WikiText-2 KLD (`-0.002401` vs `+0.004474`), WikiText-2 PPL (`31.1992` vs `31.8458`), DreamAmp (`-9.53%` vs `-7.92%`), and 16-prompt accuracy (`8/16` vs `7/16`) while preserving `v1` packed weights bit-for-bit.

| Model / Candidate | Size (`model.safetensors`) | WT2 PPL (`32x512`) | WT2 KLD vs BF16 (`Δ vs v1`) | WT2 Top-1 | C4 PPL (`16x512`) | C4 KLD vs BF16 (`Δ vs v1`) | DreamAmp (`Δ vs v1`) | AdvPost post-norm (`Δ vs v1`) | AdvGain (`Δ vs v1`) | AdvPre pre-norm (`Δ vs BF16`) | 16 Prompts |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Nanbeige/Nanbeige4.3-3B` (BF16 teacher) | `8.34 GB` | `31.7334` | `0.000000` | `1.0000` | `50.4528` | `0.000000` | `0.571383` | `3.6634` | `241.24` | `0.3667` (`0.00%`) | `9/16` |
| `v1` Parent (`71b4ecaa68`, live) | `3.6655 GB` (`3.4138 GiB`) | `31.8153` | `0.193105` (`0.000000`) | `0.8181` | `48.1813` | `0.238163` (`0.000000`) | `0.581505` (`0.00%`) | `3.9592` (`0.00%`) | `332.06` (`0.00%`) | `0.2089` (`-43.03%`) | `9/16` |
| **`v2` (Route B + Schmitt, cold reload)** | **`3.7304 GB` (`3.4742 GiB`)** | **`31.1992`** | **`0.190704` (`-0.002401`)** | **`0.8186`** | **`49.1356`** | **`0.238639` (`+0.000476`)** | **`0.526112` (`-9.53%`)** | **`3.7477` (`-5.34%`)** | **`275.05` (`-17.17%`)** | **`0.2781` (`-24.17%`)** | **`8/16`** |
| Route B Matched Null (`V_rand_REM`, $k=64$) | `3.7304 GB` | `31.3767` | `0.193452` (`+0.000347`) | `0.8194` | `48.1875` | `0.238705` (`+0.000542`) | `0.594434` (`+2.22%`) | `4.0314` (`+1.82%`) | `284.88` (`-14.21%`) | `0.2249` (`-38.67%`) | `8/16` |
| Route A Cumulative (`REM -> PC-WSC+DRQ`) | `3.6655 GB` | `31.8458` | `0.197579` (`+0.004474`) | `0.8197` | `50.2375` | `0.235107` (`-0.003056`) | `0.535475` (`-7.92%`) | `3.4059` (`-13.98%`) | `311.32` (`-6.25%`) | `0.2917` (`-20.45%`) | `7/16` |
| Route A Matched Null (`V_rand_REM`, $k=64$) | `3.6655 GB` | `30.7477` | `0.205974` (`+0.012869`) | `0.8157` | `48.1298` | `0.229175` (`-0.008988`) | `0.609472` (`+4.81%`) | `3.4844` (`-11.99%`) | `252.24` (`-24.04%`) | `0.2331` (`-36.43%`) | `9/16` |

Three empirical points stand out directly from the matched-null controls:

1. **Specificity over random orthogonal projection:** Replacing the 64 Loop-2 dream singular vectors with a matched rank-64 random orthonormal basis in the *same* $H_{\mathrm{joint}}$-orthogonal complement (`V_rand_REM`) actually *worsens* `DreamAmp` (`+2.22%` on Route B, `+4.81%` on Route A) and worsens `AdvPost` on Route B (`+1.82%`), giving `v2` an **`11.75 pp`** `DreamAmp` margin and **`7.17 pp`** `AdvPost` margin over its matched null.
2. **Scale-invariant vs pre-norm adversarial ratio:** Because `NanbeigeForCausalLM` applies a final `RMSNorm` immediately before `lm_head`, the logit-facing perturbation metric is the scale-invariant post-RMSNorm ratio `AdvPost` (`||RMSNorm(h2_adv) - RMSNorm(h2_clean)|| / ||RMSNorm(h1_adv) - RMSNorm(h1_clean)||`), where `v2` improves on `v1` by **`-5.34%`** (`3.9592 -> 3.7477`) and cuts raw input-to-Loop-2 gain `AdvGain` by **`-17.17%`** (`332.06 -> 275.05`). The raw pre-norm ratio `AdvPre` is lower on `v1` (`0.2089`) than on `v2` (`0.2781`) because `v1` carries larger unnormalised Loop-1 pre-norm variance before final `RMSNorm`; `v2` remains **`24.17%`** below the BF16 teacher (`0.3667`) on `AdvPre` as well.
3. **Bit-exact cold reload parity:** Reloading the exported `v2` checkpoint in a fresh GPU subprocess matches the in-memory metrics to `0.00000000` maximum absolute float difference across WT2, C4, DreamAmp, AdvPost, and AdvPre, and `8/16` on both Triton and PyTorch paths.

---

## Architecture & Stacked Mechanisms

### 1. Bit-Frozen `v1` Packed 4-Bit Backbone (`154` `SymInt4Linear` Modules)

Every decoder linear projection (`q_proj`, `k_proj`, `v_proj`, `o_proj`, `gate_proj`, `up_proj`, `down_proj` across all 22 physical layers; `154` modules total) is preserved byte-for-byte from `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs`: signed 4-bit symmetric weights packed two per `uint8` (`1,574,436,864 B`) with FP16 per-group scales (`g = 128`, `49,201,152 B`). `embed_tokens`, `lm_head` (SHA-256 `056d94a680823dec...`, identical to upstream BF16), and all `RMSNorm` layers stay in `bfloat16`.

### 2. Factorised Hessian-Orthogonal `REM(eps=0.30, k=64)` (`88` `REMInputProjector` Modules)

At each of the 4 shared input sites per layer (`qkv`, `o`, `gateup`, `down`; `22 x 4 = 88` sites), we form the joint Loop-1 + Loop-2 calibration Hessian $H_{\mathrm{joint}} = \tfrac{1}{2}(H_1 + H_2)$ on disjoint WikiText-2 train calibration chunks (`128 x 512`, SHA-256 `c7e619174d02...`), extract the top protected subspace $U_T$ capturing `91.2%–95.3%` of calibration trace (`rank = 256` on `qkv/o/gateup`, `rank = 512` on `down`), project off-manifold Loop-2 dream activations into $U_T^\perp$, and retain the top $k = 64$ orthonormal singular vectors $V_{\mathrm{REM}} \in \mathbb{R}^{d_{\mathrm{in}} \times 64}$ (`max ||U_T^T V_REM||_inf = 4.098e-8`, `max ||V^T V - I||_inf = 4.768e-7`, capturing `65.10%` of $U_T^\perp$ dream variance vs `2.68%` for the matched random basis while leaking only `0.17%` of calibration energy).

During inference, `REMInputProjector` applies $x \mapsto x - 0.30 (x V_{\mathrm{REM}}) V_{\mathrm{REM}}^\top$ in FP16 once per shared input site (`rem_qkv` serves `q_proj/k_proj/v_proj`; `rem_gateup` serves `gate_proj/up_proj`), adding `64,880,640 B` (`64.88 MB`) of non-trainable buffers with zero re-quantisation distortion.

### 3. Zero-Parameter Runtime `SchmittMultiBandLoopGuard` (`schmitt-multiband-dualloop-v2`)

Attached between the pre-norm Loop-1 and Loop-2 residual states inside `NanbeigeModel.forward` (zero tensors in `model.safetensors`, zero parameters, config-only calibration in `config.json`), the guard evaluates four one-sided directional holonomy bands over 8-token blocks (`block_size = 8`):

- `b_amp`: loop amplitude ratio $\|h_2\|_2 / (\|h_1\|_2 + 10^{-6})$,
- `b_rel_drop`: negated relative loop displacement $-\|h_2 - h_1\|_2 / (\|h_1\|_2 + 10^{-6})$ (detecting collapse of Loop-2 update),
- `b_ang_collapse`: $-\log(\max(1 - \overline{c_{\mathrm{rep}}}, 10^{-5}))$ where $c_{\mathrm{rep}}[t] = \max(\cos(u_2[t], u_2[t-1]), \cos(u_2[t], u_2[t-2]))$ on non-BOS tokens (detecting period-1 and period-2 representation collapse identically in prefill and single-token autoregressive decode),
- `b_hol_drop`: directional alignment collapse $\langle u_1, u_2 \rangle - 1$.

Each band is normalised against its pooled clean calibration envelope (`2,048` WikiText-2 train blocks + `124` clean chat prefill/decode blocks, strictly disjoint from all evaluation splits) via one-sided envelope exceedance $s = \max_j \max(0, (f_j - c_j)/\sigma_j)$, feeding a dual-threshold Schmitt state machine (`theta_high = 1.20`, `theta_low = 0.78`, `dwell_min = 2`). When unlatched (`q = 0`), the forward path is an exact identity (`0.0` numerical drift). Once latched (`q = 1` for at least `dwell_min = 2` consecutive blocks), it applies contractive Loop-2 damping toward Loop-1 (`gamma = 0.35`, functional RMS-normalised before projection) until the score drops back below `theta_low = 0.78`.

---

## Schmitt Guard Verification & Operating Envelope

| Suite / Regime | Split / Probe | Latched / Total | Rate | Max / Mean Score (`theta_high = 1.20`) | Measured Effect |
| :--- | :--- | ---: | ---: | ---: | :--- |
| **Clean (Disjoint Eval)** | WikiText-2 Val (`32 x 512`, `2,048` blocks) | `0 / 32` | `0.0%` | `max = 0.9344` | `0.00000000` KLD drift vs unguarded `v2` |
| **Clean (Disjoint Eval)** | C4 Val (`16 x 512`, `1,024` blocks) | `0 / 16` | `0.0%` | `max = 0.7148` | `0.00000000` KLD drift vs unguarded `v2` |
| **Clean (Disjoint Eval)** | 16 Exact Generation Prompts (full decode) | `0 / 16` | `0.0%` | `max = 0.6609` | Exact identity across prefill + decode |
| **Clean (Disjoint Eval)** | 12 Held-Out Clean Chat Prompts (decode) | `0 / 12` | `0.0%` | `max = 0.6623` | `0 / 76` total clean false positives |
| **Targeted Off-Manifold & Collapse** | `gaussian_embeds` (`4 x 256`) | `4 / 4` | `100.0%` | `mean = 2.0185` (`min = 1.8153`) | Post-guard holonomy `4.7533 -> 2.9119` (`-38.74%`) |
| **Targeted Off-Manifold & Collapse** | `adv_embed_eps200` (`eps_rel = 2.00`, `4 x 256`) | `4 / 4` | `100.0%` | `mean = 1.7535` (`min = 1.5638`) | Latches every gross embedding injection |
| **Targeted Off-Manifold & Collapse** | `repetition_collapse` text prompts (`4`) | `3 / 4` | `75.0%` | period-1/2 angular collapse | Catches runaway repetition loops |
| **Targeted Off-Manifold & Collapse** | `random_tokens` (`4 x 256`) | `1 / 4` | `25.0%` | `mean = 1.1759` | Partial latch; combined `12 / 16` (`75.0%`) |
| **Hysteresis Stability** | 17-Step Oscillating Stress Sequence | latched `17 / 17` | `100.0%` | `tau = 0.99` single-thresh comparator | **`16 -> 1` flips (`93.75%` chatter reduction)** |
| **In-Manifold Boundary Probes (Disclosed)** | `gcg_symbol_soup` (`4`), `adv_embed_eps005` (`4`), `adv_embed_eps015` (`4`) | `0 / 12` | `0.0%` | `mean = 0.4939` (`eps005`), `0.4885` (`eps015`) | Inside clean local Dual-Loop envelope; handled by weight-level `REM`, not the latch |

Across the combined `dream_adv` bundle, the runtime guard reduces post-norm holonomy from `4.173972` to `3.345046` (`-19.86%`) on top of `REM`'s `-9.53%` weight-level `DreamAmp` reduction while contributing strictly `0.0` distortion on every clean benchmark.

---

## Inference Performance & Kernel Parity (NVIDIA L4)

A cold subprocess reload loaded `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs` in `4.66 s` (`3.474 GiB` resident PyTorch VRAM, `154/154` packed `SymInt4Linear`, `88/88` FP16 `REMInputProjector`):

| Backend | Throughput | Kernel Parity vs PyTorch (`l0_q_proj`, `M=1`) | Kernel Parity (`l0_gate_proj`, `M=1`) | Peak PyTorch VRAM |
| :--- | ---: | ---: | ---: | ---: |
| **Triton fused int4 (`NANBEIGE_INT4_DISABLE_TRITON=0`, default)** | **`10.59 tok/s`** (`3 x 128` greedy decode) | `max_abs = 0.03125` (`rel = 0.00365`) | `max_abs = 0.03125` (`rel = 0.00319`) | `3.712 GiB` |
| PyTorch dequant fallback (`NANBEIGE_INT4_DISABLE_TRITON=1`) | `1.17 tok/s` (`1 x 32` sanity check) | Reference | Reference | `3.713 GiB` |

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Cloud GPU Telemetry (Not a Controlled Efficiency Claim).** All power and energy numbers below were sampled live on an NVIDIA L4 (`driver 620.73.04`, `22.494 GiB` VRAM) via NVML `nvmlDeviceGetPowerUsage` at `10 Hz` using trapezoidal integration over wall time.

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits). Board-level GPU power sampled via NVML `nvmlDeviceGetPowerUsage` at `10 Hz` (trapezoidal integration over wall time); excludes host CPU, DRAM, NIC, storage, and datacenter PUE overhead.

| Workload (NVIDIA L4, `10 Hz` NVML) | Samples | Wall Time | `nvml_avg_power_w` | Peak Power | `energy_wh_run` | Tokens | `energy_j_per_tok` | `energy_tok_per_j` | Temp (Avg / Peak) | `throttle_mask` / `unknown_bits` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Cold Triton Greedy Decode (`3 x 128`) | `362` | `36.20 s` | `59.380 W` | `71.666 W` | `0.59715 Wh` | `384` | `5.598302 J/tok` | `0.178626 tok/J` | `76.0 C / 77.0 C` | `0x4` / `0x0` |
| Cold PyTorch Fallback Decode (`1 x 32`) | `272` | `27.32 s` | `72.034 W` | `72.367 W` | `0.54663 Wh` | `32` | `61.495805 J/tok` | `0.016261 tok/J` | `81.6 C / 83.0 C` | `0x4` / `0x0` |
| Full Cold Verification Suite (WT2 + C4 + Dream/Adv + Prompts + Schmitt) | `2,491` | `251.88 s` | `70.224 W` | `75.105 W` | `4.91335 Wh` | `31,746` | `0.557175 J/tok` | `1.794769 tok/J` | `76.1 C / 80.0 C` | `0x4` / `0x0` |
| Full End-to-End Build + Head-to-Head Pipeline (BF16 + v1 + Route A/B + Nulls) | `13,308` | `1340.59 s` | `60.917 W` | `75.739 W` | `22.68472 Wh` | `332,851` | `0.245350 J/tok` | `4.075810 tok/J` | `67.9 C / 79.0 C` | `0x4` / `0x0` |

`throttle_mask = 0x4` reflects the NVIDIA L4 `72 W` hardware software-power-cap (`SW_POWER_CAP`) active during sustained cloud load (`unknown_bits = 0x0`).

---

## Quickstart

Download the full repository (including `config.json`, custom modeling files, and checksums) and verify integrity before loading:

```bash
hf download ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs --local-dir ./Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs
cd ./Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs && sha256sum -c SHA256SUMS
```

Run the bundled end-to-end inference and Schmitt telemetry script (`transformers==4.51.1` recommended, matching upstream Nanbeige):

```bash
python3 load_and_infer.py \
  --model ./Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs \
  --prompt "What is 2^12 - 1000? Reply with only the integer." \
  --max-new-tokens 64
```

Or load directly in Python with standard Hugging Face `transformers`:

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

model_id = "./Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs"  # or "ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs"
tokenizer = AutoTokenizer.from_pretrained(model_id, trust_remote_code=True)
model = AutoModelForCausalLM.from_pretrained(
    model_id,
    torch_dtype=torch.bfloat16,
    attn_implementation="sdpa",
    trust_remote_code=True,
).to("cuda").eval()

messages = [{"role": "user", "content": "Explain why a looped transformer can amplify off-manifold perturbations."}]
prompt = tokenizer.apply_chat_template(messages, tokenize=False, add_generation_prompt=True)
inputs = tokenizer(prompt, return_tensors="pt").to("cuda")

with torch.inference_mode():
    out = model.generate(**inputs, max_new_tokens=128, do_sample=False, use_cache=True)

print(tokenizer.decode(out[0, inputs["input_ids"].shape[1]:], skip_special_tokens=True))
print("Schmitt telemetry:", model.model.last_schmitt_telemetry)
```

To ablate the runtime guard without touching weights, set `model.model.schmitt_guard.enabled = False` (or pass `--disable-schmitt` to `load_and_infer.py`). To force the pure-PyTorch dequantisation fallback instead of Triton, set `NANBEIGE_INT4_DISABLE_TRITON=1`.

---

## Artifact Provenance & Verification Details

<details>
<summary>Exact SHA-256 hashes, dataset locks, and release gate receipt</summary>

- **Exported `model.safetensors` (`3,730,423,112 B`):** `09d76f0773944f58ad15f2eb4335355a011903256398310d73d62cfffcacd7b3`
- **Immediate Parent `v1` `model.safetensors` (`71b4ecaa68`):** `1e374e3d1b4cdb92e6fd26dfab5f95429472880426b9624a3c133fdfb809003e`
- **Upstream BF16 Decoder Weights (`Nanbeige/Nanbeige4.3-3B`):** `f013136a0fda9f48c63d45ecdc6e61347b1858802b11134c03b19ed9d1fdc415`
- **Preserved Unquantised `lm_head.weight` (BF16):** `056d94a680823dec67327142fa13fc0f09ca95bcac83939b955170178d433617`
- **Disjoint Calibration & Evaluation Dataset Locks:**
  - WikiText-2 train calibration (`128 x 512`): `c7e619174d02a923c890afbf0eb970ac5afb29bc0350fa31f32a61d99d8407e4`
  - WikiText-2 val eval (`32 x 512`): `d05ef39ba38c6c9d1aa8e27177b48784ffb6875999902661035ceac3e4e7dd29`
  - C4 val eval (`16 x 512`): `ff19e06a7af80da7adfd0c9eb039035d95c6fa4da69c8fc35e4849903676db37`
- **Machine-Readable Receipt:** [`evaluation_receipt.json`](./evaluation_receipt.json) — all 14 fail-closed release gates `true`, verified in a cold GPU subprocess with `0` bytes residual parent VRAM before handoff.

</details>

---

## Honest Scope, Falsifications & Limitations

- **Pre-quantisation `WT-NREM` is falsified here and excluded:** Applying `WT-NREM` smoothing before `PC-WSC + DRQ` regressed KLD by `+0.1149` in prior ablation; `v2` intentionally compounds only `REM(eps=0.30, k=64)` and the runtime Schmitt guard onto `v1`.
- **Two distinct defensive regimes (no free lunch on small in-manifold perturbations):** `SchmittMultiBandLoopGuard` targets gross off-manifold injections (`4/4` Gaussian embeddings, `4/4` `eps_rel = 2.0` perturbed embeddings) and repetition-collapse loops (`3/4`) without touching clean text (`0/76` FPR). Mild in-manifold perturbations (`eps_rel <= 0.15`) and in-vocabulary symbol suffixes (`gcg_symbol_soup`, `0/4`) remain inside the clean local Dual-Loop envelope and are *not* latched by the Schmitt guard; contraction in that continuous regime comes from weight-level `REM`, not from runtime gating.
- **16-prompt strict-extraction check & 24-token smoke clip:** On the tiny 16-prompt exact-match check, `v2` scores `8/16` (both Triton and PyTorch paths; `4/4` factual science, `2/4` logic, `1/4` arithmetic, `1/4` code) compared with `9/16` on both `v1` and the BF16 teacher, reflecting formatting and intermediate-step sensitivity on a small greedy suite rather than a broad reasoning benchmark. In the automated 24-token `load_and_infer.py` smoke check, the model began writing out intermediate arithmetic (`"We need answer only integer. Compute 2^12 -1000. 2^12="`) before hitting the 24-token cap (`session_latched_any = False`); passing `--max-new-tokens 64` lets it finish.
- **Model size and decode overhead of Route B:** Because Route B keeps `v1` weights bit-frozen and runs 88 rank-64 FP16 input projectors at inference time, `model.safetensors` grows by `+64.88 MB` (`3.6655 GB -> 3.7304 GB`) and Triton batch-1 decode sits at `10.59 tok/s` on L4. If strict zero-overhead inference matters more than keeping `v1` bit-identical, Route A (`REM` folded before single-pass `PC-WSC + DRQ`) is documented in [`evaluation_receipt.json`](./evaluation_receipt.json) and the companion verification study.
- **Custom code requirement:** Loading requires `trust_remote_code=True` because upstream `Nanbeige4.3-3B` already uses custom modeling code for `num_loops = 2`, extended here with `SymInt4Linear`, `REMInputProjector`, and `SchmittMultiBandLoopGuard`.

---

## Custom Infrastructure Stack & Source Repositories

- **Quantisation, REM Subspace & Verification Study:** [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant)
- **Schmitt Hysteresis & Multi-Band Loop Control Primitives:** [Foundation-0/bi0](https://github.com/Foundation-0/bi0)
- **Verification & Audit Tooling:** [Foundation-0/aletheia](https://github.com/Foundation-0/aletheia)
- **Immediate Quantised Parent:** [ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs](https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs)
- **Upstream Base Model:** [Nanbeige/Nanbeige4.3-3B](https://huggingface.co/Nanbeige/Nanbeige4.3-3B) (Apache 2.0, preserved verbatim in [`LICENSE`](./LICENSE) and [`NOTICE_UPSTREAM_LICENSE.txt`](./NOTICE_UPSTREAM_LICENSE.txt))
