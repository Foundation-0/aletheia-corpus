# Flagship GGUF + Sealed 2-Bit KV Braid Release Architecture & Credit Execution Plan (2026-12-12)

Shipping strong lattice quantizers inside custom runtime wrappers strands almost all organic adoption: across `51` public `ahrazzle/*` models (`19,975` cumulative downloads as of `2026-12-12T21:00Z`), our single `GGUF` release (`ahrazzle/Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw`, `708` downloads in `4.2` days = **`168.3` downloads/day**) nearly matches our #1 Day-0 formal-prover release (`ahrazzle/SiliGoedel-V3`, `1,275` downloads = **`170.5`/day**) despite targeting an older base model, whereas custom-kernel checkpoints without drop-in `llama.cpp` decoding plateau at `7.5–15.3`/day. Meanwhile, compressing weights and the key-value cache independently leaves an uncompensated shift in every attention head's pre-rotary key mean (`2.74%` mean, `5.43%` max after one `4.50 bpw` feedback pass), degrading centered 2-bit KV caches unless calibration is closed across the quantized checkpoint itself.

This plan specifies the reproducible `4.50 bpw` `GGUF v3` + `2.3671875 bpe` sealed 2-bit KV release pipeline (`run_flagship_braid_hf_release.py`), reconciles expiring and active compute grants (`~35.0` hours before the `2026-12-13 23:59 PT` competition cutoff), and provides a drop-in public Hugging Face model card template with zero internal identifiers or host-path leaks.

---

## 1. Live `ahrazzle/*` Demand Telemetry & Compute Credit Burn Table (`2026-12-12T21:00Z`)

### 1.1 Portfolio Pull Leaders (`51` Public Models = `19,975` Downloads; `4` Datasets = `326` Downloads)

| Rank (Velocity) | Public Repository (`ahrazzle/*`) | Downloads (`All` / `30d`) | Daily Velocity | Format (`library_name`) | Upstream Base & Demand Signal |
| :---: | :--- | :---: | :---: | :--- | :--- |
| **1** | `SiliGoedel-V3` | `1,275` | **`170.5/d`** | `custom-cuda` | `PrincetonPLI/Goedel-Prover-V3` (`27.4B` -> `8 GB` VRAM formal prover; `3.5×` official upstream volume) |
| **2** | `Gemma-3-27B-it-Siliquant-hA16BG128-b560s16-4.5bpw` | `708` (`+289` in `44h`) | **`168.3/d`** | **`gguf`** | `google/gemma-3-27b-it` (sole `gguf` release; **`3.8×–15.7×`** faster pull than `transformers`/`custom-cuda`) |
| **3** | `SiliQwen-4-35B-A3B-8GB-B2-Pro` | `920` | **`119.7/d`** | `custom-cuda` | `Qwen/Qwen4-35B-A3B` (`8,852` likes, `22.05M+` global GGUF ecosystem; `2,764×` upside from native GGUF) |
| **4** | `SilInkling-2-Mini-FormA` | `1,161` | `78.5/d` | `transformers` | `thinkingmachines/Inkling-2-Mini` (`26.4B`, `4,303` likes, `7.15M` community GGUF volume) |
| **5** | `SiliGemma-4-E2B-FormA` / `FormB-Native` | `884` / `858` | `59.0/d` / `57.2/d` | `transformers` / `custom-cuda` | `google/gemma-4-E2B-it` (consistent edge demand; `gemma-4-E4B-it` pulls `3.62M` 30d base downloads) |

*(Newly published `2026-12-12` `transformers` flagships `SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw` [`9` early downloads] and `SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw` lack `GGUF` counterparts, making `Qwen/Qwen3.5-9B` [`4.40M` 30d base downloads] and `google/gemma-4-E4B-it` [`3.62M` 30d base downloads] immediate zero-friction companion targets alongside `Qwen/Qwen4-35B-A3B`.)*

### 1.2 Expiring & Active Compute Credits Burn Table (`~35.0 h` to `2026-12-13 23:59 PT` / `2026-12-14 07:59 UTC`)

| Provider / Grant | Reconciled Balance | Hard Expiry / Hours Left | Wallet / SKU Constraint | Highest-Leverage Non-Wasted Allocation |
| :--- | :---: | :---: | :--- | :--- |
| **White Circle API (`$500.00`)** | **`$3.35` notional** (`1,340` events; `198,660` / `$496.65` = **`99.33%` deployed**) | **`2026-12-13 23:59 PT` (`~35.0 h`)** | Policy/Guardrail API (`$0.0025`/ev notional; `$0.00` billed; `0` 429s) | **HOLD AS RESERVE:** Grant is `99.33%` utilised across `5` modalities, `4` custom metrics, and `125/125` causal DAGs. Keep `1,340` events strictly for final `ft-meta` pre-push smoke if needed. |
| **Modal (`ahraz-arifuddin`, `$242.00` grants)** | **`~$0.00` buffer** (`$266.15` settled Dec 01–13 across `209` items; `0` active apps) | `None` (post-grant billing active) | `1x H200` `$4.54/hr` GPU (`~$6.68/hr` w/ `16 vCPU + 128 GiB`) | **FREEZE UNLESS TOPPED UP:** Do not launch unapproved runs. Keep `run_flagship_braid_hf_release.py` Modal-compatible (`$8.01` est for all 3 targets) only if console top-up is confirmed. |
| **Meta Free Window (`muse-ember-1.1`)** | **`$0.00` free tier** (paid `$0.58` promo lapsed `2026-12-09`) | **`2026-12-15` (`~2.5 d`)** | `api.meta.ai/v1` & OpenRouter `:free` (`HTTP 200` live) | **USE LIBERALLY AT `$0`:** Fast non-private triage, card/doc cross-checks, and zero-cost extraction before Dec 15 sunset. |
| **Hugging Face Jobs (`$150.00` grant)** | **`$121.16` remaining** (`$28.84` spent across `34` historical jobs; `0` active; `ZeroGPU 300/300`) | `None` | Hub-native `h200` (`141 GB`, `$5.00/hr`) & `rtx-pro-6000` (`96 GB`, `$2.75/hr`) | **PRIMARY FLAGSHIP H200 EXECUTION POOL (`$6.00` total for Top-3 Braid GGUFs):** Zero local upload bottleneck; downloads base shards at datacenter speed and stages verified artifacts directly. |
| **Daytona (`$300.00` sponsor grant)** | **`~$299.60` remaining** (`<$0.50` spent; `0` active sandboxes) | `None` | **CPU-only wallet `<= 4 vCPU / 8 GiB RAM / 10 GiB disk`** (`~$0.33/hr`, `~900` box-hours; no GPU SKUs) | **PARALLEL OFF-HOST CPU VERIFICATION (`$0.88` for Top-3):** Fan out `4 vCPU / 8 GiB` sandboxes for layer-sharded C11 `Q4_K`/`Q4_0` block checks, `llama.cpp b13171` bit-exact decode parity, ASan/UBSan, and `Lean 4.36.0` `leanchecker --fresh` gates. |
| **NVIDIA Brev (`$100.00` grant)** | **`~$14.18` remaining** (after Dec-12 H200 sprint; `0` active instances) | `None` | `RTX PRO 6000` (`$2.63–$4.04/hr`, `~3.5–5.4 h`) or `1x H200` (`$6.48/hr`, `~2.2 h`) | **BLACKWELL `sm_120` KERNEL BENCHMARK RESERVE:** Hold for privileged `ncu` PTX/SASS counter runs where `hf jobs` containers lack hardware counter access. |

---

## 2. Synthesized Braided Quantization Architecture & Honest Obstruction Ledger

Every stage in `run_flagship_braid_hf_release.py` composes only empirically winning mechanisms while enforcing hard code interlocks (`OBSTRUCTION_POLICY`) against refuted or mixed variants:

| Plane / Mechanism | Source Evidence | Verified Win Included in Flagship Recipe | Honest Obstruction Strictly Excluded |
| :--- | :--- | :--- | :--- |
| **1. `4.50 bpw` Weight Export (`Q4_K` + `Q4_0` Direct GGUF v3)** | [`Moissanite-Labs/siliquant#153`](https://github.com/Moissanite-Labs/siliquant/pull/153) (`1670cef9`) | Regularized activation-Hessian $H_a = H + 0.15\,\mathrm{tr}(H)I/K$ diagonal-weighted scale/intercept grid search (`256`-col `Q4_K` on `down_proj`, `32`-col `Q4_0` on remaining projections, `Q8_0` embeddings) + **monotone reverse-Cholesky causal feedback** ($U = R^{-1}$), accepting binary64 $e^T H_a e$ drops only. Cut matched-byte `210`-projection forward KL by **`-20.92%`** (`0.093099` vs `0.117733` nats) and PPL (`13.2098` vs `13.5578`) vs stock `llama.cpp + imatrix` with **`0` custom GGML inference operators**. | **Single-role `PC1` PPL split:** On `down_proj`-only exports, 1 refinement pass lowered KL (`0.01715` vs `0.01852`) but raised PPL by `+0.0435` vs `0` passes (`12.3370`). Pipeline therefore scores **both `PC0` (`--passes 0`) and `PC1` (`--passes 1`)** and fails closed unless both PPL and KL beat byte-matched `stock + imatrix`. |
| **2. Symmetric Matrix Whitening (`Z10` vs Reverse Cholesky)** | [`Moissanite-Labs/siliquant#154`](https://github.com/Moissanite-Labs/siliquant/pull/154) (`2484cce7`) | Keep **reverse Cholesky** ($H_a = R R^T$, `5.64 ms` at $n=256$) exclusively for sequential row feedback. | **NO `Z10` Zolotarev Whitening (`allow_z10_whitening = False`):** Despite $1.35 \times 10^{-12}$ accuracy, `Z10` (`13.09 ms` at $n=256$) lost to LAPACK `eigh` (`5.75 ms`) and took `2.32×–5.54×` longer than triangular factorization while breaking causal triangular structure. |
| **3. Quantized-Weight Key Recalibration (`Own` `k_bias` + `k_rms`)** | [`Moissanite-Labs/siliquant#154`](https://github.com/Moissanite-Labs/siliquant/pull/154) (`2484cce7`) | Measure pre-RoPE per-head key means $\bar{k}_{W}$ (`FP16`) and centered RMS $\sigma_h$ (`FP16`) on the **quantized GGUF model's own forward pass**, subtracting rotated $R_t \bar{k}_{W}$ from post-RoPE keys (`-0.2078` PPL and `-0.00472` nats KL gain on `PC1 + Balanced 1`). | **NO Uncalibrated FP32 `k_bias` (`allow_uncalibrated_fp32_kbias = False`):** Quantized weights shift pre-RoPE key centers by `2.74%` mean / `5.43%` max (`PC1`) and `3.54%` / `8.46%` (`PC0`). |
| **4. Cross-Head `GT-Thorp` + 2-Bit Modular-Wrap Sealed KV (`2.3671875 bpe`)** | [`Moissanite-Labs/siliquant#154`](https://github.com/Moissanite-Labs/siliquant/pull/154) & [`Moissanite-Labs/pc-wsc#12`](https://github.com/Moissanite-Labs/pc-wsc/pull/12) (`23e1d4eb`) | Sealed `64`-token blocks (`1,212 B`/head-plane = `2.3671875 bpe`, row-0 `Q8` anchor + `63` 2-bit rows): **`Balanced 1`** (`Own` centering + per-head RMS division + involutory reflection $I - \frac{2}{n_h}\mathbf{1}\mathbf{1}^T$ + **1 Thorp sweep** + seed-71 signed FWHT; **`-21.43%` joint PPL, `-52.80%` joint KL, $\eta = 1.0121$**) evaluated alongside **`Centered Hadamard + 2-Bit Modular-Wrap`** (**`-65.04%` 2-bit KV KL**, `0.04582` vs `0.13107` nats). | **NO `Compact` `3.95 bpw` Q3 GGUF** (destructive $\eta = 1.2706$, `33.74` FP32-KV PPL); **NO `2.5-bpw` 2-bit weight wrap** (`11.50` vs `9.02` KL obstruction); **NO rank-two wrap**; **NO 2-sweep Thorp** (`0.29167` coherence spike); **NO FP32-weight GT-Thorp claim**; **NO 3-bit KV wrap claim** (PPL split vs Centered KIVI). |
| **5. Non-Simplex Four-Cube Sphere Cover (`m=4`)** | [`Foundation-0/incentre-lattices#121`](https://github.com/Foundation-0/incentre-lattices/pull/121) (`15ea5092`) | Excluded from v1 production GGUF+KV braid; retained strictly as an experimental research baseline. | **MIXED Trade-off Excluded:** While `m=4` split four-cube lowered 3-bit cache KL (`0.73853` vs `0.76841`), it raised `p99.9` chord (`1.06166` vs `0.96045`) and weight MSE (`0.01577` vs `0.01539`), where `D4`/`E8` still lead. |

---

## 3. Top 3 Pareto Target Models & Costed Execution Schedule

Selected by multiplying **global Hugging Face GGUF demand** × **existing `ahrazzle/*` baseline validation** × **permissive `apache-2.0` license inheritance**:

| Priority | Base Model & Architecture | Target Public Repo (`ahrazzle/*`) | Architecture Guards Enforced | Est. GGUF Size | H200 Wall Time | **HF Jobs H200 Cost (`$5.00/hr`, Recommended)** | Modal H200 Cost *(if topped up)* | Daytona CPU Verify (`$299.60` pool) |
| :---: | :--- | :--- | :--- | :---: | :---: | :---: | :---: | :---: |
| **#1** | **`Qwen/Qwen4-35B-A3B`** (`qwen4_moe`, `35B`+PLE / `3B` active, `apache-2.0`) | `ahrazzle/SiliQwen-4-35B-A3B-PCWSC-Braid-GGUF` | Bit-exact co-packed BF16/F16 PLE & router invariance; Unicode NFC prompt normalisation | `~16.40 GiB` | `~38 min` | **`$3.17`** | `$4.23` | `$0.44` (`4` CPU shards × `20m`) |
| **#2** | **`Qwen/Qwen3.5-9B`** (`qwen3_5` dense, `4.40M` 30d base dls, `apache-2.0`) | `ahrazzle/SiliQwen-3.5-9B-PCWSC-Braid-GGUF` | Per-head Q/K RMSNorm preservation; NFC normalisation; pairs with Dec-12 `E8Y` `transformers` release | `~5.25 GiB` | `~18 min` | **`$1.50`** | `$2.00` | `$0.22` (`2` CPU shards × `20m`) |
| **#3** | **`google/gemma-4-E4B-it`** (`gemma4`, `3.62M` 30d base dls, `apache-2.0` + Gemma 4 Terms) | `ahrazzle/SiliGemma-4-E4B-it-PCWSC-Braid-GGUF` | Explicit `bos_token_id = 2` grounding; sandwich post-norm low-rank Cholesky guard (`0` pivot failures) | `~4.65 GiB` | `~16 min` | **`$1.33`** | `$1.78` | `$0.22` (`2` CPU shards × `20m`) |
| **Total** | **3 Flagship GGUF + KV Releases** | `$HOME/hf-releases/<RepoSlug>/` | Fail-closed Pareto gate (`PPL` & `KL` < `stock + imatrix` at `<=` bytes) + `100 Hz` NVML receipt | `~26.30 GiB` | **`~72 min`** | **`$6.00`** *(4.95% of `$121.16` HF pool)* | `$8.01` *(frozen)* | **`$0.88`** *(0.29% of `$299.60` pool)* |

*(Optional #4 follow-up at `~$2.50` HF Jobs H200: `PrincetonPLI/Goedel-Prover-V3` -> `ahrazzle/SiliGoedel-V3-PCWSC-Braid-GGUF`, sharing the exact `qwen3_5` architecture of Target #2 to convert our `#1` `170.5/day` formal-prover audience into native `llama.cpp` / Ollama users.)*

---

## 4. Public Hugging Face Model Card Template (`README.md`)

> Copy or render directly via `run_flagship_braid_hf_release.py` into `$HOME/hf-releases/<RepoSlug>/README.md` **before** computing `SHA256SUMS` and `verification_receipt.json["file_sha256"]`. Verified `0` internal identifiers, `0` local filesystem paths, complete upstream license inheritance, root `config.json` full-repo fetch discipline, and mandatory provisional NVML disclaimer.

```markdown
---
library_name: gguf
license: apache-2.0
license_link: https://huggingface.co/<upstream-owner>/<upstream-repo>/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - <upstream-owner>/<upstream-repo>
language:
  - en
tags:
  - gguf
  - siliquant
  - lattice-quantization
  - kv-cache
  - llama-cpp
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/<repo-slug>">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/siliquant">GitHub</a> |
  <a href="https://huggingface.co/<upstream-owner>/<upstream-repo>/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/<upstream-owner>/<upstream-repo>/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# <Model Display Name>

Quantizing weights and compressing the key-value cache are usually treated as independent steps, yet 4-bit weight rounding shifts every attention head's pre-rotary key mean enough to degrade centered low-bit caches downstream. `<repo-slug>` pairs a `4.50 bpw` Hessian-calibrated `GGUF v3` export of `<upstream-owner>/<upstream-repo>` — runnable directly through stock `llama.cpp` and Ollama `Q4_K` / `Q4_0` decoders with zero custom weight operators — with a recalibrated `2.3671875 bpe` sealed 2-bit KV sidecar.

Key architectural and empirical properties in this release:

* **Matched-Byte `Q4_K` / `Q4_0` Weight Fitting (`4.50 bpw`)** – Fits `256`-column `Q4_K` (`down_proj`) and `32`-column `Q4_0` projection grids against the regularized input Gram $H_a = H + 0.15\,\mathrm{tr}(H)I/K$, propagates quantization residuals causally via reverse Cholesky $U = R^{-1}$ ($H_a = R R^T$), and accepts refinement iterates only when binary64 $e^T H_a e$ strictly decreases.
* **Quantized-Weight Key-Center & Key-RMS Recalibration** – Measures pre-RoPE per-head key means $\bar{k}_{W}$ and centered RMS $\sigma_h$ on the quantized GGUF model's own forward pass rather than reusing FP32 statistics, removing the `2.7%–5.4%` key-center drift introduced by weight quantization.
* **RMS-Balanced Cross-Head `GT-Thorp` + 2-Bit Sealed KV Sidecar (`2.3671875 bpe`)** – Applies per-head RMS balancing, an exact rational involutory cross-head reflection ($I - \frac{2}{n_h}\mathbf{1}\mathbf{1}^T$), a single orthogonal Thorp coordinate-matching sweep, and seed-71 signed Walsh-Hadamard mixing (with optional 2-bit centered modular-wrap folding when held-out perplexity and forward KL both improve), keeping joint weight-cache interference additive ($\eta \le 1.05$).

## **Models Overview**

Every linear projection decodes through standard little-endian GGML `Q4_K` (`144 B` per `256` weights = `4.50 bpw`) and `Q4_0` (`18 B` per `32` weights = `4.50 bpw`) block layouts, while token embeddings remain in `Q8_0` and 1D normalisation vectors stay in `F32`. Because rotary position embedding is linear on each channel pair, subtracting the rotated pre-RoPE calibration mean $R_t \bar{k}_W$ from post-RoPE keys removes stationary channel offsets before cross-head orthogonal mixing without altering attention score geometry.

| Property | Specification |
| :--- | :--- |
| **Base Model / Architecture** | `<upstream-owner>/<upstream-repo>` (`<arch-family>`) |
| **Weight Format / Rate** | Little-endian `GGUF v3` (`Q4_K` 256-col + `Q4_0` 32-col projections @ `4.50 bpw`, `Q8_0` embeddings) |
| **Optional KV Sidecar Rate** | Sealed `64`-token blocks (`1,212 B` per head-plane = `2.3671875 bpe`; row-0 `Q8` post-RoPE anchor + `63` 2-bit rows) |
| **Checkpoint Footprint** | `<exact-bytes>` B (`<GiB>`, `<compression>x` vs BF16) |
| **Verified GGUF SHA-256** | `<64-hex-digest>` |

## **Benchmark Results & Pareto Evaluations**

Evaluated on strictly disjoint calibration (`512` tokens) and held-out evaluation windows (`4,080` scored predictions) against byte-matched stock `llama.cpp + imatrix` at identical per-tensor type overrides:

| Configuration / Arm | File Bytes | KV Rate (`bpe`) | Held-Out Perplexity | Forward KL vs F16 (`nats`) | Top-1 Agreement (`%`) | Joint Interference (`eta`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `F16 Reference` | `<f16-bytes>` | `16.0000` | `<f16-ppl>` | `0.000000` | `100.000` | `—` |
| `Stock llama.cpp + imatrix (Matched)` | `<stock-bytes>` | `16.0000` | `<stock-ppl>` | `<stock-kl>` | `<stock-top1>` | `1.0000` |
| **`<repo-slug>` (GGUF Weights Only)** | **`<gguf-bytes>`** | **`16.0000`** | **`<pcwsc-ppl>`** | **`<pcwsc-kl>`** | **`<pcwsc-top1>`** | **`1.0000`** |
| **`<repo-slug>` (GGUF + Balanced-1 2-Bit KV)** | **`<gguf-bytes>`** | **`2.3672`** | **`<braid-ppl>`** | **`<braid-kl>`** | **`<braid-top1>`** | **`<eta <= 1.05>`** |

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** (`energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `<GPU / CPU model>` | `Held-out perplexity & KL pass (4,080 tok)` | `<nvml_avg_power_w or Not recorded (NVML telemetry absent)>` | `<energy_j_per_tok>` | `<energy_tok_per_j>` | `<energy_wh_run>` | `<gpu_temp_c>` | `<Provisional NVML telemetry / Not recorded (NVML telemetry absent)>` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Download the full release repository (including root `config.json`, `<repo-slug>.gguf`, `kv_braid_calibration.safetensors`, `verification_receipt.json`, and `SHA256SUMS`) and verify checksums offline before execution:

```bash
hf download ahrazzle/<repo-slug> --local-dir ./<repo-slug>
cd ./<repo-slug>
sha256sum -c SHA256SUMS
```

Run directly with stock `llama.cpp` (`b13171` or newer — zero custom weight operators required):

```bash
llama-cli -m ./<repo-slug>.gguf -p "Explain why pre-rotary key centering commutes with RoPE:" -n 128 --temp 0
```

Or import into Ollama:

```bash
printf 'FROM ./<repo-slug>.gguf\n' > Modelfile
ollama create <repo-slug-lower> -f Modelfile
```

<details>
<summary>Standalone Checksum & Outer-Seal Receipt Verification</summary>

```bash
python3 -I -B -c '
import hashlib, json, pathlib
root = pathlib.Path(".")
rec = json.loads((root / "verification_receipt.json").read_text(encoding="utf-8"))
for rel, expected in rec["file_sha256"].items():
    actual = hashlib.sha256((root / rel).read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"Mismatch on {rel}: {actual} != {expected}")
print("Verified", len(rec["file_sha256"]), "release files cleanly.")
'
```

</details>

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **GGUF & KV Braid Quantization** | **SiliQuant** | Regularized-Hessian `Q4_K`/`Q4_0` reverse-Cholesky GGUF exporter & cross-head `GT-Thorp` sealed KV codec | [`Moissanite-Labs/siliquant`](https://github.com/Moissanite-Labs/siliquant) |
| **Cut-Rank & Modular Folding** | **PC-WSC** | Pre-conditioned weight-space compilation & 2-bit centered Hadamard modular-wrap KV diagnostics | [`Moissanite-Labs/pc-wsc`](https://github.com/Moissanite-Labs/pc-wsc) |
| **Bare-Metal Silicon Kernels** | **SiliKernels** | CUDA/PTX & `AVX-512` / `AVX2` reference inference kernels | [`Moissanite-Labs/silikernels`](https://github.com/Moissanite-Labs/silikernels) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, checksum sealing, & safety scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |

## **Usage, Scope & Honest Limitations**

* **Intended Usage** – Drop-in `4.50 bpw` local and server GGUF inference via `llama.cpp`, Ollama, or LM Studio (note: for `google/gemma-4-*` derivatives ensure explicit `bos_token_id = 2`; for `Qwen/*` models with NFC tokenizers normalise input text to Unicode NFC), alongside reproducible `2.3671875 bpe` sealed-prefix KV compression experiments via `kv_braid_calibration.safetensors`.
* **Honest Empirical Obstructions Excluded from This Release** – (1) *Symmetric Zolotarev `Z10` whitening* is excluded because divide-and-conquer LAPACK eigendecomposition and reverse Cholesky run `2.3×–5.5×` faster while preserving the triangular factor required for causal coordinate feedback; (2) *sub-4-bit (`3.95 bpw` Q3 compact and `2.5 bpw` modular-wrapped) weight tiers* are excluded due to held-out perplexity degradation and destructive KV interference ($\eta = 1.2706$); (3) *uncalibrated FP32 key biases* and *two-sweep Thorp schedules* are excluded because quantized weights shift pre-RoPE key centers by `2.7%–5.4%` and a second sweep raises basis coherence to `0.29167`; (4) *higher-byte stock presets* such as `Q4_K_S + imatrix` (`~6.07 bpw`, `+11.2%` bytes via 5-bit tensors) reach lower absolute perplexity at a larger memory budget.
* **Hardware & Telemetry Scope** – GPU power and energy readings in `verification_receipt.json` are single-run observations tagged `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, never controlled efficiency claims.
* **License Inheritance** – Inherits upstream license terms (`https://ai.google.dev/gemma/docs/gemma_4_license` + `LICENSE` for `google/gemma-4-*`; `apache-2.0` + `LICENSE` for `Qwen/Qwen4-35B-A3B` and `Qwen/Qwen3.5-9B`), bundled with non-empty `NOTICE_UPSTREAM_LICENSE.txt`.

## **Citation**

```bibtex
@misc{moissanitelabs2026pcwscbraid,
  title={<Model Display Name>},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/<repo-slug>}}
}
```
```
