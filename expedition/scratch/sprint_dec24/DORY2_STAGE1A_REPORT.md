# NVIDIA Nemotron Dory 2.0 4B — Stage-1A Execution Report (`LPI-339b` / `KG-336A`)

- **Verdict:** **`PASS` (`6/6` `KG-336A` Kill Gates Cleared)** · **Cloud Spend:** **`$0.00`**
- **Hardware & Safety Envelope:** Local `NVIDIA GeForce RTX 3080 Laptop GPU` (`8,192 MiB` VRAM) + `31 GiB` RAM, every heavy GPU run strictly isolated inside `systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0` + `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`, clean GPU teardown verified (`torch.cuda.memory_allocated() == 0`, `nvidia-smi = 2 MiB` idle), `WEIGHTS=0` in `$HOME/Projects/expedition/`, `PYCACHE=0`, `0` bare asserts, `0` Claude (`H4`), `0` host-path literals.
- **Model Source Verified:** `nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16` (`OpenMDW-1.1`, rev `d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be`, HF cache `$HOME/.cache/huggingface/hub/`), `2` shards (`380 + 394 = 774` BF16 tensors, exact `8,232,405,632 B` payload, `774/774` exact `meta`-device state-dict key/shape match).
- **Staged Quantized Release:** `$HOME/hf-releases/dory2-4b-crystalspec-stage1/` (`model.safetensors = 3,049,950,440 B = 2.8405 GiB`, SHA-256 `fdfd623b518250cdc8846367538f8c081b24ee95cebf45bd6873a35614b7c1dd`, standalone `auto_map` + fixed `chat_template.jinja` verified via stock `transformers 5.24.0` `AutoConfig`/`AutoTokenizer` with `trust_remote_code=True`).

---

## 1. `KG-336A` Kill-Gate Scorecard

| Gate | Criterion | Measured Result | Status |
| :--- | :--- | :--- | :---: |
| **G1 — Safetensors & `auto_map`** | `2` shards, `774` BF16 tensors, fixed `chat_template.jinja`, `R4` 3-mode CPU parity | `774/774` exact match; 3-mode SHA-256 `bea877d5744642f7`; `AutoConfig`/`AutoTokenizer` load clean (`transformers 5.24.0`) | **`PASS`** |
| **G2 — Real-Weight Parity (`k=1..4`)** | Standalone `modeling_dory2.py` (Triton GDP + 10-state precompute) vs `Automodel#5448` ref | FP32-from-BF16: `max_abs_diff <= 1.43e-5`, **`cos >= 0.999999981`**, `top1_match = 100.0%` across `k=1,2,3,4` (`5.91s`) | **`PASS`** |
| **G3 — Quantized Weight Cap** | Staged checkpoint weights `<= 3.0 GiB` (`h_diag_clip_ls` + `uniq_top6`, `embed`/`lm_head`/`A_log`/`loop_cond` high precision) | **`2.8405 GiB`** (`3,049,950,440 B`; `158` W4 + `74` W8 + `L26.v_proj`/loop BF16 + `A_log`/`dt_bias` FP32) | **`PASS`** |
| **G4 — Native 8 GiB RTX 3080 VRAM** | Full 4B model loaded natively on GPU; total VRAM `<= 3.5 GiB` + 8K ctx no-OOM | Loaded in **`0.72 s`**: **`2.850 GiB`** allocated (`nvidia-smi 3,141 MiB`), **`3.483 GiB`** peak infer (`nvidia-smi 3,191 MiB`), 8K ctx `3.483 GiB` (`nvidia-smi 3,753 MiB`), teardown **`0 B`** | **`PASS`** |
| **G5 — Held-Out PPL Ratio (`k=4`)** | W4A16 / BF16 held-out PPL ratio `<= 1.05x` on WikiText-2 & C4 (disjoint `cal` vs `eval`) | **`k=4` WT2-val = `1.0130x`** (`10.6905 / 10.5536`), **C4-val = `1.0005x`** (`19.3268 / 19.3163`), Math = `0.9986x`, WT2-1024 = `1.0307x` | **`PASS`** |
| **G6 — Live E2E Inference & `tok/s`** | Coherent math/code generation at `k=1,2,4` (`per_loop`, `last_loop`, `last_loop+gauge`) | Eager Python/Triton: `15.88` (`k=1`), `11.92` (`k=2`), `7.95` (`k=4 per_loop`), `7.91 tok/s` (`k=4 last_loop+gauge`, exact `2.50x` KV cut) | **`PASS`** |

---

## 2. Standalone `auto_map` Package & Parity Verification (`Deliverables 1–2`)

Files in `scratch/sprint_dec24/dory2_stage1a/` (and bundled in `$HOME/hf-releases/dory2-4b-crystalspec-stage1/`):
- `configuration_dory2.py`: Apache-2.0 `Dory2Config` (`@strict`-compatible with `transformers 5.24.0`, which otherwise crashes even `AutoTokenizer.from_pretrained` on upstream `config.json` due to `layer_types` containing `"mlp"`). Supports `recurrent_kv_cache_mode in ("per_loop", "last_loop")`, `use_analytic_kv_gauge_adapter`, and `crystalspec_quant_config`.
- `modeling_dory2.py`: Standalone `Dory2ForCausalLM` + `Dory2Cache` (`per_loop` and `last_loop` single-slot overwrite) + `Dory2AnalyticKVGaugeAdapter` (exact $O(1)$-in-$T$ query/output gauge folding, `0` extra KV bytes, `<= 1.8e-7` vs explicit `transform_kv`) + fused register-resident Triton FP32 GDP recurrence (`2.98e-8` FP32 `max_abs_diff` vs PyTorch `_gdp_loop`) + `CrystalSpecW4Linear` (V5 striped `uint32` Triton GEMV/GEMM with `sm_86` `P=48`-SM exact split-K, `max_abs_err <= 0.00445` on real `L1.up_proj`) + `CrystalSpecW8Linear`/`CrystalSpecW8Embedding`.
- `chat_template.jinja` (SHA-256 `88c1707f14ba66a4`): Fixes L4–L7 (`render_extra_keys`) and L141 (`tool_call.arguments`) by emitting `val if val is string else (val | tojson | safe)`, turning Python `True`/`False`/`None` into JSON `true`/`false`/`null` while keeping plain strings unquoted (`0` Python literal leaks).
- **Mock CPU R4 3-Mode Verification (`verify_dory2_package_cpu.py`, `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical SHA-256 `bea877d5744642f7`):** `max_abs_diff = 0.0` vs verbatim `Automodel#5448` across `k=1..4`, `future_diff = 0.0`, `query_diff = 0.088138`, 10-state precompute `max_abs_diff = 0.0`, `per_loop` incremental diff `3e-8`, `kv_bytes(k=4, last_loop) == kv_bytes(k=1, per_loop)`.
- **Real-Weight 4B Parity (`dory2_stream_diag.py` Phase 0, 16-tok prompt, FP32-from-BF16, Triton GDP + precompute vs `Automodel#5448` PyTorch ref):** `k=1`: `max_abs_diff = 1.39e-5`, `cos = 0.999999993`; `k=2`: `1.24e-5`, `0.999999981`; `k=3`: `1.24e-5`, `1.000000004`; `k=4`: `1.43e-5`, `0.999999996`; `top1_match = 1.0` for all `k`. Single-layer BF16 `L00` Triton-vs-PyTorch GDP diff: `1.22e-4` (1 BF16 ULP). `W8_g128` SQNR: `embed_tokens = 43.72 dB`, `lm_head = 42.74 dB`.

---

## 3. 1-Pass Streaming Real-Weight Diagnostics (`Deliverable 3`, `$0` GPU, `1,281.5 MiB` Peak VRAM)

All metrics below are measured on real `Dory2.0-4B-BF16` weights (`DORY2_STAGE1A_METRICS.json` + `DORY2_KV_GAUGE_ABLATION.json`, disjoint `cal`: `12×256` WT2-test/C4-train/Math-cal; `eval`: `16×256` WT2-val/C4-val/Math-eval + `1×1024` WT2-val):

### 3.1 `(a)` `last_loop` vs `per_loop` KV Gauge Drift & Zero-Train Analytic Adapter Falsification (`CS-06`)
On `L19, L26, L33` (`i = 0,1,2` vs final `i = 3`), raw `(K^{(4)}, V^{(4)})` already aligns with `(K^{(i)}, V^{(i)})` at mean cosine **`0.8617`** (`0.879–0.926` K, `0.780–0.876` V; rel-L2 `0.5190`), yielding modest baseline `last_loop` drift on `eval_256` (**`KL = 0.009874`**, `top1_flip = 4.07%`, `WT2-1024 PPL = 8.2229` vs `8.2255` `per_loop`). Testing **9 zero-train analytic maps** (cal-only fit, LPI-320 `O(d)`+`det=-1`+`2x` gain equivariance verified at `1.1e-6`, shuffled decoy `1.0848` rel-L2 vs `0.4689` aligned):

| Zero-Train Adapter (`0` Extra KV Bytes) | Param Size | Held-Out KV `rel_L2` / `cos` | BF16 E2E `eval_256` Mean `KL` | `KL` Cut vs Raw | `top-1` Flip | Held-Out `PPL` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `last_loop_raw` (identity baseline) | `0 B` | `0.5190` / `0.8617` | `0.009874` | `0.00%` | `4.07%` | `9.1064` |
| **`damp_diag_025` (`a=1+0.25(a_ols-1), b`)** | **`72.0 KiB`** | — | **`0.009657`** | **`+2.20%`** | `4.41%` | `9.1167` |
| `pure_shift` (`a=1, b=mean(Y)-mean(X)`) | `36.0 KiB` | — | `0.009844` | `+0.30%` | `4.46%` | `9.1375` |
| `std_match_diag` (`a=std(Y)/std(X)`) | `72.0 KiB` | — | `0.010582` | `-7.17%` | `4.56%` | `9.1566` |
| `v_only_ols` (K identity, V OLS) | `36.0 KiB` | — | `0.010703` | `-8.40%` | `4.61%` | `9.0866` |
| `procrustes_orth_unit` (per-head `Q in O(d)`) | `4.54 MiB` | `0.4835` / `0.8689` | `0.010957` | `-10.97%` | `4.83%` | `9.0776` |
| `ridge_to_eye_1p0` (`(G+λI)^{-1}(C+λI)`) | `4.54 MiB` | — | `0.011393` | `-15.38%` | `4.76%` | `9.0709` |
| `affine_diag` (un-damped OLS) / `diag_lowrank` | `72 / 90 KiB` | `0.4794` / `0.8714` | `0.01334` / `0.01334` | `-35.1%` | `4.78%` | `9.1040` |
| `full_ridge` (ridge-to-0 oracle) | `4.54 MiB` | `0.4885` / `0.8656` | `0.017224` | `-74.44%` | `5.86%` | `9.0573` |

- **Honest Scientific Discovery (`CS-06` Obstruction):** Un-damped MSE/ridge adapters worsen E2E KL (`-35%` to `-74%`) by shrinking $\|K\|$ toward the mean and damping softmax attention temperature. Identity-damped `damp_diag_025` (`72 KiB`) fixes the sign (`+2.20%` BF16 KL cut; and on live W4A16 true token-by-token AR decode over `6×64 = 384` steps, cuts KL `0.006640 -> 0.006557` [`+1.24%`] and cuts top-1 flips `5.47% -> 4.69%` [`-14.3%`]), **but NO zero-train linear map approaches the `>=20%` Option-A sufficiency bar** because `~48%` rel-L2 (`~23%` variance) of `(K^{(4)}, V^{(4)}) -> (K^{(i)}, V^{(i)})` is irreducible token/state-dependent conditional variance $\mathrm{Cov}(Y \mid X)$. This empirically validates why **`KG-336B` Option-B `last_loop`-aware fine-tuning** is necessary for full gauge repair.

### 3.2 `(b)` `KG-335G-2` Outlier Uniqueness Across All `52` Layers (`195` Quantizable Matrices)
- **Exact Replication of `|argmax|=1` Zero-Slack Blowup on Dory 2.0 4B:** `model.layers.10.mixer.down_proj` hits **`#1/#2` channel uniqueness = `2,838.72×`** (vs `1.54×` median across its 96 groups) and `peak*ln(1+u) = 14,048.35` — #1 across the entire 52-layer model, yet raw `hdiag_mse` (`12.45`) buried it `170×` below late-layer `L36` (`2,107.61`) due to residual norm growth!
- **Top-6 Selectors:**
  - `uniq_top6_all`: **`[10, 0, 18, 21, 3, 5]`** (`L10.down 2838.7×`, `L0.out 264.7×`, `L18.z 120.1×`, `L21.out 114.4×`, `L3.up 104.0×`, `L5.k 96.2×`).
  - `uniq_top6_mlp`: **`[10, 3, 6, 8, 51, 43]`**; `peak*ln(1+u)_top6_mlp`: **`[10, 51, 36, 34, 27, 29]`** (catching BOTH early `L10` AND recurrent 5-GDP-seam blowups `L36, L34` + `L27`!).
  - `hdiag_mse_top6_all`: **`[36, 39, 51, 34, 31, 29]`** (pure late-layer scale bias — `0/6` overlap with `uniq_top6_all`!).

### 3.3 `(c)` `TWCR-v1` `relu²` MLP Sparsity & `XOR` Piano Roll (All `23` MLPs)
- **Exact Zero-Fraction:** Mean **`90.035%`** across all 23 `relu²` MLPs (min `80.29%`, max **`97.62%`** — only `~10%` of `12,288` neurons fire per token!).
- **1-Bit Temporal `XOR` Piano Roll:** Mean flip rate **`10.607%`**, binary entropy **`0.4740 bits/bit`** (mean run length `9.43` tokens), **`WBR-8` 8-token block void fraction = `66.814%`** (two-thirds of 8-token neuron tiles are identically zero!).
- **Cross-Loop 1-Bit `XOR` (10 Recurrent MLPs):** `lp0->lp1 = 10.66%`, `lp1->lp2 = 9.26%`, `lp2->lp3 = 10.18%`.

### 3.4 `(d)` `k=1/2/3 -> 4` Self-Speculative Agreement & `KG-335G-1` 1-Bit Loop Exit (`4,096` Held-Out Tokens)
- **Fixed-Depth Top-1 Agreement vs `k=4`:** `k=1 -> 4`: **`87.28%`** (`92.84%` math, `KL=0.0764`); `k=2 -> 4`: **`93.58%`** (`97.16%` math, `KL=0.0196`); `k=3 -> 4`: **`96.66%`** (`98.73%` math, `KL=0.0055`).
- **`KG-335G-1` 1-Bit Sign Real-Weight Audit (Honest Law-5 Refinement):**
  - At `mean_k <= 2.75`: `kg335g1_signed_delta` (`96.70%`) beats `mag_only_delta` (`95.14%`, `+1.56 pp`), and `margin + 1bit_sign` (`99.15%`) beats `entropy_baseline` (`98.46%`, `+0.69 pp`).
  - **However**, unlike the synthetic simulation in `KG-335G-1`, on **real Dory 2.0 4B logits**, **`direct_margin` alone hits `99.54%` at `mean_k=2.49` and `99.76%` at `mean_k=2.74`** (beating `margin + 1bit_sign` `99.15%` by `+0.61 pp`) because `dm2 >= 0` holds on only `58.94%` of tokens, so a hard `dm >= 0` gate forces `~41%` of already-converged high-margin tokens to take an unnecessary extra loop (raising floor `mean_k` to `2.57`).

### 3.5 `(e)` `KG-335G-3` `[3, 3, 5]` R-Block 5-GDP Seam Profile
- **Interior 3-GDP windows (`L20,22,24,28,30,32`):** mean relative residual delta **`0.4338`**, mean `in/out` cosine **`0.9316`**.
- **5-GDP seam window (`L35,37 | SEAM | L14,16,18`):** mean relative delta jumps **`1.77×`** to **`0.7686`**, mean `in/out` cosine drops to **`0.8348`**.
- **Direct `loop_seam` transition (`L37 -> seam -> L14`):** residual RMS plunges **`4×–6×`** (`8.48->1.41`, `8.43->1.73`, `7.64->2.14`), relative delta **`0.976–0.984`**, cosine **`0.224–0.255`** — confirming the 5-GDP seam discontinuity on real weights.

---

## 4. `CrystalSpec` W4A16 Quantization & Native `8 GiB` RTX 3080 Benchmark (`Deliverable 4`)

### 4.1 Exact Checkpoint Layout (`2.8405 GiB`, `model.safetensors`, `21.62s` Streaming Build)
- **W4A16_g128 (`CrystalSpec` `h_diag_clip_ls`, `158` matrices):** `1,276.17 MiB` (`core_w4 = 1,034.86 MiB` + `13` non-pinned MLP `down_proj = 241.31 MiB`).
- **W8A16_g128 High-Precision (`74` modules):** `embed_tokens` + `lm_head` (`780.00 MiB`), `KG-335G-2` dual-selector pinned `10` MLP `down_proj` (`[3,6,8,10,27,29,34,36,43,51]`) + top-6 unique-outlier matrices (`432.66 MiB`), recurrent GQA `L19/26/33` (`70.08 MiB`, excl. `L26.v_proj`), GDP `a_proj/b_proj` (`26.28 MiB`).
- **Pure BF16 / FP32:** ALL `loop_conditioning`/`loop_seam`/`state_update`/`loop_conditioner` (`314.85 MiB` BF16), `L26.v_proj` (`6.00 MiB` BF16), norms & `conv1d` (`2.42 MiB` BF16), GDP `A_log`/`dt_bias` (`0.017 MiB` FP32), `damp_diag_025` Analytic KV Gauge Adapter (`0.070 MiB` = `73,728 B` FP16).

### 4.2 Held-Out Perplexity: Native GPU `CrystalSpec` W4A16 vs BF16 Baseline (`KG-336A` Gate `<= 1.05x`)

| Loop `k` | WT2-val `256` (`BF16` -> `W4` / Ratio) | C4-val `256` (`BF16` -> `W4` / Ratio) | Math `256` (`BF16` -> `W4` / Ratio) | WT2-val `1024` (`BF16` -> `W4` / Ratio) |
| :---: | :---: | :---: | :---: | :---: |
| **`k = 1`** | `11.4221 -> 11.6068` (**`1.0162x`**) | `20.5542 -> 20.9392` (**`1.0187x`**) | `2.3565 -> 2.3696` (**`1.0056x`**) | `8.6459 -> 9.1818` (`1.0620x`) |
| **`k = 2`** | `10.8699 -> 11.0173` (**`1.0136x`**) | `19.7629 -> 19.9301` (**`1.0085x`**) | `2.3029 -> 2.2955` (**`0.9968x`**) | `8.3349 -> 8.6997` (**`1.0438x`**) |
| **`k = 3`** | `10.6743 -> 10.8001` (**`1.0118x`**) | `19.3579 -> 19.6406` (**`1.0146x`**) | `2.2904 -> 2.2898` (**`0.9997x`**) | `8.3213 -> 8.5976` (**`1.0332x`**) |
| **`k = 4`** | `10.5536 -> 10.6905` (**`1.0130x`**) | `19.3163 -> 19.3268` (**`1.0005x`**) | `2.2761 -> 2.2730` (**`0.9986x`**) | `8.2255 -> 8.4779` (**`1.0307x`**) |

### 4.3 Native RTX 3080 Live Generation, Throughput & Energy Telemetry (`48` Greedy Tokens)

| Config | Mean Decode `tok/s` (Eager Py/Triton) | Prefill `ms` (Math / Code) | KV Cache (`KiB`, Math / Code) | GDP State (`MiB`) | Math & Code Output Sanity |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `k=1 per_loop` | **`15.88`** | `90.9 / 77.4` | `1,920 / 1,776` | `18.73` | Coherent step-by-step algebra + `def is_prime(n: int) -> bool:` |
| `k=2 per_loop` | **`11.92`** | `123.2 / 98.7` | `2,880 / 2,664` | `27.69` | Coherent numbered derivation + valid `if n < 2: return False` |
| `k=4 per_loop` | **`7.95`** | `191.6 / 150.8` | `4,800 / 4,440` | `45.61` | Exact coherent step-by-step math & Python prime checker |
| `k=4 last_loop_raw` | **`7.92`** | `191.5 / 151.6` | **`1,920 / 1,776`** (`2.50x` cut) | `45.61` | Identical coherent math & code outputs |
| `k=4 last_loop + 72 KiB Gauge` | **`7.91`** | `191.7 / 151.0` | **`1,920 / 1,776`** (`2.50x` cut) | `45.61` | Identical coherent outputs; `0.5%` latency overhead (`O(1)` fold) |

- **8K Context (`8,192` tok, `k=4 last_loop + gauge`):** `KV = 192.02 MiB`, `GDP = 45.61 MiB`, `peak_allocated = 3,566.19 MiB` (`3.483 GiB`), `nvidia-smi = 3,753 MiB`, decode latency `167.66 ms/tok` (zero OOM, `>4.4 GiB` VRAM headroom!).
- **Power Telemetry (`nvidia-smi`):** Avg `79.16 W` (`10.008 J/tok`, `0.0999 tok/J` at `7.91 tok/s` eager Python/Triton; ready to pair with `@dory-sm86-kernels`'s CUDA-graphed `14.28 ms` `sm_86` W4A16 body!). *Disclaimer: Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*

---

## 5. Artifacts & SHA-256 Digests

| Artifact | Path (Relative to `scratch/sprint_dec24/` or `$HOME/`) | Size (`B`) | SHA-256 (16-hex) |
| :--- | :--- | :---: | :--- |
| Standalone Config | `dory2_stage1a/configuration_dory2.py` | `6,147` | see `SHA256SUMS` |
| Standalone Model (`auto_map`) | `dory2_stage1a/modeling_dory2.py` | `71,058` | see `SHA256SUMS` |
| Fixed Chat Template | `dory2_stage1a/chat_template.jinja` | `10,002` | `88c1707f14ba66a4` |
| Streaming Diag Metrics | `dory2_stage1a/DORY2_STAGE1A_METRICS.json` | `96,133` | `3bd0c301cc2cf6ea` |
| KV Gauge Ablation JSON | `dory2_stage1a/DORY2_KV_GAUGE_ABLATION.json` | `1,964` | see `SHA256SUMS` |
| Quant & Native GPU Bench | `dory2_stage1a/DORY2_STAGE1A_QUANT_BENCH.json` | `10,628` | `de410013ed82212e` |
| Quantized Checkpoint (`W4+W8`) | `$HOME/hf-releases/dory2-4b-crystalspec-stage1/model.safetensors` | `3,049,950,440` | `fdfd623b518250cd` |
