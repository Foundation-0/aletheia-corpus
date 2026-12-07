# Live Silicon Build, RTX 3080 8 GiB Verification & Hugging Face Publish Receipt: `SiliQwen-4-35B-A3B-8GB-B2-Pro`

- **Timestamp (UTC):** `2026-12-05T04:55Z`
- **Guardrails Verified:** `0` Claude models (`H4`); `WEIGHTS=0` inside `$HOME/Projects/expedition/` (all `.slqw`/`.safetensors` strictly under `$HOME/hf-releases/`); **`BREV_INSTANCES=0`** verified post-teardown (`$4.1934` total < `$10.00` hard cap); local RTX 3080 8 GiB run strictly wrapped in `host_resource_guard.py --exec --min-mem-gib 8 --require-gpu-idle --timeout-seconds 300`; `publish_hf_artifact.sh` `PASS` (`0` secrets, `0` host paths, `0` internal IDs, `trackDownloads=True`).

---

## 1. Cloud Compute Spend & Mandatory `brev=0` Teardown

| Field | Value |
| :--- | :--- |
| **Provider / Org** | NVIDIA Brev (`aska` / `org-3MyopfBqwL8fPVGMJ6QyK2tQ6bf`, CLI `v0.6.337`) |
| **Instance** | `siliqwen4-b2pro` (`x1ngf9n5p`, `massedcompute_RTXPro6000`) |
| **Hardware** | `1x NVIDIA RTX PRO 6000 Blackwell Server Edition` (`97,887 MiB`, `sm_120`), `141 GiB` RAM, `713 GiB` disk |
| **Hourly Rate** | **`$2.63/hr`** |
| **Provisioned (UTC)** | `2026-12-05T02:30:26Z` (SSH ready `02:36:16Z`) |
| **Delete Initiated (UTC)** | `2026-12-05T04:05:38Z` (`5,712 s` / `95.20 min` = **`$4.1729`** active) |
| **Teardown Confirmed (`brev=0`)** | `2026-12-05T04:06:06Z` (`5,740 s` / `95.67 min` = **`$4.1934`** total, strictly `< $10.00` cap) |
| **Post-Delete Verification** | `brev ls` -> `No instances in org aska`; `brev ls --json` -> `{"workspaces": null}` (`BREV_INSTANCES=0`, re-verified at `04:33Z`) |
| **Ledger Updated** | `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (NVIDIA Brev remaining `~$89.72 -> ~$85.53`) |

---

## 2. Pre-Flight Engineering & `#6421`/`#6422` Audit Closures (`Moissanite-Labs/siliqwen`)

Branch `feat/siliqwen4-bankai-8gb` pushed cleanly to `origin`:
- `660e4250384ee54bf47aac965fcd1aefa6e58876`: Closed all 2 P0s + 3 P1s from `AUDIT_TOKGROUP_LIVE_DEC04.md` (streaming shard-by-shard `GL(128)^16` PLE fold `152.6 GiB -> 0.6 GiB` RAM; chunked `pack_tensor_torch` + streaming `atomic_write_chunks_safe`; fail-closed `PLE_GL_REQUIRES_MXFP8_PROJ`; `ple_vocab_per_head=10000224` + shard-indexed `PLENgramEmbedding.lookup_cpu`; `SLQW4PLE_GPU_CACHE_BYTES=29 MiB` / `39.31 MiB` incl. MXFP8 delta; added `siliqwen4_packed_engine.py` verified `1.64e-07` prefill & `9.69e-08` decode parity vs `transformers.models.qwen4_exp.Qwen4ExpForCausalLM`, plus `brev_build_and_eval_b2pro.py`).
- `08c7191e664ca72483e2290d24da9c349000ae8e`: Tiled `E8` FP64 Voronoi decode (`cg=16384`) & `8,192`-row tiled `lm_head` (cutting peak VRAM `39.44 GiB -> 7.16 GiB`), `del l0_gu` memory fix, and added `scripts/bench_rtx3080_8gb_nvml.py`.
- `793506b`: Cast `str(torch.__version__)` for strict JSON schema compliance and added `--det-tokens` + stage progress logs in `scripts/bench_rtx3080_8gb_nvml.py`.

---

## 3. Real Pretrained `Qwen/Qwen4-35B-A3B@849378c8` `layers.1.ple` Silicon Diagnosis

Full streaming FP64 scan of all **`160,003,584`** rows across **`128`** `layers.1.ple` shards (`38.15 GiB` BF16) + `embed_tokens` (`248,320 x 2,048`), archived in `real_qwen4_ple_diagnosis.json` (`sha256: f491729814fcefeddebdeed111fe675a9263b751eed19200a37ec491a7c1d74e`, `217.31 s` scan + `81.92 s` eval):

- **High-Rank Wall (`16/16` Heads):** `min_eta_half = 0.62517`, `mean_eta_half = 0.637269`, `mean_eff_rank = 92.7892 / 128` (bigram heads `0..7`: `94.56..100.69`, trigram heads `8..15`: `84.94..91.73`), `clamped_cond_M = 1.33..1.37`, `GL(128)^16` forward invariance `max_delta_f0 = 2.72e-15` (`PASS`).
- **Real Morphological Cluster Coherence (`tau_r2_enable = 0.30`):**
  - `embed_tokens` (`200,630` tokens / `35,068` clusters): `R^2_raw = 0.3339`, **`R^2_adj = 0.1928`**, **`delta_cos = +0.2806`** (`English_Latin_Prose = 0.2824`, `European = 0.2548`, `Arabic_Semitic = 0.1985`, `Code = 0.1544`, `CJK = 0.1174`).
  - Hashed `layers.1.ple` (`4,096` WT2 tokens): bigram head-0 `R^2_raw = 0.3285`, **`R^2_adj = 0.2350`**, `delta_cos = +0.2857` (`Math_LaTeX_Digits = 0.4877`); trigram head-8 **`R^2_adj = 0.0830`**, `delta_cos = +0.1555`.
  - Fail-closed auto-gate verdict: **`Reg-B_Isotropic_Unclustered`** -> selected **`B2_PRO_SLQW4PLE_FULLRANK_TOKENPAGE_GL_D4`** (`ple_mode = 0`, global centroids OFF, `mxfp8_ple_proj = true`).
- **Real `layers.1.ple` `G0..G4` SQNR (`32,768` sampled rows, `16` heads):**
  - `SVD r=64` (`2.0625 bpw`, `4.91 GiB`): **`3.3210 dB`** (collapses)
  - `G4_D4_4D4STAR_H64_gl128` (`1.5625 bpw`, `3.73 GiB`): `6.6959 dB` (`rt_err = 0.0`)
  - `G2_D4_4D4_H64_gl128` (`2.125 bpw`, `5.07 GiB`): `9.2397 dB` (`rt_err = 0.0`)
  - **`G3_D4_SHIFT256_H64` (`2.125 bpw`, `5.07 GiB`, `7.53x`, selected):** **`9.9160 dB` (`GL128`) / `10.0068 dB` (raw)** (`rt_err = 0.0`) — real WT2 (4ch) impact only **`+0.00564` NLL** (`2.047602 -> 2.053243`)
  - `G0_Z1_4bit` (`4.125 bpw`, `9.84 GiB`): `19.3655 dB` (raw) / `19.3707 dB` (`GL128`)
  - `G1_E8_PLE_offline_gl128` (`4.125 bpw`, `9.84 GiB`): **`21.4216 dB`** (`+2.05 dB` over flat 4-bit `Z1`, `rt_err = 0.0`)

---

## 4. Real `SiliQwen-4-35B-A3B-8GB-B2-Pro` Build & Quality Gates (Brev Blackwell `sm_120`)

- **Packed Archive (`siliqwen4_b2.slqw`):** `15,750,568,344 B` (**`14.6689 GiB`**, **`7.22x`** vs. `105.84 GiB` BF16, **`2.2696 bpw`** effective, `gpu_payload = 6.8724 GiB`, `cpu_payload = 7.7962 GiB`, `1,102/1,102` tensors, `max_lattice_rt_err = 0.0`, `payload_crc32 = 1286127283`, `iris_step = 0x8dd91682`, `iris_full = 0x7960403a`, `overall_pass = True`).
- **Preconditioning & Routing:** `PostTrain-KN` (`5,518,080` `G_diag` + `262,144` `G_PLE` DOFs); cal-derived Zipf `184/256` held-out expert hit rate = **`98.13%`**; L0 16E routed MoE A/B selected `d4_shift256_h64` (`10.012 dB`) over `d4_4d4_h64` (`9.315 dB`).
- **Real Held-Out WikiText-2 (`Salesforce/wikitext` `wikitext-2-raw-v1`, strictly disjoint `test` `8,192` tok vs. `validation` `16,384` tok):**
  - BF16 Teacher (`105.84 GiB`): `NLL = 2.335901`, **`PPL = 10.3388`**
  - `B2-Pro` Zero-Shot (`.slqw v4`): `NLL = 2.742187` (`+0.406286`), `PPL = 15.5209`, `top64_KL = 0.680074`
  - **`B2-Pro + K=1` Rank-16 BF16 LoRA (`lora_k1_recovery.safetensors`, `11,173,776 B` = `10.66 MiB`, `128.05 s` KL distillation):** **`NLL = 2.370263` (`Delta_NLL = +0.034362 <= +0.040` PASS)**, **`PPL = 10.7002`** (`+3.50%` vs. BF16), **`top64_KL = 0.36171`**
- **Brev Tiled Engine Live Verification (`6/6` prompts coherent, `0` mixing):** `6.8828 GiB` post-load alloc -> **`7.1641 GiB`** peak alloc (`7.2070 GiB` reserved), `13.81–22.98 tok/s` prefill / `0.65–0.67 tok/s` pure-Python decode; Brev NVML sample (`3,535` samples @ `93.73 Hz`, `37.72 s`): `202.17 W`, `317.71 J/tok`, `0.00315 tok/J`, `2.1180 Wh`, `43.0 °C` peak, `throttle_mask = 0x0`.

---

## 5. Local `RTX 3080 Laptop GPU (8 GiB)` Live Inference & `100 Hz` NVML Benchmark

Executed strictly under `host_resource_guard.py --exec --min-mem-gib 8 --require-gpu-idle --timeout-seconds 300` (receipt: `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/rtx3080_8gb_nvml_bench.json`, `sha256: 5fc94ddab78225fc87361d00cff4de0714e40bfebd1b0cd0b4448d75c95fc619`):

| Metric | Measured Value on `NVIDIA GeForce RTX 3080 Laptop GPU` (`7.7087 GiB` CUDA usable) |
| :--- | :--- |
| **Preload Archive Verify (`verify_slqw4_archive`)** | **`PASS`** (`26.877 s`, `sha256` + `CRC32` verified) |
| **Model Load Time** | **`3.905 s`** |
| **Post-Load VRAM** | `6.8828 GiB` alloc / `6.8887 GiB` reserved / `7.0790 GiB` `cudaMemGetInfo` |
| **Peak VRAM (`<= 7.80 GiB` Gate)** | **`7.1561 GiB` alloc (`7,683,831,808 B`) / `7.1875 GiB` reserved (`PASS`)** (`7.3954 GiB` end `meminfo`) |
| **Host Process RSS** | `8.1175 GiB` post-load -> `6.9162 GiB` end (`9.4964 GiB` `VmHWM`) |
| **Prefill / Decode Throughput (Pure-Python Ref)** | **`3.79 tok/s`** prefill / **`0.15 tok/s`** decode (`75.59%` hot-expert hit rate across `4` prompts) |
| **`3x` Greedy Determinism & Teardown** | **`det_3x_tokens_exact = true`**, **`logits_sha256_exact = true`** (`"2 +"`), **`post_teardown_vram_allocated_bytes = 0`** |
| **Live `4`-Prompt Outputs (`6` tok each)** | `en_lattice`: `"The D4 lattice is an"`; `python_code`: ``"```python\ndef gcd(a"``; `math_step`: `"## Step-by-Step Solution"`; `tool_call`: `"The user's instruction is a"` (`non_degenerate_outputs = true`) |
| **Provisional `100 Hz` NVML Telemetry** *(Uncontrolled Laptop, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`)* | `16,252` samples @ `92.212 Hz` (`176.25 s`, `thr_fail_cnt = 0`): **`nvml_avg_power_w = 68.7315 W`**, **`energy_j_per_tok = 504.7347 J/tok`**, **`energy_tok_per_j = 0.001981 tok/J`**, **`energy_wh_run = 3.364898 Wh`**, `peak_temp_c = 75.0 °C` (`mean 71.75 °C`). Fail-closed note: `throttle_mask_hex = 0x0000000000000448` (`SwPowerCap | SwThermalSlowdown | DisplayClockSetting 0x400`) triggered `unknown_throttle_bits = 1024` / `telemetry_complete = false` — transparently preserved verbatim. |

> *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*

---

## 6. Live Hugging Face Releases & Verified `SHA256SUMS`

1. **Model Repo (LIVE):** [`https://huggingface.co/ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`](https://huggingface.co/ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro)
   - **Commit:** `6cea8182f85f58425c33dc30aa61ee532248d55f`
   - **Collection:** [`ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`](https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008)
   - **Live Verification (`publish_hf_artifact.sh`):** `LIVE_CHECK: id=ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro private=False sha=6cea8182f85f58425c33dc30aa61ee532248d55f config=True config_json=True trackDownloads=True untracked_banner=False` -> **`PUBLISH_HF_ARTIFACT_COMPLETE=PASS`**
2. **Dataset Update (LIVE):** [`https://huggingface.co/datasets/ahrazzle/qwen4-linguistic-tokenpage-ple`](https://huggingface.co/datasets/ahrazzle/qwen4-linguistic-tokenpage-ple)
   - **Commit:** `707c8be152454af696418aa23883e5dec2bd5138` (added `data/real_qwen4_ple_diagnosis.json` + real `layers.1.ple` diagnosis tables + `7,836` trimmed forms / `1.704x` P2 fix + `128K` cache headroom clarification)
   - **Live Verification (`publish_hf_artifact.sh`):** `LIVE_CHECK: ahrazzle/qwen4-linguistic-tokenpage-ple private=False sha=707c8be152454af696418aa23883e5dec2bd5138` -> **`PUBLISH_HF_ARTIFACT_COMPLETE=PASS`**

### Complete Model `SHA256SUMS` (`$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/SHA256SUMS`)

```text
bbedc3fda3305820b977265f01b8619d87570a6739de3a5582c3464840f1e57a  LICENSE
1c0fa6bbfdfb1fefb3e065c69d62852ee408cf410340282549a7aba9e7cebd12  NOTICE
4930c447934e6c1abb12cfa70a4564287dce1f7d3c8c8070d86a49e4f9f4b663  NOTICE_UPSTREAM_LICENSE.txt
90b15286a7526a36c6c25df2cc6a0254b13fd554125b73dae195e531970703b8  README.md
2d199d1a057a2608284f4c6b8dc8c85423c4a1bd8a9a291ce7acb4bc59c22ee1  STAGE1_VERDICT.json
dfa147692a45f518b6768e5fe1ef3cdf38f020805b5278f3a4379afc95be5d2b  brev_build_telemetry.json
33d8fe1cbc49b3320af4afe54b00b9cb14dbf26745e2284fa601bbf46eb958e0  chat_template.jinja
5d9a03bbd32740c09f1a83d4bdc697f9bf900046061126a279b1d06bf5260374  config.json
fd7aeda4b1c5c23c80381ab32a06bde66a1da9a0266a3ae75eff7395c83a09fc  generation_config.json
35945eaeecf0b28e3a6fe81761c91b84ac792cfa987f4259fa226eb18f77dd68  lora_k1_recovery.safetensors
f491729814fcefeddebdeed111fe675a9263b751eed19200a37ec491a7c1d74e  real_qwen4_ple_diagnosis.json
5fc94ddab78225fc87361d00cff4de0714e40bfebd1b0cd0b4448d75c95fc619  rtx3080_8gb_nvml_bench.json
94ee72a88fee96c6acc78d8b9915fb4783a2f9e20012de7c7f1735f2e0b97f27  siliqwen4_b2.slqw
acfb8b5f1aefe5b6705cb33f4bd82e0525efcd6c26658f26a15397696983262e  tokenizer.json
316eca8075beddb07a7b31357de252d0a208b9e550d44ec723459e46c8dafda9  tokenizer_config.json
```
