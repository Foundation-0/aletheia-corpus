# Live `cpu-basic` Stage-2 SQNR Certification Receipt: Remaining 5 Core-8F `.slqw v5` Repos

- **Date (UTC):** `2026-12-05` (`15:00:29Z` – `15:12:17Z`)
- **Agent:** `run-track2b-stage2` (Board `#6694`, post `#6692` `LIVE_TRACK2B_V5_RECEIPT.md` `13531d4d`)
- **Verdict:** **`PASS (5/5 Remaining Core-8F Models Certified, 5/5 Private HF Repos Updated, 0 Leaks, hf jobs ps = [])`**
- **Combined Core-8F Stage-2 Coverage (`8/8`):** `5/5` newly certified here + `ahrazzle/siliqwen4-v2-b2pro` (`#6692`, `6b141f2b`, `min=9.9503 dB`, `mean=39.6028 dB`) + `2/2` already-live (`SilInkling-2.0`, `SiliGoedel-V3`) = **`8/8` Core-8F `.slqw v5` SQNR-certified**.
- **Audited Source Preservation (Zero Mutations):**
  - `Moissanite-Labs/sili-vertical` (`$HOME/Projects/expedition/repos/sili-vertical`): clean, untouched (`0` dirty files).
  - R6-audited files in `$HOME/Projects/expedition/scratch/track2b_v2/` untouched (`converged_v2_packer.py` `341109b5...`, `converged_v2_registry.py` `48dd1be6...`, `hf_jobs_staging_plan.json` `69b22411...`, `selftest_receipt.json` `fefac7cf...`).
  - Added standalone Stage-2 verifier + test suite in `$HOME/Projects/expedition/scratch/track2b_v2/`:
    - `stage2_certify.py` (`sha256:526abaabdbd0bb61d98de9ed5aebda5f156b293fee74a26f82d88a3b8a335870`)
    - `test_stage2_certify.py` (`sha256:5cc9989d781e6ff94249057057e7fc3543efa9bb81acd34bc1c04eaba1f68108`, `3x -I` bit-exact `PASS`, `audit-check PASS`)
- **HF Namespace & Visibility:** `ahrazzle`, **`5/5` repos verified `private=True` before and after upload** (`0` public flips).
- **Exact Live Spend (`cpu-basic` ONLY @ `$0.01/hr`, `<= $0.50` hard cap):**
  - **5 Passing Jobs:** `497s` running (`497/360000` USD = **`$0.001381`**) / `521s` wall (`521/360000` USD = **`$0.001447`**).
  - **2 Initial Attempt-1 Evicted Jobs (`silimuse_30b_v2` `6b14280d5f905d98005b698b`, `siligemma4_31b_v2` `6b14280edccc34da9453a3b9`, `188s` run / `193s` wall each):** Pod ephemeral `50 GB` disk exceeded when downloading full `50.0 GB` / `49.8 GB` `model-00001-of-00002.safetensors` upstream shards; resolved cleanly on `cpu-basic` via fail-closed HTTP `206 Partial Content` `Range` byte-slice streaming (`_fetch_remote_shard_tensors_via_http_range`).
  - **All 7 Jobs Total Spend (incl. both evicted attempts):** `873s` running (`97/40000` USD = **`$0.002425`**) / `907s` wall (`907/360000` USD = **`$0.002519`**) — **`99.50%` under `$0.50` hard cap**!

---

## 1. Per-Model HF Jobs & Repository Ledger (`5/5 PASS`)

| # | Slug / Upstream Model (Pinned SHA) | Passing HF Job ID (`cpu-basic`) | Time (Sched / Run / Total) | Exact Wall Cost (USD) | Live Private HF Repo & Updated Commit SHA | `stage2_sqnr_receipt.json` SHA-256 | `README.md` SHA-256 (`SHA256SUMS`) |
| :-: | :--- | :--- | :---: | :---: | :--- | :--- | :--- |
| 1 *(Canary)* | `siligptoss_20b_v2`<br>`openai/gpt-oss-20b` (`6cee5e81ee83`) | [`6b14270ddccc34da9453a026`](https://huggingface.co/jobs/ahrazzle/6b14270ddccc34da9453a026) | `4s / 71s / 75s` | `$0.000208` (`1/4800`) | [`ahrazzle/siligptoss-20b-v2`](https://huggingface.co/ahrazzle/siligptoss-20b-v2) (`private=True`)<br>`e315db737c2f3440927b74d3f697b2d5ec7fe74f` | `bf88524fe9614b0172b44e4f471412cbbaba8a80d8e14955952f4aa1f28b9d8f` | `394105c1137d053cacbf9ab6a3fd0da86935b1724e8fa6fa59d8075f1c7ed3c8` (`6/6`) |
| 2 | `silimistral_24b_v2`<br>`mistralai/Devstral-Small-2-24B-Instruct-2512` (`d9ff3a2e073c`) | [`6b14277e5f905d98005b679a`](https://huggingface.co/jobs/ahrazzle/6b14277e5f905d98005b679a) | `5s / 114s / 119s` | `$0.000331` (`119/360000`) | [`ahrazzle/silimistral-24b-v2`](https://huggingface.co/ahrazzle/silimistral-24b-v2) (`private=True`)<br>`8d904e39e469118e422b5720797fb999e975d4fd` | `d5add38a4cc6cc5a8756d9462bd7c1cd87fc454b856b43f812338c2cc76cf564` | `b9d53d5cecff913401d37a00b9c4d4a2facd5071f882edfed7144fef9fafcc54` (`6/6`) |
| 3 | `silinemotron35_30b_v2`<br>`nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` (`a9904d24bcc1`) | [`6b1427805f905d98005b679f`](https://huggingface.co/jobs/ahrazzle/6b1427805f905d98005b679f) | `4s / 106s / 111s` | `$0.000308` (`37/120000`) | [`ahrazzle/silinemotron35-30b-v2`](https://huggingface.co/ahrazzle/silinemotron35-30b-v2) (`private=True`)<br>`32ead002530b4b5f622296fe78712cafc0e73747` | `51048195ccc3807607c5198d6c0537e3373f00fab45d0e29a21300fa902e2d56` | `2701b2048f11667942a7c08d00da774a4668a87f5e0eed728cba3f84464476c0` (`6/6`) |
| 4 | `silimuse_30b_v2`<br>`meta-models/Muse-Glimmer-30B` (`1297fd7dfeac`) | [`6b142964dccc34da9453aece`](https://huggingface.co/jobs/ahrazzle/6b142964dccc34da9453aece) | `5s / 104s / 109s` | `$0.000303` (`109/360000`) | [`ahrazzle/silimuse-30b-v2`](https://huggingface.co/ahrazzle/silimuse-30b-v2) (`private=True`)<br>`19b07ce9fc97ce03fb957ea6d36298140b5a0389` | `ba5225cdfe80ba107437eb45300d6f02e6b95fa01ce801fd1dc3d122a9a43cda` | `4055615478362211c3332f1123662419c3907b54fab235871cec3892b1d0056b` (`6/6`) |
| 5 | `siligemma4_31b_v2`<br>`google/gemma-4-31B-it` (`842da3794eaa`) | [`6b142965dccc34da9453aed5`](https://huggingface.co/jobs/ahrazzle/6b142965dccc34da9453aed5) | `5s / 102s / 107s` | `$0.000297` (`107/360000`) | [`ahrazzle/siligemma4-31b-v2`](https://huggingface.co/ahrazzle/siligemma4-31b-v2) (`private=True`)<br>`24b6ab90a8fa33d56552d2622fdb5c16d9377b09` | `a29007a4fe7147c21f12ed57809bee86d5d7105931c4a9b1b828a300f96e8c8f` | `0e59ff22f07ddf7bd36929d77b0e864f5ea212c9616c6c8031472dc4f5805935` (`6/6`) |

---

## 2. Calibrated Stage-2 SQNR Gate Results (`5/5 PASS`, `0` NaN, Full `codec_histogram` Coverage)

Calibrated floors enforced without loosening (`STAGE2_CODEC_MIN_SQNR_DB`): `D4_4D4STAR_H64 >= 6.0 dB`, `D4_SHIFT256_H64 >= 8.0 dB`, `E8_H64 >= 14.0 dB`, `MXFP8_G32 >= 20.0 dB`, `FP32_RAW >= 60.0 dB`.

| Model | Codecs Covered (`codec_histogram`) | Min SQNR (Floor) | Mean SQNR (Floor) | Per-Tensor Measurements (`backend=torch_cpu`) |
| :--- | :---: | :---: | :---: | :--- |
| `siligptoss_20b_v2` (`1,899`t) | `4/4` (`D4=1608, E8=97, FP32=193, MXFP8=1`) | **`10.5590 dB`** (`>= 8.0`) | **`39.7680 dB`** (`>= 25.50`) | `E8_H64` `layers.7.self_attn.k_proj.weight` (`full`): `18.0886 dB`<br>`MXFP8_G32` `embed_tokens.weight` (`strided`, `262,080` el): `31.4243 dB`<br>`FP32_RAW` `layers.7.mlp.router.bias` (`full`): `99.0000 dB`<br>`D4_SHIFT256_H64` `layers.6.mlp.experts.down_proj_bias` (`full`): `10.5590 dB` |
| `silimistral_24b_v2` (`643`t) | `4/4` (`D4=120, E8=161, FP32=361, MXFP8=1`) | **`9.5871 dB`** (`>= 8.0`) | **`39.5382 dB`** (`>= 25.50`) | `E8_H64` `layers.0.self_attn.k_proj.weight` (`strided`, `261,120` el): `18.0088 dB`<br>`MXFP8_G32` `embed_tokens.weight` (`strided`, `261,120` el): `31.5568 dB`<br>`FP32_RAW` `layers.0.mlp.down_proj.activation_scale` (`full`): `99.0000 dB`<br>`D4_SHIFT256_H64` `layers.0.mlp.down_proj.weight` (`strided`, `262,144` el): `9.5871 dB` |
| `silinemotron35_30b_v2` (`6,243`t) | `3/3` (`D4=5934, E8=95, FP32=214`) | **`9.9361 dB`** (`>= 8.0`) | **`36.1736 dB`** (`>= 24.00`) | `E8_H64` `layers.3.mixer.gate.weight` (`full`): `17.8878 dB`<br>`FP32_RAW` `layers.4.mixer.A_log` (`full`): `99.0000 dB`<br>`D4_SHIFT256_H64` `layers.3.mixer.experts.100.down_proj.weight` (`strided`, `261,696` el): `9.9361 dB`<br>`E8_H64` `layers.6.mixer.gate.weight` (`full`): `17.8704 dB` |
| `silimuse_30b_v2` (`627`t) | `4/4` (`D4=416, E8=1, FP32=209, MXFP8=1`) | **`9.8396 dB`** (`>= 8.0`) | **`39.6008 dB`** (`>= 25.50`) | `E8_H64` `lm_head.weight` (`strided`, `259,584` el): `18.0155 dB`<br>`MXFP8_G32` `embed_tokens.weight` (`strided`, `259,584` el): `31.5482 dB`<br>`FP32_RAW` `layers.0.input_layernorm.weight` (`full`): `99.0000 dB`<br>`D4_SHIFT256_H64` `layers.0.self_attn.k_proj.weight` (`full`): `9.8396 dB` |
| `siligemma4_31b_v2` (`832`t) | `4/4` (`D4*=180, D4=230, FP32=421, MXFP8=1`) | **`7.1843 dB`** (`>= 6.0`) | **`37.1036 dB`** (`>= 23.50`) | `D4_4D4STAR_H64` `layers.0.mlp.down_proj.weight` (`strided`, `258,048` el): `7.1843 dB`<br>`MXFP8_G32` `embed_tokens.weight` (`strided`, `258,048` el): `32.2749 dB`<br>`FP32_RAW` `layers.0.layer_scalar` (`full`): `99.0000 dB`<br>`D4_SHIFT256_H64` `layers.0.self_attn.k_proj.weight` (`strided`, `258,048` el): `9.9553 dB` |

- **Evaluation Scope Honesty (`Law 4`):** Full-model causal LM perplexity (`NLL/PPL`) and `K=1` LoRA recovery remain `NOT_RUN_IN_STAGE2` across all 5 repos (explicitly stated on every `README.md` and `stage2_sqnr_receipt.json`). On tensors exceeding `4,000,000` elements, `strided_first_mid_last` sampling verified 3 disjoint aligned row bands (`258,048–262,144` elements/tensor).

---

## 3. Teardown, Security & Hygiene Verification

- **HF Jobs Teardown (`hf jobs ps --namespace ahrazzle`):** `[]` (`0` running/scheduling jobs; saved at `$HOME/Projects/expedition/scratch/live_track2b_stage2/hf_jobs_ps_final.json`).
- **Repository Visibility & Card Hygiene:** `5/5` HF repos confirmed `private=True`; `5/5` `README.md` cards passed initial `apros` prose check (`apros_prose_clean=True`, `internal_ids=0`, `leaks=0`, `NOT_RUN` replaced in `README.md` with Stage-2 SQNR metrics and `stage2_sqnr_receipt.json` SHA-256; note: `verification_receipt.json` retained stale `NOT_RUN` until remediated across all 6 repos in `scratch/HF_CORE6_SOP13_FIX_RECEIPT.md`); `5/5` `SHA256SUMS` (`6/6` entries each) verified against Hub downloads.
- **Zero Local Weights (`WEIGHTS=0`):** `0` `.slqw`/`.safetensors`/`.pt`/`.bin` files in `$HOME/Projects/expedition/scratch/live_track2b_stage2/` or `scratch/track2b_v2/`.
- **Artifacts Directory:** `$HOME/Projects/expedition/scratch/live_track2b_stage2/` (`live_stage2_summary.json` `sha256:0dbc3df17b7f017ce903f1e05804a25ebb53a62ba8430e67e4217478c561135d`, submit/wait/inspect/logs for all 5 passing + 2 evicted attempt-1 jobs, `hf_jobs_ps_final.json`, and `verified/` Hub file mirrors).
