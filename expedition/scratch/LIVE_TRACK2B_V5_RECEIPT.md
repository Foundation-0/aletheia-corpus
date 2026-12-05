# Live HF Jobs Launch Receipt: Track 2B `.slqw v5` Converged Core-8F Rollout

- **Date (UTC):** `2026-12-05` (`13:59:13Z` – `14:44:13Z`)
- **Agent:** `run-track2b-live` (Board `#6669`, post R6 unanimous `CLEAR_FOR_LIVE_SPEND (0 P0 | 0 P1 | 3 P2)` `#6667`)
- **Verdict:** **`PASS (6/6 Fresh Core-8F Models Packed, 7/7 HF Jobs COMPLETED RC=0, 0 Retries, 0 Orphans)`**
- **Audited Code & Plan (Zero Mutations):**
  - `Moissanite-Labs/sili-vertical @ feat/track2b-v5-adapters @ 7471182ffb2bc024ed3f28508b47710bf6b2a519` (local `repos/sili-vertical` clean on `main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96`)
  - `$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_packer.py` (`sha256:341109b51d4d3ec4a8a681721a9a460ef848a4be64aca2f8837562e44c9f7457`)
  - `$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_registry.py` (`sha256:48dd1be6d4ece79d5c6fafab33883102023c77d4c9d01c8ee88714c56dd85949`)
  - `$HOME/Projects/expedition/scratch/track2b_v2/hf_jobs_staging_plan.json` (`sha256:69b2241124164291ed18ebbba7b2b8ace800d5a339b3177bfb79b57e22b07803`)
- **HF Auth Namespace:** `ahrazzle` (`orgs=M-Labs`), `H4` 0-Claude compliant.
- **Total Live Spend vs. Audited Cap:**
  - **Actual Running Spend:** **`337129/180000` USD = `$1.872939`** (`2,684s` = `44.73m` across `6x rtx-pro-6000` + `1x cpu-basic`)
  - **Actual Total-Wall Spend (incl. `44s` scheduling):** **`114119/60000` USD = `$1.901983`** (`2,728s` = `45.47m`)
  - **Audited Core-8F Net Reuse Cap:** **`5007/200` USD = `$25.035000`** (`<= $29.99` hard cap) — **`92.40%` under cap (`$23.1330` saved)**!
- **Total `.slqw v5` Output Packed (6 Fresh Models, 100% Cloud-Side, `WEIGHTS=0` Locally):** `54,834,320,256 B` (**`51.0684 GiB`**), `31,746` tensors packed, `2,021` vision/MTP/aux tensors stripped, `60/60` remote upstream shards evicted on-cloud.

---

## 1. Per-Model HF Jobs Execution & Spend Ledger (`7/7 COMPLETED`)

Launch sequence followed strict canary-first gating (`gpt-oss-20b` canary verified `COMPLETED` + `hf jobs ps = 0` before launching remaining 5 fresh models in ascending timeout-cap cost order):

| # | Slug / Upstream Model (Pinned SHA) | Stage & HF Job ID | Flavor | Wall Time (Sched / Run / Total) | Exact Spend (Run / Total USD) | Timeout Cap USD | Target HF Repo (Visibility) & Commit SHA | `.slqw v5` Size (GiB / Bytes) & Tensors | Archive SHA-256 |
| :-: | :--- | :--- | :--- | :---: | :---: | :---: | :--- | :--- | :--- |
| 1 *(Canary)* | `siligptoss_20b_v2`<br>`openai/gpt-oss-20b` (`6cee5e81ee83`) | `s1` [`6b1418aadccc34da94534778`](https://huggingface.co/jobs/ahrazzle/6b1418aadccc34da94534778) | `rtx-pro-6000` | `6s` / `262s` / `268s` | `$0.200139` (`1441/7200`)<br>`$0.204722` (`737/3600`) | `$3.300` (`33/10`) | [`ahrazzle/siligptoss-20b-v2`](https://huggingface.co/ahrazzle/siligptoss-20b-v2) (`private=True`)<br>`a7f7c334fe00cfaa1150942002755bbd48f0cae6` | **`5.8714 GiB`** (`6,304,412,608 B`)<br>`1,899` packed / `0` stripped / `3` shards evicted | `84fb35ec4fb46713753d17d647dd3bfdaf6839bc99843d910f0661dd58b89497` |
| 2 | `silimistral_24b_v2`<br>`mistralai/Devstral-Small-2-24B-Instruct-2512` (`d9ff3a2e073c`) | `s1` [`6b1419e85f905d98005b165e`](https://huggingface.co/jobs/ahrazzle/6b1419e85f905d98005b165e) | `rtx-pro-6000` | `6s` / `355s` / `362s` | `$0.271181` (`781/2880`)<br>`$0.276528` (`1991/7200`) | `$3.850` (`77/20`) | [`ahrazzle/silimistral-24b-v2`](https://huggingface.co/ahrazzle/silimistral-24b-v2) (`private=True`)<br>`6e4f61184932117d58a95e3a4c7fa2859aac15a9` | **`6.9560 GiB`** (`7,468,934,848 B`)<br>`643` packed / `222` stripped / `6` shards evicted | `375b70de84575539143c5a628be92010ff007b725e19d5ee76bfe9898bf7688f` |
| 3a | `siliqwen4_v2_b2pro` *(Stage-1 Pack)*<br>`Qwen/Qwen4-35B-A3B` (`849378c8db0d`) | `s1` [`6b141b7d5f905d98005b1fe3`](https://huggingface.co/jobs/ahrazzle/6b141b7d5f905d98005b1fe3) | `rtx-pro-6000` | `5s` / `889s` / `895s` | `$0.679097` (`9779/14400`)<br>`$0.683681` (`1969/2880`) | `$4.125` (`33/8`) | `ahrazzle/siliqwen4-v2-b2pro-staging` (`deleted post-S2`)<br>`4e4d188dd9780adfce4ae095b917921080586774` | **`14.6105 GiB`** (`15,687,935,296 B`)<br>`21,502` packed / `364` stripped / `33` shards evicted | `077a4097771946291ca4b302064dc0557d40c4cf3626b0faf898c1468614dd8b` |
| 3b | `siliqwen4_v2_b2pro` *(Stage-2 Verify & Promote)*<br>`Qwen/Qwen4-35B-A3B` (`849378c8db0d`) | `s2` [`6b141f2b5f905d98005b3977`](https://huggingface.co/jobs/ahrazzle/6b141f2b5f905d98005b3977) | `cpu-basic` | `5s` / `233s` / `239s` | `$0.000647` (`233/360000`)<br>`$0.000664` (`239/360000`) | `$0.010` (`1/100`) | [`ahrazzle/siliqwen4-v2-b2pro`](https://huggingface.co/ahrazzle/siliqwen4-v2-b2pro) (`private=True`)<br>`a051e9d4894ee6e659d0385fd6905ef599104c02` | Stage-2 verified + promoted (`4/4` codecs `PASS`); staging repo deleted cleanly | `077a4097771946291ca4b302064dc0557d40c4cf3626b0faf898c1468614dd8b` |
| 4 | `silinemotron35_30b_v2`<br>`nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` (`a9904d24bcc1`) | `s1` [`6b141f2ddccc34da945371f1`](https://huggingface.co/jobs/ahrazzle/6b141f2ddccc34da945371f1) | `rtx-pro-6000` | `6s` / `338s` / `344s` | `$0.258194` (`1859/7200`)<br>`$0.262778` (`473/1800`) | `$4.400` (`22/5`) | [`ahrazzle/silinemotron35-30b-v2`](https://huggingface.co/ahrazzle/silinemotron35-30b-v2) (`private=True`, `openmdw-1.1`)<br>`18e31db52da3b42bfaa73c512fe868915f9cf1e1` | **`8.2218 GiB`** (`8,828,064,384 B`)<br>`6,243` packed / `270` stripped / `14` shards evicted | `2d0beb8688abfe9beef598209b29632ab045340c260fea59300caffb50b1cae1` |
| 5 | `silimuse_30b_v2`<br>`meta-models/Muse-Glimmer-30B` (`1297fd7dfeac`) | `s1` [`6b1420ae5f905d98005b42c2`](https://huggingface.co/jobs/ahrazzle/6b1420ae5f905d98005b42c2) | `rtx-pro-6000` | `6s` / `336s` / `342s` | `$0.256667` (`77/300`)<br>`$0.261250` (`209/800`) | `$4.400` (`22/5`) | [`ahrazzle/silimuse-30b-v2`](https://huggingface.co/ahrazzle/silimuse-30b-v2) (`private=True`)<br>`80a7df403805db1526d4d21d08d0f7c8df7df0bc` | **`8.1677 GiB`** (`8,770,051,200 B`)<br>`627` packed / `809` stripped / `2` shards evicted | `be0e2308bce5406a3a451621dbb0b843387515702237ce28081a2ffa147a3555` |
| 6 | `siligemma4_31b_v2`<br>`google/gemma-4-31B-it` (`842da3794eaa`) | `s1` [`6b142227dccc34da945382ef`](https://huggingface.co/jobs/ahrazzle/6b142227dccc34da945382ef) | `rtx-pro-6000` | `6s` / `271s` / `278s` | `$0.207014` (`2981/14400`)<br>`$0.212361` (`1529/7200`) | `$4.950` (`99/20`) | [`ahrazzle/siligemma4-31b-v2`](https://huggingface.co/ahrazzle/siligemma4-31b-v2) (`private=True`)<br>`bf5bf5d4f5fbe6395fcbe935481b8c5a1fa65a71` | **`7.2410 GiB`** (`7,774,921,920 B`)<br>`832` packed / `356` stripped / `2` shards evicted | `5eec973a7000f96d4eec74c536089ef2a26d8f73de8083fa1cb936254ef6d433` |
| **Sum** | **6 Fresh Core-8F Models** | **7 Jobs (`7/7 COMPLETED`)** | `6x RTX PRO 6000` + `1x cpu-basic` | `41s` / `2,684s` / `2,728s` | **`$1.872939`** (`337129/180000`)<br>**`$1.901983`** (`114119/60000`) | **`$25.035`** (`5007/200`) | **6 Private Staged Target Repos** (`0` leaks, `0` internal IDs, `apros_prose_clean=True`) | **`51.0684 GiB`** (`54,834,320,256 B`)<br>`31,746` packed / `2,021` stripped / `60` shards evicted | All 6 `SHA256SUMS` sealed on Hub |

### Reused Already-Live Core-8F Models (`$0.00` Incremental Spend -> Full 8/8 Core-8F Coverage)
- [`ahrazzle/SilInkling-2.0`](https://huggingface.co/ahrazzle/SilInkling-2.0) (`private=False`, live SHA `72792978f55a44b7625a73a808d2f6435db8736a`) — `$0.00` reused.
- [`ahrazzle/SiliGoedel-V3`](https://huggingface.co/ahrazzle/SiliGoedel-V3) (`private=False`, live SHA `c2ad878f6155c53a1d09b4a9c635df07e38ff9de`) — `$0.00` reused.

---

## 2. SQNR Verification Table & Evaluation Scope Honesty

### `siliqwen4_v2_b2pro` Stage-2 Full-`codec_histogram` Zero-Shot Dequant SQNR (`PASS`, Job `6b141f2b5f905d98005b3977`, `cpu-basic`)
- **Manifest Integrity (`v5`, `family_id=1`, `21,502` tensors):** `D4_SHIFT256_H64: 20,808`, `E8_H64: 445`, `FP32_RAW: 245`, `INT64_RAW: 3`, `MXFP8_G32: 1` -> **`PASS`**
- **SQNR Gate:** `min_sqnr_db = 9.9503 dB` (`>= 8.0 dB` floor), `mean_sqnr_db = 39.6028 dB` (`>= 25.5 dB` floor), **`4/4` required non-`INT64_RAW` codecs covered (`missing_codecs=[]`)**, `1` upstream ref shard (`model-00032-of-00033.safetensors`) fetched & evicted cleanly (`evicted_remote_ref_shards=1`), `backend=torch_cpu`.

| Codec | Tensor Name | Shape / Sampling Mode | SQNR (dB) | RMSE | Max Abs Err |
| :--- | :--- | :--- | :---: | :---: | :---: |
| `E8_H64` | `model.language_model.layers.12.mlp_hyper_connection.block_inject_weight.weight` | `[4, 8192]` (`full`) | `17.9789` | `0.005906` | `0.047852` |
| `MXFP8_G32` | `model.language_model.embed_tokens.weight` | `[248320, 2048]` (`strided_first_mid_last`: `[0..42], [124138..124182], [248278..248320]`, `262,144` elems) | `31.4821` | `0.000255` | `0.003906` |
| `FP32_RAW` | `model.language_model.layers.13.linear_attn.A_log` | `[32]` (`full`) | `99.0000` | `0.000000` | `0.000000` |
| `D4_SHIFT256_H64` | `model.language_model.layers.0.mlp.shared_expert_gate.weight` | `[1, 2048]` (`full`) | `9.9503` | `0.002675` | `0.014282` |

### Other 5 Stage-1 Direct Private Targets (`siligptoss_20b_v2`, `silimistral_24b_v2`, `silinemotron35_30b_v2`, `silimuse_30b_v2`, `siligemma4_31b_v2`)
- Stage-1 packing verified `.slqw v5` 256-byte header routing metadata (`v5_ext`), payload CRC-32 + SHA-256, `SHA256SUMS` parity (`5` entries each), root `config.json`, upstream `NOTICE_UPSTREAM_LICENSE.txt`, and `apros` README hygiene (`0` internal IDs, `0` leaks).
- Per the audited plan, standalone Stage-2 upstream SQNR verification is **`NOT_RUN`** for these 5 private targets (explicitly disclosed on each repo's `README.md`), and full-model causal LM NLL/PPL + `K=1` LoRA recovery remain `NOT_RUN` (deferred to Stage-3 evaluation before any public promotion).

---

## 3. Teardown, Security & Hygiene Verification (`SOP-17` / `SOP-13`)

- **Orphan-Job Teardown (`hf jobs ps --namespace ahrazzle`):** `[]` (**`0` active/running/scheduling jobs**; raw proof saved in `$HOME/Projects/expedition/scratch/live_track2b_v5/hf_jobs_ps_final.json`).
- **Staging Repo Cleanup:** `ahrazzle/siliqwen4-v2-b2pro-staging` verified **`DELETED_CLEANLY`** post Stage-2 promotion (`hf models info` returns not-found).
- **Visibility (`SOP-11b` / `SOP-13`):** All 6 newly produced HF repos remain **`private=True`** pending PI public-release decision / optional Stage-2/Stage-3 evals. All 6 live `README.md` cards verified `apros_prose_clean=True`, `internal_ids=0`, `leaks=0`, root `config.json` present, and upstream licenses preserved (`apache-2.0` x5, `other`/`openmdw-1.1` for Nemotron-3.5).
- **Zero Local Weights (`WEIGHTS=0`):** `0` `.slqw`/`.safetensors`/`.pt`/`.bin` files in `$HOME/Projects/expedition/scratch/live_track2b_v5/`.
- **Zero Code Mutation:** All 4 files in `$HOME/Projects/expedition/scratch/track2b_v2/` retain exact audited R6 SHA-256 checksums; `$HOME/Projects/expedition/repos/sili-vertical` remains clean (`## main...origin/main`, `0` dirty files).
- **Audit-Check Hygiene:** `aletheia audit-check $HOME/Projects/expedition/scratch/live_track2b_v5 --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS`** (`64` files, `30` JSON files, `0` CRLF, `0` secrets/leaks, `0` JSON errors, `0` host-path findings, `0` symlinks, `0` safety findings).
- **Artifacts Directory:** `$HOME/Projects/expedition/scratch/live_track2b_v5/` (submit JSONs/raw outs, wait JSONs, inspect JSONs, redacted job logs, model info JSONs, fetched `README.md` cards, `live_run_summary.json`, `hf_jobs_ps_final.json`).
