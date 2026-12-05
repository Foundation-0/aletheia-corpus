# Blinded 2-Arch Non-Claude R2 Delta Audit (`SOP-11` / `SOP-11b`): `SiliQwen-4-35B-A3B-8GB-B2-Pro`, `siliqwen#5`, & `qwen4-linguistic-tokenpage-ple`

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-b2pro-r2` (`#6472`) per `SOP-11` / `SOP-11b` / `SOP-13` / `SOP-20` (**`H4` STRICT ZERO CLAUDE**, `0` Gemini external auditors, `$0.00` CPU-only local verification, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/siliqwen4_b2pro_r2_audit/` deleted + `rmdir`'d post-verdict).
- **Overall R2 Delta Verdict:** **`NEEDS-FIX` — HOLD `[BLINDED PASS]`** (`P0: 0 | P1: 2 | P2: 9` consolidated across the 3-target live wave).
  - **Core R2 Engineering Closures (`793506b -> 6b1eea66`):** **ALL CLOSED** — R1 `P1-1` (`39.31 MiB / 5.04 MiB / 131,977 / 137,179` layout parity, `0` stale `159.99 MiB / 139030 / 5.05 MiB`), R1 `P1-2` (real `packed_q5` `5,845 B/tok` `uint8` NVFP4 KV + Block-4 `D4_SHIFT256+H64` QSA indexer + sparse `<=2,051`-tok unpack + 4D RoPE fix + non-vacuous `--kv-selftest`), AND **`13/13`** R1 `P2`s are verified closed in code, JSON, and live tests.
  - **Why `[BLINDED PASS]` Is Held (2 Fast Card/Comment `P1`s — `0` Re-Quantization / `0` `.slqw` Changes):**
    1. **`P1-1` (`hf_model/README.md:112`, `siliqwen/siliqwen/siliqwen4_packed_engine.py:1622`):** Published model card claims `"190 MiB recurrent/scratch"` alongside `128K` `7.6933 GiB` alloc / `7.9668 GiB` total, whereas `siliqwen4_codecs.py:206,210` actually sums `62.02 MiB + 48.00 MiB = 110.02 MiB` (`80 MiB` contradiction; plugging `190 MiB` yields `8.0449 GiB > 8.00 GiB`, breaking the `<= 8.00 GiB` claim on the same line). Caught independently by BOTH external auditors (`qwen4-max` `P1-A`, `mistral-large-4-0` `P2-1`) and host arithmetic check.
    2. **`P1-2` (`hf_model/README.md:112`, `hf_dataset/README.md:102`, `rtx3080_8gb_nvml_bench.json:29,31`):** `128K` total `7.9668 GiB` (`7.6933 GiB` alloc + `280 MiB` CUDA ctx; or `~7.89 GiB` even with the `~201 MiB` live `meminfo` overhead observed on the RTX 3080 Laptop) exceeds the showcased laptop's entire **`7.7087 GiB`** CUDA-usable VRAM (`7.5418 GiB` initial free), yet `hf_model/README.md:112` attributes pending `32K/64K/128K` live GPU timing *solely* to the `0.15 tok/s` speed ceiling without stating that `128K` is a nominal-`8.00 GiB` oracle (requiring `>= 7.97 GiB` usable VRAM or fewer `--vram-experts`).
- **Audited Targets (Exact Live SHAs):**
  1. GitHub PR **`Moissanite-Labs/siliqwen#5`** (`feat/siliqwen4-bankai-8gb`) @ `6b1eea663fad552b88c1d3b5898ed340425b4e66` (diff vs `793506b`: `10` files, `+803/-146`; PR `OPEN`, `[PRE-AUDIT / LIVE-PREVIEW]` retained).
  2. Live HF Model **`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`** @ `f3cc7020129f7b75edf4e5b36a994a9c7f2bd2ae` (`private=False`, `0` `"v1"` model branding, `0` internal IDs, `15/15` `SHA256SUMS` + live raw/LFS parity `OK`, `[PRE-AUDIT / LIVE-PREVIEW]` retained).
  3. Live HF Dataset **`ahrazzle/qwen4-linguistic-tokenpage-ple`** @ `d787480d27e80de3053d641e2a92ebb0bd63bed9` (`private=False`, `9/9` `SHA256SUMS` + live raw/LFS parity `OK`, `39.31 MiB / 5.04 MiB` layout synced cleanly, `[PRE-AUDIT / LIVE-PREVIEW]` retained).

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` | `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`) | `852.6s`, `rc=0`, `21` turns, `78` tool calls | `NEEDS-FIX` (`0\|2\|7`) | **Verified BOTH `P1-A` (`P1-1` below) and `P1-B` (`P1-2` below)** directly against `hf_model/README.md:112`, `siliqwen4_codecs.py:206,210`, `siliqwen4_packed_engine.py:1622`, and `rtx3080_8gb_nvml_bench.json:29,31,104-122`; verified all `7/7` `P2` items (`P2-6` refined: live `--kv-selftest` locally confirmed `k_nvfp4_sqnr_db = 20.439 dB`, though JSON output is not staged in `hf_model/`). |
| `vibe` | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`) | `116.5s`, `rc=0`, `7` assistant turns, `30` `read_file` calls (`0` bash) | `PASS` (`0\|0\|3`) | Independently recomputed all `39.31 MiB / 5.04 MiB / 5,845 B/tok / 32K/64K/128K` arithmetic, confirmed all R1 `P1`/`P2` closures, and **independently flagged the exact `190.02 MiB` vs `110.02 MiB` stale constant mismatch** (scored `P2-1` by `vibe`, upgraded to `P1-1` once verified to contradict `hf_model/README.md:112` by `80 MiB`). |
| Council Cross-Check | Host deterministic & targeted source inspection | Locked RO snapshot (`chmod -R a-w`), exact integer arithmetic script, `sha256sum`, live HF API/HTTPS parity, `verify_slqw4_archive`, `3x -I`, CPU Torch tests, `--parity-selftest`, `--kv-selftest`, `--mock-selftest`, `build.sh --dry-run`, `publish_hf_artifact.sh --dry-run`, `aletheia audit-check` | Local CPU `$0.00` | **`NEEDS-FIX` (`0\|2\|9`)** | Independently discovered `190.02 MiB` vs `110.02 MiB` (`STATIC_SCRATCH_BYTES = 48 MiB`), confirmed `P1-1` and `P1-2` against live RTX 3080 `meminfo` delta (`+201..213 MiB` over reserved), added `_run_qsa_layer:1134-1137` `+72 MiB` simultaneous `torch.cat` peak into `P2-2`, and verified `100%` of deterministic tests pass. |

Full verbatim external reviewer critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIQWEN4_B2PRO_R2_CRITIQUES.md`.

---

## 2. Independent Deterministic Verification Matrix (`$0.00` CPU / Offline)

| Target | Check | Result / Digest |
| :--- | :--- | :--- |
| **`siliqwen#5`** | `tests/test_siliqwen4_cpu.py` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **`5/5 OK`** (`3/3` runs) |
| **`siliqwen#5`** | `tests/test_siliqwen_v3_cpu.py` (`3x -I`) | **`4/4 OK`** (`3/3` runs) |
| **`siliqwen#5`** | `siliqwen/siliqwen4_quant_packer.py --cpu-selftest` (`3x -I`) | **Bit-exact** `92f5bfec03f37afeb4a6c511a176642d19055ffd244e87a1faebd00388d96fde` |
| **`siliqwen#5`** | `scripts/build_qwen4_clusters.py --self-test` (`3x -I`) | **Bit-exact** `1831c9cfb0dc2f1a522986aee7ef80a6ed3cd127814714659cb245ab50b87a27` |
| **`siliqwen#5`** | `siliqwen/eval_siliqwen4_gates.py --cpu-selftest` (`3x -I`) | **Bit-exact** `6a6fc5da56f3d11722ceeed2beb7b91a11f716d07b879b080092c41a7786c902` |
| **`siliqwen#5`** | `scripts/diagnose_real_qwen4_ple.py --mock-selftest` (`3x -I` venv) | **Bit-exact** `cc8615dc58ed4331745fa3791967c5257847ee3858d7b3727ee33dbed4fe1a85` |
| **`siliqwen#5`** | `tests/test_siliqwen4_torch.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **`3/3 OK`** (`18.614s`, incl. `test_03_packed_q5_kv_memory_budgets_bf16_parity_and_neg_controls`) |
| **`siliqwen#5`** | `siliqwen/siliqwen4_packed_engine.py --parity-selftest` (CPU offline vs `Qwen4ExpForCausalLM`) | **`passed: true`** (`prefill_max_abs_diff=1.639e-07`, `max_decode_diff=9.686e-08`) |
| **`siliqwen#5`** | `siliqwen/siliqwen4_packed_engine.py --kv-selftest` (CPU offline) | **`passed: true`** (`5,845 B/tok`, `k_nvfp4_sqnr_db=20.439`, `idx_q5_d4_sqnr_db=9.982`, dense `cos>=0.9977`, sparse `cos>=0.9850`, `4/4` neg controls, `1,830 B` vs `18,432 B` live cache bytes) |
| **`siliqwen#5`** | `siliqwen/siliqwen4_quant_packer.py --torch-selftest` (CPU offline) | **`overall_pass: true`** (`kn_delta_f0=1.518e-18`, `4` SKUs `max_lattice_rt_err=0.0`) |
| **`siliqwen#5`** | `siliqwen/eval_siliqwen4_gates.py --mock-eval` (CPU offline) | **`overall_pass: true`** (`B1/B2/B2-Max PROMOTE`) |
| **`siliqwen#5`** | `scripts/brev_build_and_eval_b2pro.py --mock-selftest` (CPU offline) | **`verdict_overall_pass: true`** (`2.29s`, validation-split `cal_chunks[:4]` gates active) |
| **`siliqwen#5`** | `scripts/run_brev_siliqwen4_build.sh --dry-run` | **`7/7 PASS`** (`$0.00` spend, incl. `--kv-selftest`) |
| **`hf_model`** | `sha256sum -c SHA256SUMS` + live HF API/raw/LFS parity @ `f3cc7020129f` | **`15/15 OK`**, `checked=16`, `mismatches=[]`, `extra_local=[]`, `missing_in_sums=[]` |
| **`hf_model`** | `verify_slqw4_archive(siliqwen4_b2.slqw, verdict_path=STAGE1_VERDICT.json)` | **`verified=True`, `verdict_checked=True`** (`1,102` tensors, `gpu_payload=7,379,149,592 B`, `cpu_payload=8,371,055,616 B`, `payload_crc32=1286127283`, `iris_step=0x8dd91682`, `iris_full=0x7960403a`) |
| **`hf_dataset`** | `sha256sum -c SHA256SUMS` + live HF API/raw/LFS parity @ `d787480d27e8` + layout repro | **`9/9 OK`**, `checked=10`, `mismatches=[]`, `build_qwen4_clusters.py` byte-identical to `siliqwen#5`, `build_slqw4ple_layout_spec() == data/qwen4_slqw4ple_layout.json` (`39.31 MiB` / `5.04 MiB` / `131,977` / `137,179`) |
| **Both HF Repos** | `publish_hf_artifact.sh --dry-run` | **`PASS` (`2/2`)** (`0` secrets, `0` host paths, `0` internal IDs, `0` `__pycache__`, valid `config.json` & `LICENSE`) |
| **Hygiene Scan** | `aletheia audit-check <file> --safety-scan --include-host-hygiene` | **`17/17 PASS`** across all `10` R2 changed files in `siliqwen#5` + `7` changed/key HF text/JSON files (`0` leaks, `0` host paths, `0` `"v1"` model branding) |

---

## 3. R1 Closure Verification Matrix (`793506b -> 6b1eea66` + HF `f3cc7020` / `d787480d`)

| Prior R1 Item | Status | Verification Evidence (`file:line`) |
| :--- | :--- | :--- |
| **R1 `P1-1`** (Stale `159.99 MiB / 139030` layout ledger) | **CLOSED** | `scripts/build_qwen4_clusters.py:597-620,689-699,792-798` (`8192*1056 + 40000*544 + 20971520*33//64 = 41,224,192 B = 39.31 MiB`, `64K = 7.7113 GiB / 295.68 MiB free`, `128K Q5-D4 = 7.9951 GiB / 5.04 MiB free`, `max_ctx = 131,977 / 137,179 / 139,029`); byte-identical in `hf_dataset/scripts/build_qwen4_clusters.py`; regenerated `hf_dataset/data/qwen4_slqw4ple_layout.json` exact match; `0` hits for `159.99`, `139030`, `5.05` across all 3 targets. |
| **R1 `P1-2`** (`BF16` KV `23,040 B/tok` vs `8 GiB` budget) | **CLOSED (Engine & Disclosure)** | `siliqwen/siliqwen4_packed_engine.py:149-262,579-595,1094-1206,1268-1292,1606-1839`: real packed `uint8` NVFP4 KV (`5,760 B/tok`, `20.439 dB` SQNR) + packed Block-4 `D4_SHIFT256+H64` QSA indexer (`85 B/tok`, `9.982 dB` SQNR) + `<=7,680 B` rolling BF16 tail = exact `5,845 B/tok` measured from real packed tensors; sparse path gathers & unpacks only `sel_idx <= 2,051` tokens; 4D `qwen4_apply_rope` fixed (`:1175,:1244`); `kv_cache_mode` (`"packed_q5"` / `"bf16"`) clearly disclosed in `hf_model/README.md:110-112` & `STAGE1_VERDICT.json:67-87`. *(Two card-framing P1 defects introduced in R2 prose are tracked separately in Section 4.)* |
| **R1 `P2-1`** (`+5.05` vs `5.04 MiB` / `139030`) | **CLOSED** | Reconciled to tail-inclusive `5.04 MiB` / `131,977` / `137,179` / `139,029` across `siliqwen4_ple_tokgroup.py`, `build_qwen4_clusters.py`, `qwen4_slqw4ple_layout.json`, `STAGE1_VERDICT.json`, and both READMEs. |
| **R1 `P2-2`** (Stale `siliqwen4_ple_tokgroup.py:11-13` docstring) | **CLOSED** | Updated at `siliqwen/siliqwen4_ple_tokgroup.py:11-14,458`. |
| **R1 `P2-3`** (KN Pass-2 shard peak memory & `:364` comment) | **CLOSED** | Added `ple_row_chunk = 65536` FP64 inner chunking to Pass 1 & Pass 2 (`siliqwen/siliqwen4_quant_packer.py:364-472`), preserving exact global-to-local overlap arithmetic and energy accounting. |
| **R1 `P2-4`** (Untiled `unpack_tensor_torch` E8) | **CLOSED** | Tiled at `chunk_groups = 16384` (`siliqwen/siliqwen4_codecs.py:2015-2031`). |
| **R1 `P2-5`** (Discarded `dq_out` in `pack_state_dict_to_slqw4`) | **CLOSED** | Passes `return_dq=False` (`siliqwen/siliqwen4_quant_packer.py:618`); per-chunk `rt_err` & `sqnr_db` remain live. |
| **R1 `P2-6`** (`_lookup_embed_mmap` bounds check) | **CLOSED** | `EMBED_TOKEN_OOB` & `EMBED_MMAP_OOB` guards (`siliqwen4_packed_engine.py:878-880`) + genuine negative control (`:1749-1753`). |
| **R1 `P2-7`** (`_load_lora_sidecar` shape/rank/finiteness) | **CLOSED** | Fail-closed checks (`LORA_MISSING_B`, `LORA_UNKNOWN_TARGET`, `LORA_NON_2D_TARGET`, `LORA_BAD_SHAPE`, `LORA_NONFINITE`, `:798-830`) + negative controls (`:1764-1792`). |
| **R1 `P2-8`** (`UE8M0 0xFF` `+inf` in `FastCodecDequant`) | **CLOSED** | `ue8m0_lut[255] = float("nan")` (`:124`) + `MXFP8_UE8M0_NAN_SCALE` fail-closed guard (`:291-295`) + negative control (`:1756-1761`). |
| **R1 `P2-9`** (`bench_rtx3080_8gb_nvml.py` gates) | **CLOSED** | Promoted `det_3x_logits_sha_exact` & `host_rss_under_limit` into `gates`, added `--kv-cache-mode` (`scripts/bench_rtx3080_8gb_nvml.py:81-83,123,210-219,238`). |
| **R1 `P2-10`** (Held-out split used for PLE/LoRA selection gates) | **CLOSED** | Moved both PLE codec upgrade & LoRA `kept` gates onto validation `cal_chunks[:4]` (`scripts/brev_build_and_eval_b2pro.py:925,1014-1016,1135,1187-1188`) + honest R1 build disclosure in `hf_model/README.md:230`. |
| **R1 `P2-11`** (`hf_model/README.md` framing polish) | **CLOSED** | Updated `55.52B` packed text (`103.41 GiB`, `7.05x`) vs `56.82B` full (`105.84 GiB`, `7.22x`), `0x448 = 0x008 | 0x040 | 0x400 (unknown)`, `overall_pass = false` disclosure (`:134,140`), and FP64 `2.72e-15` vs BF16 `4.4375` KN delta (`:45`). |
| **R1 `P2-12`** (`STAGE1_VERDICT.json` metadata nits) | **CLOSED** | Added `routed_codec_id` to `compute_qwen4_8gb_budget` (`siliqwen4_codecs.py:822,849-858`), `ple_mxfp8_proj=True` default to `eval_siliqwen4_gates.py:91,161`, and reconciled `STAGE1_VERDICT.json:35,62-63` (`d4_shift256_h64`, `+140 B` `35` int64 PLE metadata delta). |
| **R1 `P2-13`** (Stale `run_brev_siliqwen4_build.sh` defaults) | **CLOSED** | Updated to `siliqwen4-b2pro`, `massedcompute_RTXPro6000`, `SiliQwen-4-35B-A3B-8GB-B2-Pro`, and added `--kv-selftest` preflight (`scripts/run_brev_siliqwen4_build.sh:14-15,25,147-148`). |

---

## 4. Remaining Blocking Findings (`P0 = 0`, `P1 = 2` — Hold `[BLINDED PASS]`)

### `P1-1` — Published Model Card Claims `190 MiB` Recurrent/Scratch While Cited Budgets Use `110.02 MiB` (`80 MiB` Contradiction)
- **Locations:**
  - `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/README.md:112` (`"6.8724 GiB weights + KV + 190 MiB recurrent/scratch <= 7.80 GiB allocated ... 128K (7.6933 GiB alloc / 7.9668 GiB total)"`)
  - `$HOME/Projects/siliqwen/siliqwen/siliqwen4_packed_engine.py:1622` (`# 62.02 MiB + 128 MiB = 190.02 MiB`)
  - Actual constants: `siliqwen/siliqwen4_codecs.py:206,210` (`STATIC_SCRATCH_BYTES = 48 * MIB = 50,331,648 B`, `CONSTANT_RECURRENT_BYTES = 65,028,096 B = 62.02 MiB`).
- **Root Cause & Impact:** `62.02 MiB + 48.00 MiB = 110.02 MiB` (`115,359,744 B`), NOT `190.02 MiB` (`80 MiB` discrepancy). Exact re-derivation confirms `7,379,149,592 + 131,072 * 5,845 + 7,680 + 115,359,744 = 8,260,632,856 B = 7.6933 GiB` (`+ 280 MiB CUDA ctx = 7.9668 GiB`, `+34.05 MiB` free). Plugging the card's stated `190 MiB` into its own decomposition pushes `128K` total to **`8.0449 GiB > 8.00 GiB`**, directly contradicting the `<= 8.00 GiB` and `+5.04 MiB` / `+34.05 MiB` free figures on the very same line. Flagged independently by `qwen4-max` (`P1-A`), `mistral-large-4-0` (`P2-1`), and host verification.
- **Minimal Fix:** Update `hf_model/README.md:112` from `190 MiB recurrent/scratch` to `110.02 MiB recurrent/scratch (62.02 MiB recurrent + 48 MiB static scratch)` and fix the comment in `siliqwen/siliqwen4_packed_engine.py:1622` to `# 62.02 MiB + 48.00 MiB = 110.02 MiB`.

### `P1-2` — `128K in 8 GiB` Headline Not Reconciled with Showcased RTX 3080 Laptop's `7.7087 GiB` CUDA-Usable / `7.5418 GiB` Initial-Free VRAM
- **Locations:**
  - `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/README.md:112`
  - `$HOME/hf-releases/qwen4-linguistic-tokenpage-ple/README.md:102`
  - `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/rtx3080_8gb_nvml_bench.json:29,31,104-122` (`gpu_total_vram_gib = 7.7087`, `gpu_initial_free_vram_gib = 7.5418`, live `meminfo` overhead `+201..213 MiB` over PyTorch allocated/reserved).
- **Root Cause & Impact:** At `128K`, `packed_q5` requires `7.6933 GiB` PyTorch-allocated (`7.9668 GiB` with `280 MiB` CUDA ctx, or `~7.89 GiB` even with the `+201 MiB` live `meminfo` overhead measured on the RTX 3080 Laptop), which **exceeds the showcased laptop's entire `7.7087 GiB` CUDA-usable VRAM** (`64K` total `7.6100 GiB` also exceeds its `7.5418 GiB` initial-free desktop VRAM; `32K` `7.4316 GiB` fits as-delivered). Yet `hf_model/README.md:112` states that `32K/64K/128K` has not yet been timed on live `8 GiB` GPU silicon *solely* `"due to the pure-Python 0.15 tok/s reference throughput ceiling"`, omitting that `128K` with `184` VRAM experts is a **nominal-`8.00 GiB` oracle** requiring `>= 7.97 GiB` usable VRAM (e.g., headless `8 GiB` card) or offloading ~`8–12` more cold experts via `--vram-experts`.
- **Minimal Fix:** Add one explicit sentence in `hf_model/README.md:112` (and clarify `hf_dataset/README.md:102`): state clearly that the `64K` (`7.6100 GiB`) and `128K` (`7.9668 GiB`) totals are **nominal-`8.00 GiB` analytical oracles** (requiring a GPU exposing `>= 7.97 GiB` usable VRAM — whereas the showcased desktop RTX 3080 Laptop exposes `7.7087 GiB` CUDA-usable / `7.5418 GiB` initial-free, fitting `32K` `7.4316 GiB` as-delivered or longer contexts by lowering `--vram-experts` below `184`).

---

## 5. Non-Blocking `P2` Findings (`9` Consolidated)

1. **`<= 4 MiB scratch` understatement (`siliqwen4_packed_engine.py:1156`, `hf_model/README.md:112`):** Unpacking `<= 2,051` KV tokens is `4.01 MiB` (`2051*2*256*2*2`), and GQA `repeat_interleave(rep=8)` (`k_rep` + `v_rep`) materializes `32.05 MiB` (`33.6 MB`), plus `8 MiB` unpacked indexer blocks at `128K`; reword to `~4 MiB unpacked KV + ~32 MiB GQA expansion`.
2. **`O(T)` pure-Python transient scratch unmodeled by `48 MiB` `STATIC_SCRATCH_BYTES` (`siliqwen4_packed_engine.py:1134-1137,1170-1183,1368-1371`):** `forward_logits` rebuilds `full_cos/full_sin` every step (`~32 MiB` BF16 held + `~96 MiB` FP32 transient at `128K`), and `_run_qsa_layer` holds old + new `k_q/k_sc/v_q/v_sc` simultaneously during `torch.cat` (`+72 MiB` transient at `128K`). Pre-allocating ring buffers / caching RoPE tables (or freeing old cache keys per-tensor before `cat`) is recommended before live `64K/128K` GPU timings.
3. **Boundary & negative-control test coverage (`siliqwen4_packed_engine.py:584,591,1705-1728`):** `--kv-selftest` exercises `4/4` genuine negative controls and dense (`budget=2048`) + sparse (`budget=16`) parity, but does not yet test `BAD_KV_CACHE_MODE`, `BAD_QSA_TOKEN_BUDGET`, `T=2048/2051/2052` crossing the default budget, `T=1/3/4/5` tail boundaries, or `use_cache=False`.
4. **Curated receipt fields absent from generator (`STAGE1_VERDICT.json:62-63,67-87`, `scripts/brev_build_and_eval_b2pro.py:1366-1441`):** `kv_cache_modes` and `gpu_payload_delta_explanation` in `STAGE1_VERDICT.json` (and minor key-name diffs in `brev_build_telemetry.json`) are accurate and verified, but are not emitted directly by `brev_build_and_eval_b2pro.py`.
5. **Quickstart bench command default drift (`hf_model/README.md:163`, `scripts/bench_rtx3080_8gb_nvml.py:83`):** R2 changed `bench_rtx3080_8gb_nvml.py` default `--kv-cache-mode` to `packed_q5`, while the published `rtx3080_8gb_nvml_bench.json` receipt was recorded under `bf16` KV; add `--kv-cache-mode bf16` when reproducing the published receipt's exact determinism SHAs.
6. **`20.4 dB SQNR` NVFP4 claim not staged as a JSON receipt (`hf_model/README.md:112`, `siliqwen4_packed_engine.py:1809`):** Locally verified live via `--kv-selftest` (`k_nvfp4_sqnr_db = 20.439 dB`), though `--kv-selftest` asserts only `k_cos > 0.990` and its JSON output is not archived in `hf_model/`.
7. **`_lookup_ple_mmap` lacks bounds hardening mirroring `_lookup_embed_mmap` (`siliqwen4_packed_engine.py:926-945`):** Unchecked `rid` and `self._mm[r_off : r_off + bpr]` slicing under `skip_preload_verify=True`; add `0 <= rid < self.ple_total_rows` and mmap slice bounds checks.
8. **Unsigned E5M3 code `0xFF` (`siliqwen4_packed_engine.py:140-147`):** Treats byte `255` as finite `122,880.0` rather than a NaN sentinel; pack/unpack are symmetric so round-trip is unaffected, though it differs from OCP NaN-slot conventions.
9. **Published `rtx3080_8gb_nvml_bench.json` `gates` predates R2 (`rtx3080_8gb_nvml_bench.json:18-26`):** Predates the new `host_rss_under_limit` and `det_3x_logits_sha_exact` keys in `gates` (both underlying metrics `vm_hwm_gib = 9.4964` and `determinism_3x.logits_sha256_exact = true` are already recorded in the JSON).
