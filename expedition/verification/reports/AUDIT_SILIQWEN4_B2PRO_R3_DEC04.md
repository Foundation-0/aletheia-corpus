# Final R3 Delta Blinded 2-Arch Non-Claude Audit (`SOP-11` / `SOP-11b`): `SiliQwen-4-35B-A3B-8GB-B2-Pro`, `siliqwen#5`, & `qwen4-linguistic-tokenpage-ple`

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-b2pro-r3` (`#6487`) per `SOP-11` / `SOP-11b` / `SOP-13` / `SOP-20` (**`H4` STRICT ZERO CLAUDE**, `0` Gemini external auditors, `$0.00` CPU-only local verification, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/siliqwen4_b2pro_r3_audit/` deleted + `rmdir`'d post-verdict `SNAP_GONE=1`).
- **Final R3 Delta Verdict:** **`PASS` (`[BLINDED PASS]` STAMPED LIVE)** (`P0: 0 | P1: 0 | P2: 3` consolidated across the 3-target live wave; `1` editorial `P2` typo in dataset card already resolved during `[BLINDED PASS]` badge update).
  - **R2 Blocking & Hardening Closures (`6b1eea66 -> ed278771`):** **ALL CLOSED (`2/2` `P1` + `9/9` `P2`)** — R2 `P1-1` (`110.02 MiB` = `62.02 MiB` recurrent + `48.00 MiB` static scratch = `115,359,744 B`, `0` stale `190 MiB`/`190.02`), R2 `P1-2` (nominal `8.00 GiB` headless oracle `184/256` vs tested RTX 3080 Laptop `7.7087 GiB` CUDA-usable / `7.5418 GiB` initial-free with exact `--vram-experts` `184/168/160` byte tables and end-to-end `vram_experts_override` + cold-expert mmap fallback wiring), and all `9/9` R2 `P2` items verified closed across code, tests, receipts, and both HF cards.
- **Audited Targets & Live `[BLINDED PASS]` Stamp Revisions:**
  1. **GitHub PR `Moissanite-Labs/siliqwen#5`** (`feat/siliqwen4-bankai-8gb`, `OPEN`, `git merge-tree` clean vs `origin/main`):
     - Audited & final HEAD: `ed278771520fe1cca361b12ebe41bbaf1a6ac7c5` (`3`-file diff vs `6b1eea66`: `+384/-62`; note `hf_model/README.md` is staged exclusively under `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/` and is not tracked in `Moissanite-Labs/siliqwen`, so PR HEAD remains unchanged at the exact audited commit).
     - `[BLINDED PASS]` PR Comment: `https://github.com/Moissanite-Labs/siliqwen/pull/5#issuecomment-7433469850` (`0` internal IDs, `0` host paths, `aletheia audit-check PASS`).
     - PR Title upgraded: `[PRE-AUDIT / LIVE-PREVIEW]` → **`[BLINDED PASS]`**.
  2. **Live HF Model `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`** (`private=False`, `has_config=True`, `trackDownloads=True`, `0` `"v1"` model branding, `0` internal IDs):
     - Audited @ `d6649d93e0997c3448bc3f144e9adfcd47e1a653` (`17/17` live raw/LFS parity `OK`).
     - Stamped **`[BLINDED PASS]`** (`README.md` + `SHA256SUMS` only, `0` `.slqw` re-upload) @ **`f5faf40bfd529c54dfff41180527e850b4571cca`** (`17/17` live raw/LFS parity `OK`, `trackDownloads=True`).
  3. **Live HF Dataset `ahrazzle/qwen4-linguistic-tokenpage-ple`** (`private=False`, `0` internal IDs):
     - Audited @ `716e9ce24202cc739083a2560aeeb1fe599d20f0` (`10/10` live raw/LFS parity `OK`).
     - Stamped **`[BLINDED PASS]`** (`README.md` + `SHA256SUMS` only, also closing `P2-1` line-102 parenthetical typo) @ **`3c953ffe27443c806fca0d8992481179a2c3160d`** (`10/10` live raw/LFS parity `OK`).

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` | `qwen4-max` | `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`) | `645.2s`, `rc=0`, `17` turns, `53` tool calls (`36` `read_file`, `12` `grep_search`, `5` `glob`) | **`PASS`** (`0\|0\|3`) | Confirmed all `11/11` R2 closures (`P1-1`, `P1-2`, `P2-1..9`) and independently recomputed every `184/168/160` byte budget to 4 decimals. Surfaced `3` legitimate non-blocking `P2`s (`P2-1` dataset card L102 typo, `P2-2` pure-Python `128K` sparse-QSA decode peak `~64 MiB` vs `48 MiB` `STATIC_SCRATCH_BYTES`, `P2-3` unclamped `--vram-experts` echo in `bench_rtx3080_8gb_nvml.py:236`); all 3 verified against source (`0` blocking). |
| `vibe` | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`) | `56.9s`, `rc=0`, `5` assistant turns, `22` `file_system.read_file` calls (`0` bash/write) | **`PASS`** (`0\|0\|0`) | Independently recomputed `110.02 MiB` recurrent+scratch, `33,423,360 B/expert`, and all `184/168/160` `32K/64K/128K` alloc/ctx/LoRA budgets; confirmed `11/11` R2 closures, E5M3 `0xFF` sentinel safety, `_lookup_ple_mmap` bounds, position-only RoPE, and `use_cache=False` non-mutation with zero regressions. |
| Council Cross-Check | Host deterministic & targeted source inspection | Locked RO snapshot (`chmod -R a-w`), exact integer arithmetic check, `sha256sum -c`, live HF API/raw/LFS parity (`17/17` & `10/10`), `verify_slqw4_archive`, `3x -I` (`5` scripts + `2` unit suites), CPU Torch tests, `--parity-selftest`, `--kv-selftest` exact receipt equality, `--mock-selftest`, `build.sh --dry-run`, `publish_hf_artifact.sh --dry-run 2/2`, `aletheia audit-check` | Local CPU `$0.00` | **`PASS`** (`0\|0\|3`) | Verified `100%` of deterministic checks green, verified all 3 `qwen4-max` `P2`s are real and strictly non-blocking (`P2-1` fixed during badge stamp), verified `vram_experts_override` cold-expert mmap fallback (`_fetch_expert_weights:1372-1390`), and executed `SOP-11b` `[BLINDED PASS]` live stamps. |

Full verbatim external reviewer critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIQWEN4_B2PRO_R3_CRITIQUES.md` (`aletheia audit-check PASS`).

---

## 2. Independent Deterministic Verification Matrix (`$0.00` CPU / Offline)

| Target | Check | Result / Digest |
| :--- | :--- | :--- |
| **`siliqwen#5`** | `tests/test_siliqwen4_cpu.py` & `tests/test_siliqwen_v3_cpu.py` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **`5/5 OK`** & **`4/4 OK`** (`3/3` runs) |
| **`siliqwen#5`** | `siliqwen/siliqwen4_quant_packer.py --cpu-selftest` (`3x -I`) | **Bit-exact** `92f5bfec03f37afeb4a6c511a176642d19055ffd244e87a1faebd00388d96fde` |
| **`siliqwen#5`** | `scripts/build_qwen4_clusters.py --self-test` (`3x -I`) | **Bit-exact** `1831c9cfb0dc2f1a522986aee7ef80a6ed3cd127814714659cb245ab50b87a27` |
| **`siliqwen#5`** | `siliqwen/eval_siliqwen4_gates.py --cpu-selftest` (`3x -I`) | **Bit-exact** `6a6fc5da56f3d11722ceeed2beb7b91a11f716d07b879b080092c41a7786c902` |
| **`siliqwen#5`** | `scripts/diagnose_real_qwen4_ple.py --mock-selftest` (`3x -I` venv) | **Bit-exact** `cc8615dc58ed4331745fa3791967c5257847ee3858d7b3727ee33dbed4fe1a85` |
| **`siliqwen#5`** | `siliqwen/siliqwen4_packed_engine.py --kv-selftest` (`3x -I` venv) | **Bit-exact** `b8e15fd02c6be0d405f3b4220da69259ed93f96a7c8eef9fab3cf532b76f14ba` (`kv_selftest_exact_eq_staged: True`) |
| **`siliqwen#5`** | `tests/test_siliqwen4_torch.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **`3/3 OK`** (`20.170s`, asserting `110.02 MiB`, `>=20 dB` SQNR, `184/168/160` profiles, `3/3` boundaries, `9/9` neg controls) |
| **`siliqwen#5`** | `siliqwen/siliqwen4_packed_engine.py --parity-selftest` (CPU offline) | **`passed: true`** (`prefill_max_abs_diff=1.639e-07`, `max_decode_diff=9.686e-08`) |
| **`siliqwen#5`** | `siliqwen/siliqwen4_quant_packer.py --torch-selftest` (CPU offline) | **`overall_pass: true`** (`kn_delta_f0=1.518e-18`) |
| **`siliqwen#5`** | `siliqwen/eval_siliqwen4_gates.py --mock-eval` (CPU offline) | **`overall_pass: true`** |
| **`siliqwen#5`** | `scripts/brev_build_and_eval_b2pro.py --mock-selftest` (CPU offline) | **`verdict_overall_pass: true`** (`1.83s`) |
| **`siliqwen#5`** | `scripts/run_brev_siliqwen4_build.sh --dry-run` + `git merge-tree` | **`7/7 PASS`** (`$0.00`), `MERGE_TREE_CLEAN=1`, `pycache=0` |
| **`hf_model`** | `verify_slqw4_archive(siliqwen4_b2.slqw, verdict_path=STAGE1_VERDICT.json)` | **`verified=True`, `verdict_checked=True`** (`gpu_payload=7,379,149,592 B`, `cpu_payload=8,371,055,616 B`, `payload_crc32=1286127283`) |
| **`hf_model`** | Pre- & Post-Stamp `sha256sum -c SHA256SUMS` + live HF API/raw/LFS parity | **`16/16 OK`**, **`17/17` live parity** (`d6649d93` pre-stamp & `f5faf40b` post-stamp, `trackDownloads=True`, `has_blinded_pass=True`, `has_pre_audit=False`) |
| **`hf_dataset`** | Pre- & Post-Stamp `sha256sum -c SHA256SUMS` + live HF API/raw/LFS parity | **`9/9 OK`**, **`10/10` live parity** (`716e9ce2` pre-stamp & `3c953ffe` post-stamp, `has_blinded_pass=True`, `has_pre_audit=False`) |
| **Both HF Repos** | `publish_hf_artifact.sh --dry-run` (pre- and post-stamp) | **`PASS` (`2/2`)** (`0` secrets, `0` host paths, `0` internal IDs, `0` `__pycache__`, `0` `"v1"` model branding) |
| **Hygiene Scan** | `aletheia audit-check <file> --safety-scan --include-host-hygiene` | **`PASS`** across all `9` R3 changed files, `4` post-stamp HF `README.md`/`SHA256SUMS`, `pr5_comment.md`, critiques, and this report |

---

## 3. R2 Closure Verification Matrix (`6b1eea66 -> ed278771` + HF `d6649d93` / `716e9ce2`)

| Prior R2 Item | Status | Verification Evidence (`file:line`) |
| :--- | :--- | :--- |
| **R2 `P1-1`** (`190 MiB` vs `110.02 MiB` recurrent/scratch) | **CLOSED** | `siliqwen4_codecs.py:206,210` (`65,028,096 + 50,331,648 = 115,359,744 B = 110.02 MiB`), `siliqwen4_packed_engine.py:1694-1704`, `test_siliqwen4_torch.py:67`, `STAGE1_VERDICT.json:82`, `kv_selftest_receipt.json:78-80`, `hf_model/README.md:112`, `hf_dataset/README.md:106`; `0` hits for `190 MiB`/`190.02`. |
| **R2 `P1-2`** (Nominal `8.00 GiB` oracle vs laptop `7.7087 / 7.5418 GiB` VRAM) | **CLOSED** | Exact `--vram-experts` profiles (`33,423,360 B = 31.875 MiB/expert`): `184/256` (`7.1582/7.4316`, `7.3366/7.6100`, `7.6933/7.9668`, `7.9772` w/ LoRA — nominal `8.00 GiB` oracle), `168/256` (`7.4791 GiB <= 7.50 GiB` at `128K` w/ LoRA), `160/256` (`7.2301 GiB <= 7.25 GiB` at `128K` w/ LoRA) verified identically in `kv_selftest_receipt.json`, `hf_model/README.md:113-121`, `hf_dataset/README.md:104-112`, and host arithmetic; `vram_experts_override` + cold mmap fallback verified in `siliqwen4_packed_engine.py:577,640-646,774-776,1372-1390` and `bench_rtx3080_8gb_nvml.py:82,121`. |
| **R2 `P2-1`** (`<= 4 MiB` scratch understatement) | **CLOSED** | Updated to `~4.01 MiB unpacked KV + ~32.05 MiB GQA expansion + ~8 MiB unpacked indexer blocks at 128K` (`siliqwen4_packed_engine.py:1212`, `hf_model/README.md:112`). |
| **R2 `P2-2`** (`O(T)` RoPE & simultaneous KV `torch.cat` transient) | **CLOSED** | Added chunked 4096-pos position-only `_compute_rope_cos_sin` (`:1080-1099`, `forward_logits:1445-1447`) and sequential per-tensor `cache.pop()` + `torch.cat` + `del prev_t` in both `packed_q5` (`:1185-1199`) and `bf16` (`:1272-1297`), cutting `128K` cat transient `72 -> 32 MiB`. |
| **R2 `P2-3`** (Boundary & negative-control test coverage) | **CLOSED** | Added `BAD_KV_CACHE_MODE`, `BAD_QSA_TOKEN_BUDGET`, `T=1/3/4/5` tail transitions, `T=2048/2051/2052` budget crossing, and `use_cache=False` non-mutation checks (`siliqwen4_packed_engine.py:1888-2034`, `test_siliqwen4_torch.py:80-87`; `3/3` boundaries + `9/9` neg controls in `kv_selftest_receipt.json`). |
| **R2 `P2-4`** (Generator parity with `STAGE1_VERDICT.json`) | **CLOSED** | `scripts/brev_build_and_eval_b2pro.py:1359-1507` now emits `kv_cache_modes`, `gpu_payload_vs_analytical_delta_bytes`, `gpu_payload_delta_explanation`, `bf16_max_delta_f0`/`bf16_mean_delta_f0`, and `archive.effective_bpw`. |
| **R2 `P2-5`** (Quickstart bench command default drift) | **CLOSED** | `hf_model/README.md:170-178` passes `--kv-cache-mode bf16 --max-new-tokens 6` to reproduce `rtx3080_8gb_nvml_bench.json` SHAs alongside `--vram-experts 160` guidance for `packed_q5`. |
| **R2 `P2-6`** (`20.4 dB` NVFP4 SQNR receipt & assertion) | **CLOSED** | Enforced `k_sqnr_db >= 20.0`, `v_sqnr_db >= 20.0`, `ik_sqnr_db >= 9.5` in `--kv-selftest` (`:2055-2058`) and staged exact `kv_selftest_receipt.json` (`20.439 / 20.437 / 9.982 dB`) in `hf_model/` + `SHA256SUMS`. |
| **R2 `P2-7`** (`_lookup_ple_mmap` bounds hardening) | **CLOSED** | Fail-closed `PLE_ROW_OOB` and `PLE_MMAP_OOB` checks on both branches (`siliqwen4_packed_engine.py:940-970`) + genuine negative controls (`:1939-1957`). |
| **R2 `P2-8`** (Unsigned E5M3 byte `0xFF` NaN sentinel) | **CLOSED** | Reserved `0xFF` (`255`) as NaN (`u_e5m3_finite_lut_f32[:255]`, pack clamp to `254` so `0xFF` is never emitted, fail-closed `NVFP4_E5M3_NAN_SCALE` trap in `unpack_nvfp4_kv`, `:142-196`) + negative control (`:1888-1894`). |
| **R2 `P2-9`** (Published `rtx3080_8gb_nvml_bench.json` 7-gate provenance) | **CLOSED** | Preserved verbatim `rtx3080_8gb_nvml_bench.json` provenance and explicitly disclosed its 7-gate schema vs updated 9-gate `bench_rtx3080_8gb_nvml.py` in `hf_model/README.md:149` & `STAGE1_VERDICT.json:73`. |

---

## 4. Consolidated Findings (`P0 = 0`, `P1 = 0`, `P2 = 3` Non-Blocking)

- **`P0`:** None.
- **`P1`:** None.
- **`P2` (`3` non-blocking items):**
  1. **`P2-1` — Dataset card line-102 parenthetical typo (`hf_dataset/README.md:102`, RESOLVED in `3c953ffe`):** Line 102 originally read `` `110.02 MiB` = `62.02 MiB` recurrent + `48.00 MiB` static scratch + `280.00 MiB` CUDA ctx `` (RHS = `390.02 MiB`, whereas line 106 four lines below was already accurate). Corrected to `, plus 280.00 MiB CUDA ctx` during the `[BLINDED PASS]` badge update (`3c953ffe27443c806fca0d8992481179a2c3160d`).
  2. **`P2-2` — Pure-Python `128K` sparse-QSA decode transient peak (`siliqwen4_codecs.py:206`, `siliqwen4_packed_engine.py:1215-1240`):** While gather scratch (`4.01 + 32.05 + 8.00 = 44.06 MiB`) and sequential pop-and-cat (`~32 MiB`) fit inside `STATIC_SCRATCH_BYTES = 48 MiB`, unchunked FP32 `qwen4_rms_norm` temporaries (`~48 MiB`) over `32,768` indexer blocks alongside `blk_k_all` (`8 MiB`) and `blk_cos_all`/`blk_sin_all` (`8 MiB`) transiently peak near `~64 MiB` (`+16 MiB`). All published laptop fit conclusions still hold (`168@128K+LoRA` margin to `7.50 GiB` is `21.39 MiB > 16 MiB`), and live `128K` execution is honestly disclosed as pending fused CUDA static ring buffers. Chunking indexer RMS-norm/scoring is recommended before live `128K` pure-Python runs.
  3. **`P2-3` — Unclamped `--vram-experts` echo in bench receipt (`scripts/bench_rtx3080_8gb_nvml.py:236`):** Logs raw `int(args.vram_experts ...)` instead of post-clamp `eng.vram_experts` (`[0, 256]`), so out-of-range CLI inputs (e.g. `--vram-experts 300`) would misreport loaded experts in JSON telemetry; valid/default inputs are unaffected.
