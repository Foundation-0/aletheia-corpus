# Concurrent Blinded 2-Arch Non-Claude Audit (`SOP-11` / `SOP-11b`): Live `SiliQwen-4-35B-A3B-8GB-B2-Pro`, `siliqwen#5`, & `qwen4-linguistic-tokenpage-ple`

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-b2pro-r1` (`#6459`) per `SOP-11` / `SOP-11b` (`0` Claude `H4` enforced fail-closed, `0` Gemini external auditors, `$0` CPU-only local verification, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/b2pro_live_audit/` deleted + `rmdir`'d post-verdict).
- **Overall Release Wave Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 2 | P2: 13` across the 3-target live wave — **DO NOT** post `[BLINDED PASS]` on `Moissanite-Labs/siliqwen#5` until `P1-1` & `P1-2` are closed!)
  - **R1 Closures (`Moissanite-Labs/siliqwen#5`):** All **5/5** R1 blocking findings (`P0-1`, `P0-2`, `P1-1`, `P1-2`, `P1-3`) are **CLOSED** in `793506b`.
  - **`Moissanite-Labs/siliqwen#5`** (`feat/siliqwen4-bankai-8gb @ 793506b42403bb4836848aed349f2af5f8ea751e`, `14` PR files `+12629/-0`, R1->HEAD `10` files `+3676/-337`): **`NEEDS-FIX`** (shares `P1-1` generator + `P1-2` runtime KV/indexer cache mismatch).
  - **`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`** (live HF model rev `6cea8182f85f58425c33dc30aa61ee532248d55f`, `private=False`, `0` `"v1"` branding): **`CONDITIONAL / NEEDS-DISCLOSURE (P1-2)`** (all telemetry/VRAM/PPL/NL/SHA256 receipts match JSONs verbatim, but `README.md:110` & `STAGE1_VERDICT.json` advertise `32K/64K/128K` in `8 GiB` without disclosing that the shipped `SiliQwen4PackedEngine` stores uncompressed `bfloat16` KV + `bfloat16` `idx_k`).
  - **`ahrazzle/qwen4-linguistic-tokenpage-ple`** (live HF dataset rev `707c8be152454af696418aa23883e5dec2bd5138`, `private=False`): **`NEEDS-FIX (P1-1)`** (`data/real_qwen4_ple_diagnosis.json` & `README.md` verified consistent, but `data/qwen4_slqw4ple_layout.json` & `scripts/build_qwen4_clusters.py` retain obsolete R1 `159.99 MiB` / `139030` budget numbers).

---

## 1. External Cross-Family Auditor Panel (`H4` Zero-Claude Enforced)

| Reviewer CLI | Model | Isolation & Flags | Runtime / Calls | Raw Verdict | Cross-Checked Disposition |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `qwen` | `qwen4-max` | `--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s` | `775.1s`, `rc=0`, `82` tool calls (`17` turns) | `FAIL / NEEDS-FIX` (`0\|2\|12`) | **Verified `P1-A` (`P1-1` below) & `P1-B` (`P1-2` below)** directly against source & live JSON/README; verified `11/12` `P2` items (`P2-11` refined: `56.823B` / `105.84 GiB` includes `1.305B` `mtp_head`+`vit_vision`, packed text-only is `55.518B` / `103.41 GiB`, `2.2696 bpw` uses `55.518B`; `0x400` unknown bit vs `0x100` DisplayClock confirmed). |
| `vibe` | `mistral-large-4-0` | `--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 480 --output json` | `119.2s`, `rc=0`, `34` `read_file` calls (`9` turns) | `PASS` (`0\|0\|1`) | Independently confirmed all 5 R1 closures and independently flagged `hf_dataset/data/qwen4_slqw4ple_layout.json` stale `159.99 MiB` / `139030` metadata (scored `P2` by `vibe`, upgraded to `P1-1` once `qwen` traced the broken generator `scripts/build_qwen4_clusters.py:597-600`). |
| Council Cross-Check | Host deterministic & source inspection | Targeted `<=120L` source reads + `sha256sum` + HF API/HTTPS parity + `verify_slqw4_archive` + `3x -I` + `--parity-selftest` + `--mock-selftest` + `audit-check` + `publish_hf_artifact.sh --dry-run` | Local CPU `$0.00` | — | Confirmed both `P1-1` and `P1-2`, verified `5/5` R1 closures, verified `5.04 MiB` (`131,977`/`137,179` max ctx) vs `5.05 MiB` / `139030`, and added `P2-13` (`run_brev_siliqwen4_build.sh:15,25` stale defaults `g7e.4xlarge` / `SiliQwen-4-8GB`). |

Full verbatim external reviewer critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIQWEN4_B2PRO_LIVE_CRITIQUES.md`.

---

## 2. Independent Deterministic Verification Matrix (`$0` CPU / Offline)

| Target | Check | Result / Digest |
| :--- | :--- | :--- |
| **`siliqwen#5`** | `tests/test_siliqwen4_cpu.py` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`) | **`5/5 OK`** (`3/3` runs) |
| **`siliqwen#5`** | `tests/test_siliqwen_v3_cpu.py` (`3x -I`) | **`4/4 OK`** (`3/3` runs) |
| **`siliqwen#5`** | `siliqwen/siliqwen4_quant_packer.py --cpu-selftest` (`3x -I`) | **Bit-exact** `92f5bfec03f37afeb4a6c511a176642d19055ffd244e87a1faebd00388d96fde` |
| **`siliqwen#5`** | `tests/test_siliqwen4_torch.py` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **`2/2 OK`** (`20.466s`) |
| **`siliqwen#5`** | `siliqwen/siliqwen4_quant_packer.py --torch-selftest` (CPU offline) | **`overall_pass: true`** (`kn_delta_f0=1.518e-18`, `4` SKUs `max_lattice_rt_err=0.0`) |
| **`siliqwen#5`** | `siliqwen/eval_siliqwen4_gates.py --mock-eval` (CPU offline) | **`overall_pass: true`** (`B1/B2/B2-Max PROMOTE`) |
| **`siliqwen#5`** | `siliqwen/siliqwen4_packed_engine.py --parity-selftest` (CPU offline vs `Qwen4ExpForCausalLM`) | **`passed: true`** (`prefill_max_abs_diff=1.639e-07`, `max_decode_diff=9.686e-08`) |
| **`siliqwen#5`** | `scripts/brev_build_and_eval_b2pro.py --mock-selftest` (CPU offline) | **`verdict_overall_pass: true`** (`2.54s`, all 6 phases pass) |
| **`siliqwen#5`** | `scripts/run_brev_siliqwen4_build.sh --dry-run` | **`6/6 PASS`** (`$0.00` spend) |
| **`hf_model`** | `sha256sum -c SHA256SUMS` + live HTTPS/API parity @ `6cea8182f85f` | **`15/15 OK`**, `missing_in_sums=[]`, `extra_in_sums=[]`, `non-LFS mismatches=[]`, `siliqwen4_b2.slqw` `94ee72a8...` (`15,750,568,344 B`) & `lora_k1_recovery.safetensors` `35945eae...` (`240` tensors, `5,570,640` params) |
| **`hf_model`** | `verify_slqw4_archive(siliqwen4_b2.slqw, verdict_path=STAGE1_VERDICT.json)` | **`verified=True`, `verdict_checked=True`** (`1,102` tensors, `gpu_payload=7,379,149,592 B`, `cpu_payload=8,371,055,616 B`, `payload_crc32=1286127283`, `iris_step=0x8dd91682`, `iris_full=0x7960403a`) |
| **`hf_dataset`** | `sha256sum -c SHA256SUMS` + live HTTPS/API parity @ `707c8be15245` + `pyarrow` check | **`9/9 OK`**, `qwen4_linguistic_clusters.parquet` `fafa18c0...` (`248,320 x 14`, `token_id`/`l2_pure_slot`/`l2_plus_bpe_slot` bijections `True`), `build_qwen4_clusters.py` & `diagnose_real_qwen4_ple.py` bit-identical to `siliqwen/scripts/`, `real_qwen4_ple_diagnosis.json` (`f4917298...`) identical to `hf_model` |
| **Both HF Repos** | `publish_hf_artifact.sh --dry-run` | **`PASS` (`2/2`)** (`0` secrets, `0` host paths, `0` internal IDs, `0` `__pycache__`, valid `config.json` & `LICENSE`) |
| **Hygiene Scan** | `aletheia audit-check <file> --safety-scan --include-host-hygiene` | `siliqwen#5` **`14/14 PASS`**, `hf_dataset` text/JSON **`7/7 PASS`**, `hf_model` **`11/13 PASS`** (`0` leaks / `0` safety findings on all `13/13`; verbatim upstream `LICENSE` CRLF & `tokenizer_config.json` strict-JSON check noted per upstream exemption) |

---

## 3. R1 Closure Verification Matrix (`Moissanite-Labs/siliqwen#5 @ 793506b`)

| R1 Item | Status | Verification Evidence (`file:line`) |
| :--- | :--- | :--- |
| **`P0-1`** (`apply_qwen4_posttrain_kn_torch` `305.18 GiB` PLE `cat` OOM) | **CLOSED** | `siliqwen/siliqwen4_quant_packer.py:380-466` streams all `128` shards in two passes (`del sh_f64` each shard, no `torch.cat`); exact `GL(128)^16` inverse (`:430`) and invariance verified (`max_delta_f0=2.72e-15` FP64, `<1e-12` mock Torch). |
| **`P0-2`** (`pack_tensor_torch` `152.59 GiB`/shard `D4_SHIFT256` OOM & untiled E8) | **CLOSED** | `siliqwen/siliqwen4_codecs.py:1592-1879` chunks all codecs at `chunk_groups=32768`; E8 forces FP64 (`:1614-1617`); `write_slqw4_archive` streams via `atomic_write_chunks_safe` (`:2283`); `stream_pack_hf_checkpoint` releases `del state_dict; gc.collect()` (`siliqwen4_quant_packer.py:911-912`); `SiliQwen4PackedEngine` tiles E8 FP64 Voronoi decode (`cg=16384`, `siliqwen4_packed_engine.py:199-214`) and `lm_head` (`8192` rows, `:652-661`). |
| **`P1-1`** (Fail-open `GL(d)^16 -> MXFP8` guard) | **CLOSED** | `PLEOptConfig.__post_init__` (`siliqwen4_quant_packer.py:139-181`) defaults `mxfp8_ple_proj=True` and enforces `PLE_GL_REQUIRES_MXFP8_PROJ` unconditionally; enforced in `select_codec_and_residency` (`:481-549`), `PLEOptHeaderV4` (`siliqwen4_ple_tokgroup.py:138-310`), `eval_siliqwen4_gates.py:351`, and `test_siliqwen4_cpu.py:230-233`. |
| **`P1-2`** (`ple_vocab_per_head` double-div, `lookup_cpu` `cat`, FP32 pre-alloc) | **CLOSED** | `ple_vocab_per_head=10000224` (`siliqwen4_quant_packer.py:861`); `PLENgramEmbedding.lookup_cpu` (`siliqwen4_runtime.py:1701-1729`) uses shard-indexed gathers without `torch.cat`; `SiliQwen4Runtime.from_archive` (`:2158-2181`) builds on `meta` device + `load_state_dict(strict=True, assign=True)`. |
| **`P1-3`** (`SLQW4PLE 159.99 MiB` + `Q5-D4 @ 128K` `> 8 GiB` overflow) | **CLOSED (in code/oracle)** | `siliqwen4_ple_tokgroup.py:86-97` sets `SLQW4PLE_GPU_CACHE_BYTES=30,410,752` (`29.00 MiB`) + `SLQW4PLE_MXFP8_PROJ_DELTA_BYTES=10,813,440` (`10.31 MiB`) = `41,224,192 B` (`39.31 MiB`); `compute_slqw4ple_and_q5_b2_pro_summary` (`:465-502`) verifies `128K` `Q5-D4` = `8,584,644,748 B` (`7.9951 GiB`, `5.04 MiB` free incl. `7,680 B` tail). *(Note: dataset generator & JSON ledger missed this update -> `P1-1` below.)* |

---

## 4. Blocking Findings (`P0 = 0`, `P1 = 2` — Hotfix Required Before `[BLINDED PASS]`)

### `P1-1` — Stale `159.99 MiB` / `139030` Budget Ledger in Live `hf_dataset` (`qwen4_slqw4ple_layout.json`) & `scripts/build_qwen4_clusters.py`
- **Locations:**
  - `$HOME/hf-releases/qwen4-linguistic-tokenpage-ple/data/qwen4_slqw4ple_layout.json:3-4,11-12,73-75` (live rev `707c8be15245`)
  - `$HOME/Projects/siliqwen/scripts/build_qwen4_clusters.py:597-601,677-680` (PR #5 `@ 793506b`, byte-identical to `hf_dataset/scripts/build_qwen4_clusters.py`)
- **Root Cause:** `build_slqw4ple_layout_spec()` still hardcodes the obsolete R1 values `gpu_cent = 16384 * 1056` and `gpu_hot = 256700 * 544` (`gpu_add = 167,759,744 B = 159.99 MiB`, `vram_64k_gib = 7.8291`, `vram_64k_free_mib = 175.0`) and hardcodes `b2_pro_128k_free_mib_q5_d4 = 44.36`, `b2_pro_max_vram_ctx_tokens_q5_d4 = 139030`.
- **Impact:** Directly contradicts `hf_dataset/README.md:102` (`39.31 MiB` cache / `128K` in `8 GiB` VRAM) and `siliqwen/siliqwen4_ple_tokgroup.py:86-97,464-502` (`41,224,192 B = 39.31 MiB`, `vram_64k_gib = 7.7113`, `5.04 MiB` free at `128K`). With `167,759,744 B`, the `128K` `Q5-D4` total overflows `8 GiB` by `+115.6 MiB` (the exact R1 `P1-3` bug), and re-running `build_qwen4_clusters.py` reproduces the stale ledger.
- **Required Fix:** Update `scripts/build_qwen4_clusters.py:597-601,677-680` to `gpu_cent = 8192 * 1056`, `gpu_hot = 40000 * 544` (`gpu_add = 41,224,192 B = 39.31 MiB`, `vram_64k_gib = 7.7113`, `vram_64k_free_mib = 295.68`), tail-inclusive `128K` values (`5.04` MiB free with `39.31 MiB` cache / `34.04` MiB without cache or `44.36` MiB without cache & MXFP8 delta; `max_vram_ctx_tokens = 131977` with cache+tail or `137179` without cache+with tail), regenerate `data/qwen4_slqw4ple_layout.json`, refresh `SHA256SUMS`, and push to `ahrazzle/qwen4-linguistic-tokenpage-ple` + `siliqwen#5`.

### `P1-2` — `SiliQwen4PackedEngine` Stores Dequantized `bfloat16` KV & Indexer Keys (`23,040 B/tok`), Contradicting Published `32K/64K/128K` `8 GiB` Context Envelope
- **Locations:**
  - `$HOME/Projects/siliqwen/siliqwen/siliqwen4_packed_engine.py:881-887,905-918` (`_run_qsa_layer`)
  - `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/README.md:110` (`Context-Length Memory Budget`), `STAGE1_VERDICT.json:21-23,41-50`
- **Root Cause:** Even with `nvfp4_kv=True`, `SiliQwen4PackedEngine._run_qsa_layer:906-907` immediately dequantizes KV back to `self.compute_dtype` (`torch.bfloat16`) via `quantize_dequant_nvfp4_kv_torch(k).to(self.compute_dtype)` and stores full `BF16` `cache["k"]` / `cache["v"]` (`10 * 2 * 2 * 256 * 2 = 20,480 B/tok`) alongside uncompressed `BF16` `cache["idx_k"]` (`10 * 128 * 2 = 2,560 B/tok`) = **`23,040 B/tok`** (vs. `7,040 B/tok` `FP8` or `5,845 B/tok` `Q5-D4` budgeted).
- **Impact:** At `64K` (`65,536` tokens), `SiliQwen4PackedEngine` allocates `1.4063 GiB` for KV+`idx_k` alone on top of `6.8828 GiB` loaded weights (`8.2891 GiB > 8 GiB`, guaranteed OOM before activations/CUDA context); even at `32K` (`0.7031 GiB` KV + `6.8828 GiB` weights + `~0.273 GiB` scratch = `~7.86 GiB`), it exceeds the `7.7087 GiB` RTX 3080 CUDA-usable limit and `7.80 GiB` gate. Live RTX 3080 / Blackwell runs only evaluated `29..48`-token prompts (`0` long-context measurements).
- **Required Fix (either Option A or Option B):**
  - *Option A (Code implementation):* Store packed `uint8` NVFP4 (`4-bit + FP8 scale`) KV cache and packed `FP8` / `Q5-D4` `idx_k` in `SiliQwen4PackedEngine._run_qsa_layer` (dequantizing active blocks during attention), and add a long-context VRAM check; OR
  - *Option B (Immediate Law-4 disclosure if packed KV is Stage 2):* Explicitly state in `hf_model/README.md:110`, `STAGE1_VERDICT.json`, and `siliqwen#5` PR text that the `32K/64K/128K` `8 GiB` figures are **analytical target budgets for packed NVFP4 + Q5-D4 KV kernels**, whereas the current pure-PyTorch reference `SiliQwen4PackedEngine` stores dequantized `BF16` KV + `idx_k` (`23,040 B/tok`, `<= ~20K` context on `7.71 GiB` usable VRAM, verified live on `29..48`-token prompts).

---

## 5. Non-Blocking `P2` Findings (`13` Total)

1. **`+5.05` vs `5.04` MiB / `139030` vs `139029` (`hf_model/README.md:110`, `hf_dataset/README.md:102`, `siliqwen4_ple_tokgroup.py:466-493`):** Oracle `vram_128k_q5_d4_free_mib` is `"5.04"` MiB (includes `QSA_Q5_ROLLING_TAIL_BYTES = 7680` and `39.31 MiB` cache; exact max context is `131,977` tokens with cache+tail, `137,179` without cache+with tail). READMEs say `+5.05 MiB`; align to the tail-inclusive oracle (`5.04 MiB`).
2. **Stale module docstring (`siliqwen/siliqwen4_ple_tokgroup.py:11-13`):** Still reads `159.99 MiB GPU cache ... +44.36 MiB free`; update to `39.31 MiB` / `+5.04 MiB`.
3. **Stale KN memory comment (`siliqwen/siliqwen4_quant_packer.py:364`):** Says `"0.6 GiB peak"` while Pass-2 materializes one full `1,250,028 x 128` FP64 shard (`1.192 GiB` + intermediates `~2.4-2.7 GiB`, well within `128 GiB` host RAM); update comment or add `<=65,536`-row inner chunking.
4. **Untiled reference `unpack_tensor_torch` E8 (`siliqwen/siliqwen4_codecs.py:2009-2023`):** Decodes full-tensor FP64 at once (whereas `SiliQwen4PackedEngine` tiles at `cg=16384`); tile `unpack_tensor_torch` for memory safety.
5. **Discarded `dq_out` allocation (`siliqwen/siliqwen4_quant_packer.py:608`):** `pack_state_dict_to_slqw4` calls `pack_tensor_torch(tensor, codec_id)` with default `return_dq=True` and immediately discards `_`; pass `return_dq=False`.
6. **`_lookup_embed_mmap` token bounds (`siliqwen/siliqwen4_packed_engine.py:674-689`):** Does not validate `0 <= tid < vocab_size` before indexing `self._mm[r_off : r_off + bpr]`; add range guard.
7. **`_load_lora_sidecar` shape/finiteness check (`siliqwen/siliqwen4_packed_engine.py:631-642`):** Validates `lora_A`/`lora_B`/`lora_scale` without shape, rank, or `torch.isfinite` checks; add fail-closed validation.
8. **UE8M0 `0xFF` (`2^128 = inf`) in `FastCodecDequant` (`siliqwen/siliqwen4_packed_engine.py:120-121`):** `torch.pow(2.0, torch.arange(256) - 127.0)` emits `+inf` at byte `255` instead of `NaN`/reject (packer clamps `e <= 127` / byte `<= 254` in `mxfp8.py:119`, so live weights are unaffected).
9. **Bench gates (`scripts/bench_rtx3080_8gb_nvml.py:185,207-215`):** `det_3x_logits_sha_exact` and `host_rss` are logged but excluded from `gates`/`overall_pass`; promote `det_3x_logits_sha_exact` into `gates`.
10. **Held-out test split used for PLE gate & LoRA keep (`scripts/brev_build_and_eval_b2pro.py:1013-1018,1185-1199`):** `eval_chunks[:4]` gates the `2.125 -> 4.125 bpw` PLE upgrade (did not trigger: `+0.00564 <= 0.025`), and `b2_lora_eval["nll"] < b2_zeroshot_eval["nll"]` on `eval_chunks` gates `kept` (`15.52 -> 10.70`); move selection gates onto `cal_chunks` or explicitly document.
11. **Model card framing polish (`hf_model/README.md:41,60,89,132,138`):**
    - `"56.8B total text parameters"` / `"105.84 GiB"` includes `1.305B` (`mtp_head` + `vit_vision` excluded from `.slqw`); text-only packed param count is `55.518B` (`103.41 GiB` BF16, `7.05x` text-only vs `7.22x` full baseline; `2.2696 bpw` is computed over `55.518B`).
    - `"display-clock bit 0x400"` mislabels bit `10` (`0x400`, which is outside standard bits `0..8` `0x1FF` where `DisplayClockSetting` is `0x100`; `0x448 = 0x008 | 0x040 | 0x400`, whereas receipt table also writes `SwPowerCap | SwThermalSlowdown`).
    - `README.md:138` states `telemetry_complete = false` without noting that triggered `rtx3080_8gb_nvml_bench.json` `overall_pass = false`.
    - `"forward invariance max delta 2.72e-15"` (`:45`) is the FP64 `GL(128)^16` probe; end-to-end BF16 `kn_invariance.bf16_max_delta_f0 = 4.4375` is in `brev_build_telemetry.json:56`.
12. **`STAGE1_VERDICT.json` metadata nits (`STAGE1_VERDICT.json:24,35,61,99`):** `full_35b_budget.routed_codec` says `"d4_4d4_h64"` while actual `routed_moe_codec` is `"d4_shift256_h64"` (same `2.125 bpw`), and `gpu_weights_bytes = 7,379,149,452` differs by `140 B` from `gpu_payload_bytes = 7,379,149,592`.
13. **Stale cloud launcher defaults (`scripts/run_brev_siliqwen4_build.sh:15,25,37,45`):** Default `INSTANCE_TYPE="g7e.4xlarge"` and `RELEASE_DIR="$HOME/hf-releases/SiliQwen-4-8GB"` predate the Brev `RTXPro6000` (`siliqwen4-b2pro`) & `SiliQwen-4-35B-A3B-8GB-B2-Pro` live build script (`scripts/brev_build_and_eval_b2pro.py`).
