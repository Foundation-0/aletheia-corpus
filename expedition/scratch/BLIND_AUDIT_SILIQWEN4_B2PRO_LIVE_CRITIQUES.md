# Blinded External Reviewer Verbatim Critiques — `SiliQwen-4-35B-A3B-8GB-B2-Pro` & `siliqwen#5`

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-b2pro-r1` (`#6459`, `SOP-11` / `SOP-11b`, `0` Claude `H4`, `0` Gemini external auditors)

---

## 1. Reviewer 1 — `qwen` (`qwen4-max`)

- **Invocation:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`rc=0`, `elapsed=775.1s`, `82` tool calls, `{'num_turns': 17, 'duration_ms': 774295}`)

# Independent Blinded Technical & Release Verification Audit — Verdict

## Overall Verdict: **FAIL / NEEDS-FIX**
`P0 = 0`, `P1 = 2`, `P2 = 12`. All five R1 closures are **CLOSED** in code; the failure is driven by a stale published budget ledger (`hf_dataset`) and a published 8 GiB context envelope that the shipped reference engine does not implement (`siliqwen#5`). `hf_model` metrics are fully receipt-consistent (P2 polish only).

---

## Per-Target Status

### `siliqwen#5`: **FAIL** (R1 closures CLOSED; 2 new-code P1)
**R1 closure verification:**
- **P0-1 — CLOSED.** `apply_qwen4_posttrain_kn_torch` streams all 128 shards in two passes with no `torch.cat`: Pass-1 Gram accumulation `siliqwen4_quant_packer.py:388-410` (`sh_f64 = state_dict[sk].to(cpu,float64)` … `del sh_f64`), Pass-2 in-place fold `:447-468` restoring `orig_dt/orig_dev`. Exact `GL(128)^16` inverse `m_inv = h_orth.t() @ vh_m.t() @ ((1/sv_c).unsqueeze(1)*u_m.t())` `:432`, fold `w_k[:,c0:c1] = wk_h @ m_inv.t()` `:441`; mock `kn_delta_f0 < 1e-12` (`tests/test_siliqwen4_torch.py:31`). *Caveat (P2):* chunk granularity is per-shard (1,250,028 rows ≈ 1.19 GiB FP64), not `≤65536` rows; comment `:372` "0.6 GiB peak" understates the real ~2.7 GiB Pass-2 peak. No OOM on the 128 GiB host; R1's 152 GiB cat eliminated.
- **P0-2 — CLOSED.** `pack_tensor_torch` chunks every codec at `chunk_groups=32768` (`siliqwen4_codecs.py:1592`, loop `:1655`), E8 forced FP64 `:1614-1617`; `write_slqw4_archive` streams via `atomic_write_chunks_safe` `:2283` (no `b"".join`); `stream_pack_hf_checkpoint` releases `del state_dict; gc.collect()` `siliqwen4_quant_packer.py:911-912`. Tiled E8 FP64 Voronoi **decode** lives in the engine `siliqwen4_packed_engine.py:194-213` (`cg=16384`). *Caveat (P2):* reference `unpack_tensor_torch` E8 branch is untiled; `return_dq=True` default allocates a discarded full FP32 dequant per tensor.
- **P1-1 — CLOSED.** `PLEOptConfig` default `mxfp8_ple_proj=True` + `PLE_GL_REQUIRES_MXFP8_PROJ` guard `siliqwen4_quant_packer.py:139-181`; `select_codec_and_residency` MXFP8 for `ple_overhead_mat` `:481-549`; `PLEOptHeaderV4` GL→MXFP8 guard `siliqwen4_ple_tokgroup.py:138-310`; `run_mock_torch_gate_eval` passes `mxfp8_ple_proj=True`.
- **P1-2 — CLOSED.** `ple_vocab_per_head=10000224` `siliqwen4_quant_packer.py:861`; `PLENgramEmbedding.lookup_cpu` shard-indexed (`sh_i = flat_g // rows_per_shard`, per-unique-shard gather, no cat) `siliqwen4_runtime.py:1701-1729`; `from_archive` meta-device build + `load_state_dict(strict=True, assign=True)` `:2158-2181` (no dense FP32 pre-allocation).
- **P1-3 — CLOSED (math).** `SLQW4PLE_GPU_CACHE_BYTES=30,410,752` (29.00 MiB ≤ 40) + MXFP8 delta `10,813,440` = `41,224,192` (39.31 MiB) `siliqwen4_ple_tokgroup.py:88-101`; `vram_128k_q5_d4 = 8,584,644,748 ≤ 8 GiB`, `fits_8gib_128k_q5_d4=True` `:423-502`. Oracle free = **"5.04" MiB** (see P2-1).

**New code check:** `SiliQwen4PackedEngine` tiled 8192-row `lm_head` `:650-662`, E8/D4/MXFP8 decode parity via shared FP64 LUTs/H64, 184/72 hot/cold `:961-980`, K=1 LoRA `:631-643`, mmap/fd `close()`/`__del__` verified, `verify_slqw4_archive` bounds/CRC/SHA/IRIS fail-closed `siliqwen4_codecs.py:2293-2456`. `brev_build_and_eval_b2pro.py` validation(16,384)/test(8,192) disjoint, honest `kn_invariance`/`routed_moe_codec_ab`/`b2_*_eval`/`packed_engine_brev_eval`. `bench_rtx3080_8gb_nvml.py` preload-verify, 3× determinism, 100 Hz NVML, fail-closed `telemetry_complete`/`overall_pass` on unknown bit `0x400` (`siliqwen4_runtime.py:722-731`, `known_mask_bits=0x1FF`), energy disclaimer, zero host paths, `str(torch.__version__)`, zero bare asserts. **P1-B below.**

### `hf_model`: **PASS** (P2 polish only)
No `"v1"` model branding in title/card/YAML; `library_name: custom-cuda`, `license: apache-2.0`, `base_model: [Qwen/Qwen4-35B-A3B]` ✓; root `config.json` (`language_model_only:true`, vision retained) ✓; full Apache-2.0 `LICENSE`/`NOTICE`/`NOTICE_UPSTREAM_LICENSE.txt` ✓; `SHA256SUMS` covers all 15 repo files ✓. **Every measured metric matches receipts exactly:** archive `15,750,568,344 B`/sha `94ee72a8…`/crc `1286127283`/IRIS `0x8dd91682`/`0x7960403a`; PPL `10.3388→15.5209→10.7002`, ΔNLL `+0.4063/+0.0344`, KL `0.6801/0.3617`; VRAM `6.8828/7.1561/7.1875 GiB`, RSS `8.12/6.92/9.50`, `0 B` teardown; NVML `0x448`/`unknown_throttle_bits=1024`/`telemetry_complete=false`/`overall_pass=false` + `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + exact disclaimer + `0.15 tok/s` pure-Python caveat ✓; diagnosis sha `f4917298…` identical across repos ✓; 0 host paths/secrets/internal IDs ✓.

### `hf_dataset`: **FAIL** (1 P1)
Cluster summary, diagnosis, Parquet receipt, anatomy/coherence/codec-ladder tables all cross-check exactly (vocab `248,320`, clusters `82,758`/`35,068`, Arabic `7,836/6,639→4,598` = `1.704x/1.444x`, dotless `22.80%`, `min_eta_half 0.6252`, `mean_eff_rank 92.79`, ladder `3.321/6.696/9.240/9.916/10.007/19.37/21.422 dB`). **But the published `qwen4_slqw4ple_layout.json` budget ledger is stale and contradicts the README + HEAD constants (P1-A).**

---

## Findings

### P0 — none.

### P1-A — Stale SLQW4PLE GPU-cache ledger in published dataset (and its generator)
- **Where:** `snap/hf_dataset/data/qwen4_slqw4ple_layout.json:3-4,11-12`; root cause `snap/siliqwen/scripts/build_qwen4_clusters.py:597-600` (== `hf_dataset/scripts/`).
- **Quote:** JSON `"gpu_hot_cache_plus_mxfp8_proj_bytes": 167759744`, `"…_mib": 159.99`, `"vram_64k_gib": 7.8291`, `"vram_64k_free_mib": 175.0`. Script: `gpu_cent = 16384 * 1056`, `gpu_hot = 256700 * 544`.
- **Impact:** HEAD design is `8192` centroids + `40000` hot rows = `30,410,752 B` cache, `39.31 MiB` total (`siliqwen4_ple_tokgroup.py:88-101`), and both READMEs advertise `39.31 MiB`. The shipped "exact integer … B2 Pro 8 GiB budget ledger" instead encodes the obsolete `159.99 MiB` cache; with that value 128K Q5-D4 totals `8,711,180,300 B > 8 GiB`, contradicting the release's own 128K claim. Regenerating from the shipped script reproduces the inconsistency.
- **Fix:** set `gpu_cent = 8192*1056`, `gpu_hot = 40000*544` (or import `SLQW4PLE_GPU_CACHE_BYTES`/`SLQW4PLE_MXFP8_PROJ_DELTA_BYTES`), recompute `vram_64k_*`, regenerate `qwen4_slqw4ple_layout.json`, refresh `SHA256SUMS`.

### P1-B — Published 8 GiB context envelope not implemented by the shipped engine
- **Where:** `snap/siliqwen/siliqwen/siliqwen4_packed_engine.py:906-918` (main KV) + indexer-key cache; claim in `snap/hf_model/README.md` "Context-Length Memory Budget" and `hf_dataset/README.md` §3 QSA row.
- **Quote:** `k_store = quantize_dequant_nvfp4_kv_torch(k).to(self.compute_dtype)` … `cache["k"] = k_all.detach()` — KV is stored **dequantized BF16**, and indexer keys are stored uncompressed BF16 (no Q5-D4 packed storage).
- **Impact:** budget assumes `5,760 B/tok` NVFP4 main KV + `85 B/tok` Q5-D4 indexer (`5,845 B/tok`); the engine actually uses ~`23,040 B/tok` (BF16). At 64K the engine needs ≈`8.4 GiB` (OOM) vs the card's `7.6829 GiB`; 128K is far beyond 8 GiB. No long-context bench receipt exists (bench ran ~34–48-token prompts). The card's "analytical" wording partially discloses this, but a user cannot reproduce the advertised 32K/64K/128K envelope with the delivered code.
- **Fix:** implement packed NVFP4 main-KV + Q5-D4 indexer storage in the engine, or explicitly relabel the context envelope as a design-target LEDGER unsupported by the current reference engine and add a measured long-context receipt.

### P2 — minor / non-blocking
1. **`+5.05` vs `5.04` MiB / `139030` vs `139029`:** oracle `vram_128k_q5_d4_free_mib="5.04"` (`siliqwen4_ple_tokgroup.py:466-478`, includes `QSA_Q5_ROLLING_TAIL_BYTES=7680`); READMEs say `+5.05` and `layout.json:69` hardcodes `139030` — both omit the 7,680 B tail (with tail: free `5.04`, max-ctx floor `139029`). Align headline numbers with the tail-inclusive oracle.
2. **Stale module docstring:** `siliqwen4_ple_tokgroup.py:11-13` still says "159.99 MiB GPU cache … +44.36 MiB free"; update to 39.31/5.04.
3. **KN peak comment:** `siliqwen4_quant_packer.py:372` "0.6 GiB peak" → actual ~2.7 GiB per-shard FP64 Pass-2 peak; correct comment (or add `≤65536`-row inner chunking).
4. **Reference E8 decode untiled:** `siliqwen4_codecs.py` `unpack_tensor_torch` E8 branch decodes whole-tensor FP64 (OOM risk on large E8 tensors in constrained memory); tile like the engine.
5. **Wasted dequant alloc:** `pack_tensor_torch(return_dq=True)` default builds a full FP32 `dq_out` that `pack_state_dict_to_slqw4` discards; pass `return_dq=False` there.
6. **Engine input bounds:** `_lookup_embed_mmap` (`siliqwen4_packed_engine.py:673-687`) does not clamp/validate token ids (negative/OOB ids read garbage via mmap slice); add `0 ≤ tid < vocab_size` guard.
7. **LoRA sidecar validation:** `_load_lora_sidecar` `:631-643` lacks shape/finiteness checks on untrusted `.safetensors`; validate rank/shape/finite.
8. **UE8M0 NaN slot:** `:118-120` `2^(255-127)=inf` in FP32 for scale byte `0xFF`; map to NaN/0 or reject (packer never emits it).
9. **Bench gating:** `det_3x_logits_sha_exact` and RSS are reported but not in `gates`/`overall_pass`; add logits-SHA gate (and optional RSS bound).
10. **Test-split selection:** `brev_build_and_eval_b2pro.py` keeps LoRA iff held-out NLL improves (`:1290`) and gates PLE codec upgrade on `eval_chunks[:4]` (`:1130-1147`) — test split used for model/codec selection; disclose or move selection to validation.
11. **Model-card framing:** `README.md` "56.8B total text parameters" (packed text ≈55.5B from `effective_bpw 2.2696`; 56.8B is upstream incl. excluded ViT/MTP) and "7.22x vs 105.84 GiB BF16" (full-model baseline vs text-only archive; text-only ≈7.05x); "display-clock bit 0x400" mislabel (standard display-clock is `0x100`; `0x400` is the unknown bit); card states `telemetry_complete=false` but not `overall_pass=false`; "forward invariance 2.72e-15" is the FP64 probe (BF16 end-to-end `kn_invariance.bf16_max_delta_f0=4.4375` is in telemetry only).
12. **Verdict metadata nits:** `STAGE1_VERDICT.json` `full_35b_budget.routed_codec="d4_4d4_h64"` vs actual `routed_moe_codec="d4_shift256_h64"` (same 2.125 bpw); `gpu_payload_bytes=7,379,149,592` (verify) vs `budget.gpu_weights_bytes=7,379,149,452` (140 B rounding); gate budget omits `ple_mxfp8_proj` delta. Cosmetic; reconcile.

**Verification note:** read-only static audit of all manifest slices; no execution (plan mode). Binary blobs assessed via `BINARY_ASSETS_VERIFIED.txt`/`BINARY_PARQUET_VERIFIED.txt` + receipt cross-checks. Budget arithmetic independently recomputed and anchored to `STAGE1_VERDICT.json` (`vram_total_64k=8,249,483,916` confirms overhead constants).

---

## 2. Reviewer 2 — `vibe` (`mistral-large-4-0`)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 480` (`rc=0`, `elapsed=119.2s`, `34` `read_file` calls)

**Overall Verdict: PASS** (P0 = 0, P1 = 0 across all three targets; one non-blocking P2 metadata inconsistency in `hf_dataset`)

**Per-Target Status:**

- `siliqwen#5`: **PASS**
  - `P0-1` CLOSED — `apply_qwen4_posttrain_kn_torch` (`siliqwen4_quant_packer.py:236-480`) streams all 128 `layers.1.ple` shards in two passes with per-shard `del sh_f64`, no `torch.cat` of the full table; per-head `M_h` with SVD condition clamp κ≤8 preserves `GL(128)^16` invariance (telemetry: max delta `2.72e-15`).
  - `P0-2` CLOSED — `pack_tensor_torch` (`siliqwen4_codecs.py:1590+`, diff `501-1083`) chunks all D4/E8/MXFP8 codecs in `chunk_groups=32768` groups, E8 Voronoi decode in FP64 (`w_dt=float64` for E8) with `cg=16384` tiled decode in the engine; archive written via new `atomic_write_chunks_safe` (diff `376-430`).
  - `P1-1` CLOSED — `PLE_GL_REQUIRES_MXFP8_PROJ` enforced in `PLEOptConfig.__post_init__` (packer:166-171, default `mxfp8_ple_proj=True`), `PLEOptHeaderV4.__post_init__` (tokgroup:166-171), and `eval_siliqwen4_gates.py:351`; negative control tested in `test_siliqwen4_cpu.py:230-233`.
  - `P1-2` CLOSED — `ple_vocab_per_head=10000224` (packer:861), shard-indexed `lookup_cpu` without `torch.cat` (runtime:1710-1727), `from_archive` builds on `meta` device + `load_state_dict(assign=True)` (runtime diff).
  - `P1-3` CLOSED — `SLQW4PLE_GPU_CACHE_BYTES = 29.00 MiB` + MXFP8 delta `10.31 MiB` = `39.31 MiB` (tokgroup:85-105), combined Q5-D4 128K budget computed with `gpu_addition_bytes` and `fits_8gib_128k_q5_d4`; tests assert `"39.31"`.
  - New code verified: `SiliQwen4PackedEngine` has 8192-row tiled `lm_head` dequant (packed_engine:627-635), mmap/fd `close()`/`__del__`, 184/72 expert split, K=1 LoRA, `open_regular_fd_safe` preload; `bench_rtx3080_8gb_nvml.py` preloads `verify_slqw4_archive`, 3x determinism, 100 Hz NVML, fail-closed `telemetry_complete` on unknown throttle bits (`unknown_bits == 0` gate, runtime:725-733); pipeline separates `wt2_val` (calibration, 16,384 tok) from `wt2_test` (held-out, 8,192 tok).
- `hf_model`: **PASS** — no `"v1"` in title/frontmatter; YAML (`library_name: custom-cuda`, `license: apache-2.0`, `base_model: [Qwen/Qwen4-35B-A3B]`); all README metrics cross-check against `STAGE1_VERDICT.json` (sha256, 1102 tensors, `overall_pass: true`), `brev_build_telemetry.json` (PPL 10.3388/15.5209/10.7002), `rtx3080_8gb_nvml_bench.json` (`overall_pass: false`, `nvml_telemetry_complete: false`, `throttle_mask 0x448`, `unknown_throttle_bits: 1024`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`, exact disclaimer, 0.15 tok/s caveat, 0 host paths); `SHA256SUMS` complete (15 entries).
- `hf_dataset`: **PASS** — README cross-checks against cluster summary (`1.704x = 7,836/4,598`, `1.444x = 6,639/4,598`, `22.80%`), layout JSON, and diagnosis JSON (identical SHA `f4917298…` in both repos); `BINARY_PARQUET_VERIFIED.txt` bijections confirmed; LICENSE/NOTICE/SHA256SUMS present.

**Findings:**

- **P2 (non-blocking):** `snap/hf_dataset/data/qwen4_slqw4ple_layout.json:1-13` — `b2_pro_8gb_budget` still carries stale pre-P1-3 constants (`gpu_hot_cache_plus_mxfp8_proj_mib: 159.99`, `vram_64k_free_mib: 175.0`, `b2_pro_max_vram_ctx_tokens_q5_d4: 139030`), contradicting the updated `39.31 MiB` / `+5.05 MiB` / `+44.36 MiB` figures in the code (`siliqwen4_ple_tokgroup.py:85-105`) and the same repo's README. Impact: cosmetic metadata inconsistency in a public dataset receipt; no code gate depends on it. Fix: regenerate the layout JSON's budget block from `compute_slqw4ple_and_q5_b2_pro_summary()`.
