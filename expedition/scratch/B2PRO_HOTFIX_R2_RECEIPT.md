# Hotfix R2 Receipt — `b2pro-hotfix-r2` (`siliqwen#5` + HF `SiliQwen-4-35B-A3B-8GB-B2-Pro` + `qwen4-linguistic-tokenpage-ple`)

- **Date (UTC):** `2026-12-05`
- **Spend:** `$0.00` (CPU-only, `0` re-quantization, `0` GPU loads, `0` re-upload of `14.67 GiB` `.slqw`, `0` `"v1"` model branding, `[PRE-AUDIT / LIVE-PREVIEW]` retained pending R2 delta audit)
- **Live Commits / Revisions:**
  - `Moissanite-Labs/siliqwen#5` (`feat/siliqwen4-bankai-8gb`): `6b1eea663fad552b88c1d3b5898ed340425b4e66` (`793506b -> 6b1eea6`, `10` files `+803/-146`, clean `git merge-tree` vs `origin/main`)
  - `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` (HF model, `private=False`, `trackDownloads=True`): `f3cc7020129f7b75edf4e5b36a994a9c7f2bd2ae` (`3` changed files: `README.md`, `STAGE1_VERDICT.json`, `SHA256SUMS`; unchanged `siliqwen4_b2.slqw` `94ee72a8...`)
  - `ahrazzle/qwen4-linguistic-tokenpage-ple` (HF dataset, `private=False`): `d787480d27e80de3053d641e2a92ebb0bd63bed9` (`4` changed files: `README.md`, `data/qwen4_slqw4ple_layout.json`, `scripts/build_qwen4_clusters.py`, `SHA256SUMS`)
  - `tokenpage#14`: Checked — `qwen4_slqw4ple_layout.json` does not exist in `tokenpage`; untouched.

## Closure Tally (`P0: 0 | P1: 2/2 CLOSED | P2: 13/13 CLOSED`)

- **`P1-1` CLOSED:** Updated `scripts/build_qwen4_clusters.py` (`8192*1056 + 40000*544 + mxfp8_delta = 41,224,192 B = 39.31 MiB`, `vram_64k_gib = 7.7113`, `vram_64k_free_mib = 295.68`, tail-inclusive `128K` Q5-D4 `5.04 MiB` free / `131,977` max ctx with cache, `34.05 MiB` / `137,179` MXFP8-only, `44.36 MiB` / `139,029` base), synced script & regenerated `data/qwen4_slqw4ple_layout.json` (`c56025e4...`), aligned `README.md` and `SHA256SUMS`.
- **`P1-2` CLOSED:** Implemented real `kv_cache_mode` (`"packed_q5"` default / `"bf16"` ref) in `SiliQwen4PackedEngine` (`siliqwen4_packed_engine.py`): packed `uint8` NVFP4 (`E2M1` 4-bit nibbles + `1 B/16` unsigned `E5M3` scale = `5,760 B/tok`, `20.44 dB` SQNR) + packed Block-4 `D4_SHIFT256 + H64` QSA indexer (`85 B/tok`, `9.98 dB` SQNR) + `<= 7,680 B` rolling BF16 tail = exact `5,845 B/tok` vs `23,040 B/tok` BF16, plus sparse `<= 2,051`-token on-the-fly KV unpack (`<= 4 MiB` scratch) and fixed latent 3D/4D `qwen4_apply_rope` bug in sparse QSA indexer path. Added `--kv-selftest` & `test_03_packed_q5_kv_memory_budgets_bf16_parity_and_neg_controls` verifying `32K` (`7.1582`/`7.4316 GiB`), `64K` (`7.3366`/`7.6100 GiB`), `128K` (`7.6933`/`7.9668 GiB`) all strictly `<= 7.80 GiB` alloc & `<= 8.00 GiB` VRAM, plus dense (`cos >= 0.9977`) & sparse (`cos >= 0.9850`) parity. Added explicit `bf16` vs `packed_q5` disclosure to `hf_model/README.md` and `STAGE1_VERDICT.json`.
- **`P2-1..P2-13` (13/13 CLOSED):**
  1. `P2-1`: Reconciled `5.04 MiB` (`131,977` / `137,179` / `139,029`, tail-inclusive) across code, layout JSON, and both READMEs.
  2. `P2-2`: Updated stale `159.99 MiB` / `+44.36 MiB` docstring/comments in `siliqwen4_ple_tokgroup.py:11-13,457`.
  3. `P2-3`: Added `65,536`-row FP64 inner chunking to Pass 1 & Pass 2 of `apply_qwen4_posttrain_kn_torch` (`siliqwen4_quant_packer.py:364-475`) + accurate `~0.5 GiB` peak comment.
  4. `P2-4`: Tiled `unpack_tensor_torch` E8 branch at `chunk_groups=16384` (`siliqwen4_codecs.py:2010-2031`).
  5. `P2-5`: Passed `return_dq=False` in `pack_state_dict_to_slqw4` (`siliqwen4_quant_packer.py:618`).
  6. `P2-6`: Added fail-closed `0 <= tid < vocab_size` & mmap bounds check (`EMBED_TOKEN_OOB`/`EMBED_MMAP_OOB`) in `_lookup_embed_mmap` + neg control test.
  7. `P2-7`: Added fail-closed shape/rank/target/finiteness validation (`LORA_MISSING_B`/`LORA_BAD_SHAPE`/`LORA_NONFINITE`) in `_load_lora_sidecar` + neg control tests.
  8. `P2-8`: Mapped UE8M0 `0xFF` to `NaN` + fail-closed `MXFP8_UE8M0_NAN_SCALE` guard in `FastCodecDequant.dequant_u8` + neg control test.
  9. `P2-9`: Promoted `det_3x_logits_sha_exact` & `host_rss_under_limit` into `gates` + `--kv-cache-mode` in `scripts/bench_rtx3080_8gb_nvml.py`.
  10. `P2-10`: Moved both PLE codec upgrade & LoRA `kept` selection gates onto validation split `cal_chunks[:4]` in `scripts/brev_build_and_eval_b2pro.py` + disclosed R1 build behavior in `hf_model/README.md`.
  11. `P2-11`: Polished `hf_model/README.md` (`55.52B` packed text / `103.41 GiB` / `7.05x` vs `56.82B` full / `105.84 GiB` / `7.22x`; accurate `0x448 = 0x008 | 0x040 | 0x400 unknown` mask; explicit `overall_pass = false` + `0.15 tok/s` pure-Python ref framing; FP64 `2.72e-15` vs BF16 `4.4375` KN delta).
  12. `P2-12`: Added `routed_codec_id` to `compute_qwen4_8gb_budget`, `ple_mxfp8_proj=True` default to `eval_siliqwen4_gates.py`, and reconciled `STAGE1_VERDICT.json` (`d4_shift256_h64`, `+140 B` `35` int64 PLE metadata delta explained).
  13. `P2-13`: Updated `scripts/run_brev_siliqwen4_build.sh` defaults (`siliqwen4-b2pro`, `massedcompute_RTXPro6000`, `SiliQwen-4-35B-A3B-8GB-B2-Pro`, added `--kv-selftest`).

## Verification Matrix (`$0` CPU / Offline)

- `tests/test_siliqwen4_cpu.py` (`3x -I`): `5/5 OK` (`3/3` runs)
- `tests/test_siliqwen_v3_cpu.py` (`3x -I`): `4/4 OK` (`3/3` runs)
- `siliqwen4_quant_packer.py --cpu-selftest` (`3x -I`): bit-exact `92f5bfec03f37afeb4a6c511a176642d19055ffd244e87a1faebd00388d96fde`
- `scripts/build_qwen4_clusters.py --self-test` (`3x -I`): bit-exact `1831c9cfb0dc2f1a522986aee7ef80a6ed3cd127814714659cb245ab50b87a27`
- `siliqwen/eval_siliqwen4_gates.py --cpu-selftest` (`3x -I`): bit-exact `6a6fc5da56f3d11722ceeed2beb7b91a11f716d07b879b080092c41a7786c902`
- `scripts/diagnose_real_qwen4_ple.py --mock-selftest` (`3x -I` venv): bit-exact `cc8615dc58ed4331745fa3791967c5257847ee3858d7b3727ee33dbed4fe1a85`
- `tests/test_siliqwen4_torch.py` (CPU offline): `3/3 OK` (`16.836s`, incl. `test_03_packed_q5_kv_memory_budgets_bf16_parity_and_neg_controls`)
- `siliqwen4_packed_engine.py --parity-selftest` (CPU offline): `passed=true` (`prefill=1.639e-07`, `decode=9.686e-08`)
- `siliqwen4_packed_engine.py --kv-selftest` (CPU offline): `passed=true` (`5845 B/tok`, `32K/64K/128K` fit `<=7.80 GiB` alloc / `<=8.00 GiB` VRAM, `4/4` neg controls)
- `scripts/brev_build_and_eval_b2pro.py --mock-selftest`: `verdict_overall_pass=true` (`1.93s`)
- `scripts/run_brev_siliqwen4_build.sh --dry-run`: `7/7 PASS` (`$0.00`)
- `verify_slqw4_archive(siliqwen4_b2.slqw, verdict_path=STAGE1_VERDICT.json)`: `verified=True, verdict_checked=True` (`gpu_payload_bytes=7379149592`, `sha256=94ee72a8...`)
- `aletheia audit-check --safety-scan --include-host-hygiene`: `17/17 PASS` (`0` leaks, `0` host paths, `0` internal IDs, `0` `__pycache__`, `WEIGHTS=0`)
- `publish_hf_artifact.sh --dry-run`: `2/2 PASS` (`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` + `ahrazzle/qwen4-linguistic-tokenpage-ple`)
