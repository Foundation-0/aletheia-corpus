# Hotfix R3 Receipt — `b2pro-hotfix-r3` (`siliqwen#5` + HF `SiliQwen-4-35B-A3B-8GB-B2-Pro` + `qwen4-linguistic-tokenpage-ple`)

- **Date (UTC):** `2026-12-05`
- **Spend:** `$0.00` (CPU-only, `0` re-quantization, `0` GPU loads, `0` re-upload of `14.67 GiB` `.slqw`, `0` `"v1"` model branding, `[PRE-AUDIT / LIVE-PREVIEW]` retained pending R3 delta audit)
- **Live Commits / Revisions:**
  - `Moissanite-Labs/siliqwen#5` (`feat/siliqwen4-bankai-8gb`, `OPEN`): `ed278771520fe1cca361b12ebe41bbaf1a6ac7c5` (`6b1eea6 -> ed27877`, `3` files `+384/-62`, `git merge-tree` clean vs `origin/main`)
  - `ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro` (HF model, `private=False`, `trackDownloads=True`, `config=OK`): `d6649d93e0997c3448bc3f144e9adfcd47e1a653` (`4` files synced: `README.md`, `STAGE1_VERDICT.json`, `kv_selftest_receipt.json`, `SHA256SUMS`; `17/17` live raw/LFS parity OK; unchanged `siliqwen4_b2.slqw` `94ee72a8...`)
  - `ahrazzle/qwen4-linguistic-tokenpage-ple` (HF dataset, `private=False`): `716e9ce24202cc739083a2560aeeb1fe599d20f0` (`2` files synced: `README.md`, `SHA256SUMS`; `10/10` live raw/LFS parity OK)

## Closure Tally (`P0: 0 | P1: 2/2 CLOSED | P2: 9/9 CLOSED`)

- **`P1-1` CLOSED (`190 MiB` -> `110.02 MiB` parity):** Reconciled `siliqwen/siliqwen4_packed_engine.py:1622`, `tests/test_siliqwen4_torch.py`, `STAGE1_VERDICT.json`, `hf_model/README.md`, and `hf_dataset/README.md` to exact `siliqwen4_codecs.py:206,210` (`62.02 MiB` recurrent + `48.00 MiB` static scratch = `110.02 MiB` = `115,359,744 B`), asserting `recurrent_plus_scratch_mib == 110.02` in `--kv-selftest` and `test_03`; `0` remaining hits for `190 MiB`/`190.02`.
- **`P1-2` CLOSED (Nominal `8.00 GiB` oracle vs tested RTX 3080 Laptop `7.7087 GiB` usable / `7.5418 GiB` free):** Added honest hardware-headroom disclosures and exact `--vram-experts` tables (`31.875 MiB/expert`, `33,423,360 B`) to both `hf_model/README.md` and `hf_dataset/README.md`, verified by exact byte arithmetic in `--kv-selftest` (`vram_experts_profiles_35b`) and `test_siliqwen4_torch.py`:
  - `184/256` (nominal `8.00 GiB` headless oracle): `32K` `7.1582/7.4316 GiB`, `64K` `7.3366/7.6100 GiB`, `128K` `7.6933/7.9668 GiB` (`7.9772 GiB` w/ `10.66 MiB` LoRA)
  - `168/256` (`-510.00 MiB`): `32K` `6.6601/6.9336 GiB`, `64K` `6.8385/7.1120 GiB`, `128K` `7.1953/7.4687 GiB` (`7.4791 GiB` w/ LoRA — strictly `<= 7.50 GiB` on laptop)
  - `160/256` (`-765.00 MiB`): `32K` `6.4111/6.6846 GiB`, `64K` `6.5895/6.8629 GiB`, `128K` `6.9462/7.2197 GiB` (`7.2301 GiB` w/ LoRA — strictly `<= 7.25 GiB`, `> 310 MiB` headroom under `7.5418 GiB` free)
- **`P2-1..P2-9` (9/9 CLOSED):**
  1. `P2-1`: Updated sparse scratch text in `siliqwen4_packed_engine.py` & `hf_model/README.md` to `~4.01 MiB unpacked KV + ~32.05 MiB GQA expansion + ~8 MiB unpacked indexer blocks at 128K`.
  2. `P2-2`: Replaced full-sequence RoPE rebuild with chunked position-only `_compute_rope_cos_sin` and sequential per-tensor pop-and-cat KV growth in `siliqwen4_packed_engine.py` (cutting `128K` cat transient `72 -> 32 MiB`, eliminating `~128 MiB` RoPE transient), documented honestly in `hf_model/README.md`.
  3. `P2-3`: Added `BAD_KV_CACHE_MODE`, `BAD_QSA_TOKEN_BUDGET`, `T=1/3/4/5` tail transitions, `T=2048/2051/2052` default budget crossing, and `use_cache=False` checks to `--kv-selftest` & `test_siliqwen4_torch.py`.
  4. `P2-4`: Emitted `gpu_payload_vs_analytical_delta_bytes`, `gpu_payload_delta_explanation`, `kv_cache_modes`, `bf16_max_delta_f0`/`bf16_mean_delta_f0`, and `archive.effective_bpw` directly in `scripts/brev_build_and_eval_b2pro.py`.
  5. `P2-5`: Updated `hf_model/README.md` Quickstart to pass `--kv-cache-mode bf16 --max-new-tokens 6` for reproducing `rtx3080_8gb_nvml_bench.json` determinism SHAs alongside `--vram-experts 160` guidance for `packed_q5`.
  6. `P2-6`: Enforced `k_sqnr_db >= 20.0`, `v_sqnr_db >= 20.0`, `ik_sqnr_db >= 9.5` in `--kv-selftest` and staged deterministic `kv_selftest_receipt.json` (`20.439 / 20.437 dB` NVFP4 SQNR, `9.982 dB` Q5-D4 SQNR) in `hf_model/` + `SHA256SUMS`.
  7. `P2-7`: Added fail-closed `PLE_ROW_OOB` and `PLE_MMAP_OOB` bounds guards in `_lookup_ple_mmap` + negative controls in `--kv-selftest`.
  8. `P2-8`: Reserved unsigned E5M3 byte `0xFF` as OCP-aligned NaN sentinel (`u_e5m3_finite_lut_f32[:255]`) + fail-closed `NVFP4_E5M3_NAN_SCALE` guard in `unpack_nvfp4_kv` + negative control in `--kv-selftest`.
  9. `P2-9`: Preserved verbatim `rtx3080_8gb_nvml_bench.json` provenance and explicitly disclosed its 7-gate `bf16`-KV schema vs updated `bench_rtx3080_8gb_nvml.py` in `hf_model/README.md` & `STAGE1_VERDICT.json` (confirming raw `vm_hwm_gib = 9.4964 <= 23.0` and `logits_sha256_exact = true`).

## Verification Matrix (`$0.00` CPU / Offline)

- `tests/test_siliqwen4_cpu.py` (`3x -I`): `5/5 OK` (`3/3` runs)
- `tests/test_siliqwen_v3_cpu.py` (`3x -I`): `4/4 OK` (`3/3` runs)
- `siliqwen4_quant_packer.py --cpu-selftest` (`3x -I`): bit-exact `92f5bfec03f37afeb4a6c511a176642d19055ffd244e87a1faebd00388d96fde`
- `scripts/build_qwen4_clusters.py --self-test` (`3x -I`): bit-exact `1831c9cfb0dc2f1a522986aee7ef80a6ed3cd127814714659cb245ab50b87a27`
- `siliqwen/eval_siliqwen4_gates.py --cpu-selftest` (`3x -I`): bit-exact `6a6fc5da56f3d11722ceeed2beb7b91a11f716d07b879b080092c41a7786c902`
- `scripts/diagnose_real_qwen4_ple.py --mock-selftest` (`3x -I` venv): bit-exact `cc8615dc58ed4331745fa3791967c5257847ee3858d7b3727ee33dbed4fe1a85`
- `siliqwen/siliqwen4_packed_engine.py --kv-selftest` (`3x -I` venv): bit-exact `b8e15fd02c6be0d405f3b4220da69259ed93f96a7c8eef9fab3cf532b76f14ba` (`passed=true`, `5,845 B/tok`, `110.02 MiB`, `3/3` boundaries, `9/9` neg controls)
- `tests/test_siliqwen4_torch.py` (CPU offline): `3/3 OK`
- `siliqwen4_packed_engine.py --parity-selftest` (CPU offline): `passed=true` (`prefill=1.639e-07`, `decode=9.686e-08`)
- `scripts/brev_build_and_eval_b2pro.py --mock-selftest`: `verdict_overall_pass=true` (`2.24s`)
- `scripts/run_brev_siliqwen4_build.sh --dry-run`: `7/7 PASS` (`$0.00`)
- `verify_slqw4_archive(siliqwen4_b2.slqw, verdict_path=STAGE1_VERDICT.json)`: `verified=True, verdict_checked=True` (`1,102` tensors, `gpu_payload=7,379,149,592 B`, `payload_crc32=1286127283`, `iris_step=0x8dd91682`, `iris_full=0x7960403a`)
- `sha256sum -c SHA256SUMS`: `16/16 OK` (`hf_model`), `9/9 OK` (`hf_dataset`)
- `aletheia audit-check --safety-scan --include-host-hygiene`: `9/9 PASS` (`0` leaks, `0` host paths, `0` `__pycache__`, `WEIGHTS=0`)
- `publish_hf_artifact.sh --dry-run`: `2/2 PASS` + live HF parity `17/17` (`model`, `trackDownloads=True`) & `10/10` (`dataset`)
