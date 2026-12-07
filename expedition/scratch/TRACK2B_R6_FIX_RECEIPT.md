# Track 2B `.slqw v5` R6 Surgical Fix Receipt

- **Date (UTC):** `2026-12-05`
- **Agent:** `fix-track2b-r6` (Board `#6655`)
- **Live Cloud Spend:** `$0.00` (zero paid HF Jobs launched; host CPU/SASS verification + `$0` `hf jobs uv run --dry-run` only)
- **Git Branch & Commit SHA (`Moissanite-Labs/sili-vertical`):** `feat/track2b-v5-adapters` pushed `bb3be76c23a3dfc44041652344b5679c23239c7c` -> **`7471182ffb2bc024ed3f28508b47710bf6b2a519`** (`origin/feat/track2b-v5-adapters` exact match; `2 files changed, +1289 / -296`; `lean/` & `csrc/` `0` diffs)
- **Worktree Isolation:** Executed in isolated temp worktree `/tmp/wt_track2b_r6`, then removed and pruned (`WT_GONE=1`). `$HOME/Projects/expedition/repos/sili-vertical` remained clean and untouched on `main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96` (`MAIN_DIRTY=0`).

---

## 1. Exact Closure Matrix (`1/1 P1 + 4/4 P2 = 5/5 CLOSED`)

| ID | Severity | R5 Audit Finding Summary | Exact Closure Implemented (Both `v5_hf_packer.py` & `converged_v2_packer.py` + `converged_v2_registry.py`) | Verification Proof |
| :--- | :---: | :--- | :--- | :--- |
| **P1-1** | P1 | `evaluate_stage2_sqnr_gate` never checked `manifest_integrity["codec_histogram"]`; `_select_sqnr_candidates` dropped `>4M`-element tensors (`Qwen4` `MXFP8_G32` `embed_tokens` / `lm_head`); remote Stage-2 locked to 1 shard (`chosen_sf`), letting corrupted `>4M` `MXFP8_G32` archives promote as `PASS` | Added `_codec_group_layout()` and `_compute_sqnr_slice_plan()` to evaluate `>4M`-element tensors on deterministic sorted disjoint **first / middle / last** codec-aligned row slices totaling `<= 1M` elements (`262,144` elems, `<= 1 MiB` FP32) via exact `os.pread` (`_dequant_slqw_entry*_fd` + `_iter_safetensors_streaming` `_read_subslice_raw`) and `safetensors.safe_open.get_slice` (`row_slices_by_name` + `only_emit_names`). Updated `_select_sqnr_candidates()` to guarantee `>= 1` representative for EVERY active non-`INT64_RAW` codec in `codec_histogram` (including `>4M` `MXFP8_G32` and `FP32_RAW`). Replaced remote single-shard `chosen_sf` selection with greedy minimal multi-shard cover over `weight_map` fetching & immediately evicting **at most 1 shard resident at any instant** (`finally:` eviction). Wired `codec_histogram=manifest_integrity["codec_histogram"]` into `evaluate_stage2_sqnr_gate()` and `render_hf_model_card()`, failing closed (`STAGE2_SQNR_CODEC_COVERAGE_INCOMPLETE` / `CARD_UNVERIFIED_STAGE2_CLAIM`) if any active non-`INT64_RAW` codec is missing. | End-to-end 2-shard remote `>4M` (`16000x256 = 4,096,000` elems) `MXFP8_G32` regression tests in BOTH suites (bare stdlib + venv PyTorch): corrupted `MXFP8_G32` in shard-B + clean `D4_SHIFT256_H64`/`E8_H64`/`FP32_RAW` in shard-A returns `STAGE2_SQNR_BELOW_THRESHOLD` (`status=FAIL` receipt, `sampling_mode="strided_first_mid_last"`, `sampled_elems <= 1_000_000`, `max_resident_shards <= 1`, `target_repo` NOT promoted, `staging_repo` preserved); clean 2-shard `>4M` archive covers all `4/4` codecs (`D4_SHIFT256_H64`, `E8_H64`, `FP32_RAW`, `MXFP8_G32`), evicts both remote shards one-by-one (`evicted_remote_ref_shards >= 2`, `max_resident_shards <= 1`), and passes `>= 20 dB` `MXFP8_G32` floor. Unit missing-codec controls reject missing `MXFP8_G32`, missing `FP32_RAW`, `INT64_RAW`-only histograms (`STAGE2_SQNR_CODEC_COVERAGE_INCOMPLETE`), and incomplete Stage-2 cards (`CARD_UNVERIFIED_STAGE2_CLAIM`). |
| **P2-1** | P2 | `--skip-upstream-sqnr` refusal raised `STAGE2_SQNR_REQUIRED_FOR_PROMOTION` before creating `out_dir` or writing a local `status=FAIL` receipt | In `run_live_stage2_verify`, when `(target_repo or staging_repo) and not verify_upstream_sqnr`, now creates `out_dir`, atomically writes a schema-valid `stage2_verify_receipt.json` (`status="FAIL"`, `error_code="STAGE2_SQNR_REQUIRED_FOR_PROMOTION"`, `sqnr_gate["status"]=="FAIL"`, `hub_upload["uploaded"]=False`), and raises `STAGE2_SQNR_REQUIRED_FOR_PROMOTION`. | Verified on-disk `stage2_verify_receipt.json` contains `status == "FAIL"`, `error_code == "STAGE2_SQNR_REQUIRED_FOR_PROMOTION"`, `hub_upload.uploaded == False` in both test suites. |
| **P2-2** | P2 | `parse_hf_jobs_ps_active_ids` accepted `r_name=None` when `expected_name` was set and missed real `hf jobs ps --format json` string `status` shapes | Hardened `parse_hf_jobs_ps_active_ids` (and `parse_hf_job_stage`) to parse string `status` (`"RUNNING"` / `"COMPLETED"` / etc.) alongside nested `status.stage` mappings, and to require a non-empty exact string match (`isinstance(r_name, str) and r_name.strip() == expected_name`) whenever `expected_name` is set (rejecting `r_name=None` / unnamed foreign jobs fail-closed). | Verified `unnamed-foreign` (`name` absent) and string `"status": "COMPLETED"` are excluded while matching string `"status": "RUNNING"` (`name` and `labels.name`) are returned cleanly in both suites. |
| **P2-3** | P2 | Wrapping Stage-1 `verification_receipt.json` verification in `if s1_rec_path.is_file():` allowed an incomplete bundle with `>= 5` other files in `SHA256SUMS` to promote without Stage-1 provenance | Removed optional `if s1_rec_path.is_file():` skip: `run_live_stage2_verify` now unconditionally requires regular non-symlink `verification_receipt.json` (`STAGE2_MISSING_STAGE1_RECEIPT`), verifies all 4 provenance anchors (`slug`, `base_model`, `base_model_sha`, `archive_sha256`), and requires both `verification_receipt.json` and `<slug>.slqw` in `SHA256SUMS` (`SHA256SUMS_INCOMPLETE`). | Verified bundle lacking `verification_receipt.json` (with 5 decoy files in `SHA256SUMS`) raises `STAGE2_MISSING_STAGE1_RECEIPT` and blocks `target_repo` promotion in both suites. |
| **P2-4** | P2 | `compute_cost_summary` (`v5_hf_packer.py`) vs `compute_phase1_cost_summary` (`converged_v2_registry.py` / `converged_v2_packer.py`) diverged on `headroom_usd_exact`, `items`, `timeout_inclusive_pricing`, `unpriced_buffer_usd`, and `hard_cap_usd` | Unified `cost_summary` schema identically across `v5_hf_packer.py`, `converged_v2_registry.py`, `converged_v2_packer.py` solo fallback, `hf_jobs_staging_plan.json`, and `selftest_receipt.json`: exact `items`, `tier_cap_usd`, `headroom_usd_exact` == `tier_headroom_usd_exact` (`"0"` full-10, `"1/200"` core-8F), `hard_cap_headroom_usd_exact` (`"2039/100"` full-10, `"6003/200"` core-8F), `budget_cap_usd` == `hard_cap_usd` (`"60"`), `timeout_inclusive_pricing: true`, `unpriced_buffer_usd: "0"`. | Cross-packer `==` assertions PASS across all 5 sources (`v5_hf_packer.py`, `converged_v2_registry.py`, solo `converged_v2_packer.py`, `hf_jobs_staging_plan.json`, `selftest_receipt.json`) for both Full-10 (`3961/100`) and Core-8F (`5997/200`, reuse `5007/200`). |

---

## 2. Unchanged Exact Timeout-Inclusive HF Jobs Budget (`$0.00` Delta)

- **Core-8F** (`7` core + `$0` Inkling-2-Mini reuse, `8` jobs): **`5997/200`** (`$29.985` -> `$29.99 <= $29.99`, `tier_headroom_usd_exact="1/200"`, `hard_cap_headroom_usd_exact="6003/200"`)
- **Full-10** (`10` specs, `11` jobs): **`3961/100`** (`$39.610` -> `$39.61 <= $39.61`, `tier_headroom_usd_exact="0"`, `hard_cap_headroom_usd_exact="2039/100"`)
- **Core-8F Net Reuse** (`SilInkling-2.0` + `SiliGoedel-V3` reused, `7` jobs): **`5007/200`** (`$25.035` -> `$25.04 <= $29.99`)
- **`h200` hours:** `0`; **`cpu-basic` hours:** `1` (`$0.01`).

---

## 3. Host Verification Ledger (`$0.00`)

- **C11 ASan + UBSan (`make clean && make test-cpu`):** `PASS: test_sili_vertical (slqw v4/v5 + neg controls + E8/D4/GL128/packed_q5 + A1..A4 + Center-2)`, **`ASAN_STDERR_BYTES=0`**.
- **CUDA SASS Audit (`make sass-audit`):** `PASS: sass-audit verified LDL=0 / STL=0 on sm_86` (**`26/26 <= 48` regs**, `0 B` stack/spill).
- **`3x -I` Bit-Exact Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):**
  - `sili-vertical` bare `/usr/bin/python3` (`80` v5 R5/R6 controls): stdout `sha256:87d578cd2b4eee63157d2dc2e4657909666392e8c8c0f4554d4e847f498027cd` (`3/3` identical; JSON `sha256:e80e37c04708cab5473a50d5cc3ec0165d1f24801f2dcd25d68ef57431eff5eb`)
  - `sili-vertical` venv PyTorch (`80` v5 R5/R6 controls + e2e runtime + Torch Stage-2 SQNR + Torch `>4M` multi-shard `MXFP8_G32`): stdout `sha256:909985f4fc8e10cd74b419a93a91f155fd59801e92bc238b7f21fbc5800e76e0` (`3/3` identical; JSON `sha256:bbec68be6c3e1720d07f8b25f200cffc133a333a027017e80b6e2564ada53e89`)
  - `track2b_v2` bare `/usr/bin/python3` (`67/67` R5/R6 controls + `--require-cross-parse` incl. `10/10` card & `cost_summary` parity): stdout `sha256:fefac7cf499ff18bae3b2e937362ba1d70849eefbb5dbd85a6bada5ef3b83dce` (`3/3` identical, exact `diff -u` match to `selftest_receipt.json`; payload `sha256:eccb07c5781fffc47df6705d52cdae09160e5d8e7bcea1d50d1a6fef9228afd5`)
  - `track2b_v2` venv PyTorch (`67/67` R5/R6 controls + Torch cross-shard + Torch `>4M` multi-shard `MXFP8_G32`): stdout `sha256:39ba376c1038985302ad5ba1c7255f2204677c3d5b493d759a9fd0f98f3d7e46` (`3/3` identical; payload `sha256:a072c1be6adb3a562b04da3fd1b12a4e830e71b6a39826c25b65d42e2576fcde`)
  - Solo standalone copy of `converged_v2_packer.py` (no `converged_v2_registry.py`): `PASS` (`67/67` R5/R6, `SOLO_COST_PARITY=PASS`, `core=5997/200`, `all=3961/100`, `payload_sha256: d275bd3e65598a1db518ef1275a7cfb1c6bf67f8e905633567c679851eafd6bb`).
- **Live `$0` `4/4` `hf jobs uv run --dry-run` Matrices (from `/tmp` CWD — `38/38 RC=0`):**
  - `v5_hf_packer.py --dry-run-all --namespace ahrazzle`: `PASS` (`11/11`, `3961/100`, cap `3961/100`)
  - `v5_hf_packer.py --core-only --dry-run-all --namespace M-Labs`: `PASS` (`8/8`, `5997/200`, cap `2999/100`)
  - `converged_v2_packer.py --dry-run-all --namespace ahrazzle`: `PASS` (`11/11`, `3961/100`, cap `3961/100`)
  - `converged_v2_packer.py --core-only --dry-run-all --namespace M-Labs`: `PASS` (`8/8`, `5997/200`, cap `2999/100`)
- **Card Parity, `cost_summary` 4-Way Parity, & `aletheia audit-check`:**
  - `sili-vertical` worktree (post `make clean`): **`PASS`** (`24` files, `leaks=0`, `bare_asserts=0`, `safety_findings=0`, `crlf=0`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `SYMLINKS=0`)
  - `$HOME/Projects/expedition/scratch/track2b_v2/`: **`PASS`** (`--strict-ancestors`, `4` files, `leaks=0`, `bare_asserts=0`, `safety_findings=0`, `crlf=0`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `SYMLINKS=0`)
  - Rendered HF model cards (`11+11` cards: `9` Stage-1-only `NOT_RUN` + `1` Stage-1 `PENDING_STAGE2` + `1` Stage-2 verified): **`BYTE_MISMATCHES=0`**, `audit-check PASS` on both dirs (`leaks=0`, `safety_findings=0`).

---

## 4. Artifact Checksums

- `Moissanite-Labs/sili-vertical` (`feat/track2b-v5-adapters`): **`7471182ffb2bc024ed3f28508b47710bf6b2a519`**
- `Moissanite-Labs/sili-vertical` (`main`, untouched): **`d092a47bb4f4dd3ab76f980815afc452d8e2fa96`**
- `$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_packer.py`: `341109b51d4d3ec4a8a681721a9a460ef848a4be64aca2f8837562e44c9f7457`
- `$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_registry.py`: `48dd1be6d4ece79d5c6fafab33883102023c77d4c9d01c8ee88714c56dd85949`
- `$HOME/Projects/expedition/scratch/track2b_v2/hf_jobs_staging_plan.json`: `69b2241124164291ed18ebbba7b2b8ace800d5a339b3177bfb79b57e22b07803`
- `$HOME/Projects/expedition/scratch/track2b_v2/selftest_receipt.json`: `fefac7cf499ff18bae3b2e937362ba1d70849eefbb5dbd85a6bada5ef3b83dce`
