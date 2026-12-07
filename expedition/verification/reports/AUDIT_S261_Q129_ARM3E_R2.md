# Blinded External Re-Audit Report — Track S261 / EXP-Q129 Arm 3E (Round 2)

- **Target:** `track-s261-transverse-interpretability/arm3e_simplex_polymer/` (`Q129-Arm3-E` Simplex Polymerization Live GPU Experiment: `E1`, `E2`, `E4`; `Qwen2.5-1.5B` Base/Inst, `SiliQwen 2.0`, `Gemma-4-E2B-it`, `SiliGemma V2`, `Gemma-4 Had.16.3`, `Inkling-2-Mini`; `SmolLM2` skipped, `N0`)
- **Prior Report:** `verification/reports/AUDIT_S261_Q129_ARM3E_R1.md` (`sha256:22ce2f78ba01d7ab62f5cfaaad98f0a06bd4e3cccc6a0abd211869f9a25ee3df`, `NEEDS-FIX`, `P0: 0 | P1: 4 | P2: 11`)
- **Audit Round:** `R2` (Independent Blinded External Re-Audit, `SOP-11` / `H4` non-Claude ML domain, strictly CPU-only / `0` GPU / `0` PyTorch model weight loads)
- **Timestamp (UTC):** `2026-12-03T07:15:50Z`
- **Auditor Harness / Model:** `qwen` / `qwen4-max` (invoked via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --prompt $HOME/.cache/aletheia-snaps/arm3e_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/arm3e_audit/qwen_r2_t1200.log --cwd $HOME/.cache/aletheia-snaps/arm3e_audit/r2 --timeout 1200 --scope systems`; `rc=0`, `elapsed=678.5s`, `duration_ms=677621`, `24` turns / `59` assistant messages, `53` read-only tool calls [`34` `read_file` in `<=500L` slices, `19` `grep_search`], `is_error=False`, `homing=ORBITING p_fail=0.24 score=+0.52 (0.2ms)`; `prompt_bytes=7,312` `prompt_sha256=1433cf6e7d466ab65c26e8a06a40d073e8ba7b120be503933902866041412a91` [`0` external model/vendor/tier/CLI names, `0` host home paths], `raw_log_bytes=356,884` `raw_log_sha256=06a02ce35dfa21ebaeabd30817ab7104b66125bf8dfbe6c5070d1b9a9e20c6fc`, extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_Q129_ARM3E_R2_QWEN.md` [`57` lines, `11,976` B, `sha256:eb5131e65772c1998892349c4d0c1e166a0899ff13c5570d420120a42caf42c4`]. Prior initial `--timeout 900` attempt [`qwen_r2.log`, `402,665` B, `sha256:66058e135a3442461f3f3befadc44d2281631f0e35fe321941762549136fb965`] hit `rc=55` at `900.9s` during final checklist synthesis before `--timeout 1200` single-pass run per `council-router.md` Rule 5; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, pre/post `diff -r` `POST_RUN_DIFF_RC=0`)
- **Audit Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 2` under `PREREG_Q129.md` `0 P0 / 0 P1` R2 confirmation bar — **ALL `15/15` Round-1 findings (`P1-1..4` & `P2-1..11`) verified `CLOSED`**. External blinded R2 returned `VERDICT: NEEDS-FIX` / `COUNTS: 0 P0 | 0 P1 | 2 P2` with `15/15` R1 `CLOSED` and explicitly noted neither new `P2` touches any kill gate, integrity invariant, or headline outcome; router independently verified both non-blocking `P2` items [`P2-R2-1`, `P2-R2-2`] on disk and normalized minor citation details. The honest Stage-1 scientific verdict **`PARTIAL_HONEST_MIXED_OR_OBSTRUCTION`** (`overall_pass=false`, `novelty_classification="N0"`, `smollm2_skipped=true`, `KG_3E_1=false`, `KG_3E_2=false`, `KG_3E_3=false`, `KG_3E_4=true`) **STANDS**.)

---

## 1. Audited Target & Anchor SHA-256 Manifest (14 Target Files + 11 Untouched Anchors)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `arm3e_simplex_polymer/PREREG_ARM3E.md` | 108 | 22,085 | `ecac656fdd0d668c05e0c81599c26865f0f2c74c80852cd1da73955c83cdf40e` |
| `arm3e_simplex_polymer/STAGE1_REPORT.md` | 73 | 7,774 | `caabbbecf7cfcc4e80b7d2484d23c47c0cdbb61c05b3595a1f97a3ca3622bb30` |
| `arm3e_simplex_polymer/STAGE1_VERDICT.json` | 707 | 23,370 | `24add025e77c32f06a3f9da7f8746cc4be8bc57c4c40339f52d7c798265f180c` |
| `arm3e_simplex_polymer/arm3e_verify.py` | 7,833 | 394,106 | `884410bfe94450ba37a0daa17916600b507213141ed04faf0d27e6277f8fe2bf` |
| `arm3e_simplex_polymer/metrics_fit_and_e2a_cpu.json` | 5,019 | 146,643 | `2e296d64f502b562c74e4a8c06e5ca30b9668cb2d0fa227dfd5d108d9e48526c` |
| `arm3e_simplex_polymer/metrics_gemma4.json` | 2,346 | 67,084 | `5d7709e7f11de23b8c45b241a8030792a1f476a97b06a8c2f1ce59e803d2af97` |
| `arm3e_simplex_polymer/metrics_gemma4_had163.json` | 2,859 | 90,672 | `8dc63a92f02cda85bc350f2bdc76add52c4e6e9fefd0cd848a10faa9914e4b53` |
| `arm3e_simplex_polymer/metrics_inkling.json` | 667 | 17,416 | `71dd4b37d93838eced14e84a02eb5ce38f15cb40493d26dfbea616293abec4aa` |
| `arm3e_simplex_polymer/metrics_qwen_base.json` | 1,926 | 54,864 | `a5157366c62b1895473fa450669c2cfc661f1eaaf494e5d1ed8eb1bd66bb3098` |
| `arm3e_simplex_polymer/metrics_qwen_inst.json` | 1,926 | 54,836 | `626501c5cddf9bbfa1411fddf0e8bede8c9dcf12fb5741a8455515ec9209f38e` |
| `arm3e_simplex_polymer/metrics_siligemma2.json` | 2,863 | 90,667 | `cab89e06381a11cfb2e535b0fa677cf7d19a2ed0489c60ae27bf723fcf7b6e32` |
| `arm3e_simplex_polymer/metrics_siliqwen2.json` | 2,315 | 73,187 | `f1ad5759c05ad30dd26584cf90f004e8e146d0756a057eab9cb3f76a01958370` |
| `arm3e_simplex_polymer/metrics_transfer_into_gemma4.json` | 1,668 | 44,833 | `a8d433abe0c7bac337067dd2c14edb03dbc0ae6a78feeb7f01a9d2bf0453c5e2` |
| `arm3e_simplex_polymer/metrics_transfer_into_qwen.json` | 1,668 | 45,426 | `fa95dbd3a83634daf0a5ecfb8c6dbb4d8b360380d9f045d2d81ae27f81d9228c` |
| **Snapshot Parity:** Pre- and post-audit `diff -r` vs target | 14 | — | `POST_RUN_DIFF_RC=0` (`100%` match) |

Sealed original PREREG prefix & untouched read-only anchors (all `11` verified exact via `sha256sum`):
- `PREREG_ARM3E.md` original sealed prefix (`head -n 96`): `48a0edbdddcb087674fd5e2a00b4a8b74df85d9f93d49bd502837b9049ed31f1`
- `track-s261-transverse-interpretability/PREREG_Q129.md`: `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55`
- `track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md`: `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c`
- `track-s261-transverse-interpretability/PRIOR_ART_ADDENDUM_Q129_BOOST.md`: `92304afda20e7a287d94b6eb65360b9e384b6f7f4b05142b7fdafb30183c2bc5`
- `track-s261-transverse-interpretability/arm3_real_llm_tomography/STAGE1_VERDICT.json`: `3f30dfb431a8761103d9074519b5897971d944e44ab65de12820d1edae62b679`
- `track-s261-transverse-interpretability/arm3b_platos_key_bridge/STAGE1_VERDICT.json`: `42fffb12ec222bd25bfb0e7077e917e313283f76004ee6b2403315cf4bb1f576`
- `track-s261-transverse-interpretability/arm3c_innercv_curl_and_crossfamily/STAGE1_VERDICT.json`: `fcdb10a2a6eefdfac5e190556313fe98d6449fb058be91d14bf20a1757d55119`
- `track-s261-transverse-interpretability/arm3d_whitened_platos_key/PREREG_Q129_ARM3D.md`: `30641d12c8d05af9724da4ed960e37b6d498d3d74dc386ad849559f8b9c8a844`
- `track-s261-transverse-interpretability/arm3d_whitened_platos_key/STAGE1_VERDICT.json`: `86aec61ed3db94b9635e4cf7386e5edc9e8312ff9b62d6128b7700584a02ef2c`
- `track-s261-transverse-interpretability/arm4b_polymer_lean/STAGE1_VERDICT.json`: `d3892f1bf6d0d10a6fcdc0d479b37d2e2e64ed09dbe1b8b9c1192a905771198c`
- `$HOME/hf-releases/SiliQwen-2.0/siliqwen_2.0_u1_mxfp8.slqw`: `b3746ebdf3a2bc6849373938b5a1e354e10d192b60a210deb95838d3ef3a0564`
- `$HOME/hf-releases/staging-siligemma-2.0/gemma4_formb_g32.slgb`: `111a672f1d52ba835b67e08daf1ab12de950ee3f909d6c7906c7292d22e48929`

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated CPU Parity + Zero-Arg R4 (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3` in `-I -B`, `-I -O -B`, `-I -B -W error` on `--check --test`, plus zero-arg `-I -B arm3e_verify.py` and `--check --test --verify-3x-parity`):**
  - **PASS (`RCs=0/0/0/0`)**, **BIT-IDENTICAL** across all `4` invocations (`1,690` B, `stdout sha256: e2391f42de37f1e2e031ab1a76ac47cbe38136a29ca555c44040dbf00ab71c5d`).
  - `check`: `verified: true`, `status: "PARTIAL_HONEST_MIXED_OR_OBSTRUCTION"`, `overall_pass: false`, `kill_gates: {KG_3E_1: false, KG_3E_2: false, KG_3E_3: false, KG_3E_4: true}`, `payload_sha256: ec744733c49eff18f216f372c6b4d6f62ceec769ce09173c7a6b1029176637e9`.
  - `test`: `r5_passed: true`, **`37/37` domain-valid R5 negative controls PASS** (`R5_01_dup_json_key`..`R5_20_hex_min_bin_count_below_170`).
- **CPU Self-Test (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B arm3e_verify.py --cpu-selftest`):**
  - **PASS (`rc=0`)**: `anchors_verified: 13` (`11` external + `PREREG_ARM3E.md` + `original_prereg_sha256`), `corpus_disjoint: {train_words: 160, val_words: 60, test_words: 80, train_passages: 144, val_passages: 36, test_passages: 72, disjoint_verified: true}`, `e2a_synth_tdt_f1: 0.941176`, `e2a_synth_dead_ratio: 4.5`, `e2a_synth_flop_ratio: 402.72`, `mstar_zero_direct_r2: 0.999784`, `slqw_crc32: "0x8df72e44"`, `slgb_crc32: "0xd050e114"`.
- **Torch Self-Test on CPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B arm3e_verify.py --torch-selftest`):**
  - **PASS (`rc=0`)**: `device: "cpu"`, `alloc_post_bytes: 0`, `gemma4_rope_full_max_err: 5.96046e-08`, `gemma4_rope_slide_max_err: 5.96046e-08`, `had163_mock_sqnr_db: 20.39`, `mock_mask_max_diff: 0.538422`.
- **Static, R4 & Host-Hygiene Audit (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check ... --scripts .../arm3e_verify.py --safety-scan --include-host-hygiene --strict-ancestors`):**
  - **PASS (`rc=0`, `0` findings)**: `files_scanned: 14`, `py_files_scanned: 1`, `json_files_scanned: 11`, `r4_scripts_checked: 1`, `r4_scripts_passed: 1`, `crlf_count: 0`, `pycache_count: 0`, `leak_count: 0`, `syntax_error_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `json_error_count: 0`, `ancestor_permission_findings_count: 0`, `safety_findings_count: 0`, `symlink_count: 0`, `non_regular_count: 0`, `unreadable_count: 0`.
- **Independent Python Receipt & Telemetry Cross-Check (CPU-only):**
  - Sequential UTC timestamps verified across all `10` stages (`2026-12-03T05:38:25Z` -> `2026-12-03T06:38:09Z`, zero overlap), `tokens_sum=695,472 == total_gpu_tokens_processed`, `wh_sum=14.553134 == total_gpu_energy_wh`, `max_vram=4.4729 <= 6.5 GiB`, `max_rss=2.4907 < 2.5 GiB`, `max_post_exit=2.0 < 50 MiB`, `9/9` GPU stages `telemetry_complete=True` with `0x400` unknown throttle bit flagged.
  - Unconfounded `SiliGemma V2` `rope_full_denom=512.0` (`full_max_err=5.96046e-08`), `cr_peak_rel_drop=0.087781` vs `Had.16.3` `0.042994` (`2.04x`), `r_subspace_minus_prose_distortion` `mean_diff=+0.089326` (`p=0.0005 < 0.05` but `< 0.10`, `siligemma2_per_vs_prose_ok=false`).

---

## 3. R1 Remediation Closure Verification (`15/15 CLOSED`)

| R1 ID | Status | Verified Code & Receipt Evidence (`file:lines`) |
| :--- | :---: | :--- |
| **P1-1** | **CLOSED** | Standardized commensurate `E4B_ABLATION_METRIC = "p_nl_c60_drop_at_l_cross"` (`arm3e_verify.py:246`) across all `3` architectures at `Val`-selected `l_cross`: dense models (`:4489-4546`, `qwen_base@L20`, `gemma4@L23`) and `inkling` (`:5636,5823-5865,5895-5925`, forking at logical pass `log_idx == l_cross = 41`, NOT `47`), verified in `derive_verdict_from_receipts` (`:6886-6914`) and `R5_17a/b/c` (`:7681-7694`). Receipts match verbatim: `metrics_qwen_base.json:718-754` (`L20`, `diff=-0.063574`), `metrics_gemma4.json:865-901` (`L23`, `diff=+0.008426`), `metrics_inkling.json:418-456` (`L41`, `diff=-0.06754`, `p=1.0`, `24` prompts), `STAGE1_VERDICT.json:513-551` (`live_helper_pass_cnt=0`), `STAGE1_REPORT.md:56` (`live_helpers=0/3`). |
| **P1-2** | **CLOSED** | `_compare_quant_vs_bf16_e2b` (`:3912-3917,3972-4007`) emits `null` (`N/A`) for periodic warp/overlap/paired-delta when `n_active_layer_harmonics == 0` (`distortion_eval_mode="c_to_r_subspace_fallback"`) and live-evaluates `r_subspace_minus_prose_distortion` (`:6825-6848` fail-closed `E2B_VACUOUS_HARMONIC_PLACEHOLDER` / `E2B_MISSING_CR_FALLBACK`, zero hardcoding). `metrics_siligemma2.json:1575-1608,2801-2807` reports `delta=+0.089326`, `p=0.0005 < 0.05` (`< 0.10` -> `siligemma2_per_vs_prose_ok=false`); `R5_18a/b` (`:7696-7712`) verifies both placeholder rejection and active `True` pass when `delta=0.15`. |
| **P1-3** | **CLOSED** | Removed `or self_2x2_ok` escape hatch from `KG_3E_1` clause `1a` (`:6732-6740`; `self_2x2` kept diagnostic-only at `:6983-6984`); strict `AND` `partial_mask_bypass_cnt` (`:6704-6709`) uses `8`-sig-digit `_norm_prob_f` (`:363-371,6249-6268`). Verified by `R5_19` (`:7714-7732`, `self_2x2=0.90` + `1/4` cross-drop -> `KG_3E_1=False`). |
| **P1-4** | **CLOSED** | `compute_gemma4_rope_inv_freqs_np` (`:387-392`) uses exact `512.0` proportional `full_attention` RoPE denominator, verified against `Gemma4TextRotaryEmbedding` inside `_run_siligemma2_stage_core` (`:4840-4853`, `tol=1e-6`, `rope_full_denom=512.0` at `:5124`) and `--torch-selftest` (`max_err=5.96046e-08`), plus `R5_16` (`:7594-7604`). Zero `128.0` live path remains (`metrics_siligemma2.json:1563-1575`: `peak_drop=0.087781` vs `Had.16.3` `0.042994` = `2.04x`, `r=0.882355` vs `0.907701`). |
| **P2-1** | **CLOSED** | `HEX_MIN_BIN_COUNT = 170` (`:150`) enforced at `:4224,4786,5097` and `:6602-6606`; `hex_min_bin_count` logged in all `6` hex receipts (`174` Qwen, `176` Gemma-4) and `STAGE1_VERDICT.json:377-384`; `R5_20` (`:7734-7737`) rejects `169`. |
| **P2-2** | **CLOSED** | E2a synthetic grid aligned to `L0 in {6,10,16,48}` (`:3398-3419`) and real-LLM `10 vs 48` (`STAGE1_VERDICT.json:247-311`); `e2a_synth_ok` gates `dead_mean_max_p < 0.05` (`:6795`, empirically `0.0`). |
| **P2-3** | **CLOSED** | Separate `cr_val_acc` (`Val` -> `l_cross`) and `cr_test_acc` (`Test` -> `c->r`) in dense (`:4161-4197,4232-4250`) and `inkling` (`:5636`); validator enforces `cr_eval_split == "test_only"` and `l_cross_selection_split == "val_only"` (`:6616-6620`). |
| **P2-4** | **CLOSED** | Explicit `>= 2/4` cross-family quorum (`:6737-6739`), strict `AND` `part_ok` (`:6704-6707`), `8` sig-digits (`:363-371,6249-6268`), `4/4` partial passes in `STAGE1_VERDICT.json:69-154`. |
| **P2-5** | **CLOSED** | Matched `FP+none -> FP+rd_all` drop (`:6245,6260`) + `FP` vs `clean_c60` logged separately (`:6246,6261`) with `1e-12` floor; `_fmt_prob` (`:373-381,7103`) uses sci notation `< 1e-4` in `STAGE1_REPORT.md:32-35`. |
| **P2-6** | **CLOSED** | Zero-arg `arm3e_verify.py` defaults to `--check --test` (`:7788-7791`, verified bit-identical with `-I -B --check --test` + `aletheia audit-check --scripts` `r4_scripts_passed=1`); `r4_parity_policy` recorded (`STAGE1_VERDICT.json:603-610`). |
| **P2-7** | **CLOSED** | `helper_dirs=uhelp_cross[:4]` passed in dense (`:4442,4479`) and `inkling` (`:5817`); `metrics_inkling.json:463-476` confirms `helper_gain != rand_gain`. |
| **P2-8** | **CLOSED** | Within-pool `WORD_POOL_300` word & 4-char-stem uniqueness (`:2189-2195`, `R5_07c` `:7588-7592`) + single-token & offset parity across all `3` tokenizers (`:2266-2338`) + clean comments. |
| **P2-9** | **CLOSED** | Renamed to `bdec_residual_dist_ratio` / `sae_sparse_bdec_residual_dist_ratio` (`:3418,3440,3505,6797`) with explicit `[0=total collapse onto b_dec]` in `STAGE1_REPORT.md:46`. |
| **P2-10** | **CLOSED** | Replaced `hash(pkey)` with deterministic `zlib.crc32(pkey.encode("utf-8"))` (`:6006`); `0` `hash()` calls remain in `arm3e_verify.py`. |
| **P2-11** | **CLOSED** | Added `comm Peak (idx dist)` column (`:7114`, `STAGE1_REPORT.md:38-40`, `qwen_base` `L19 (1)`), ISO-8601 UTC `utc_start`/`utc_end` (`:383,6369-6447`), and `hf_snapshot_rev` SHAs across HF receipts. |

---

## 4. R2 Adversarial Hunt Findings (`0 P0 | 0 P1 | 2 P2`) & Cross-Check Notes

### `[P0]` Critical — None
### `[P1]` Significant — None

### `[P2]` Minor / Non-Blocking Observations (2)

| ID | File:Lines | Evidence & Mechanism | Impact | Recommended Fix |
|---|---|---|---|---|
| **P2-R2-1** | `arm3e_verify.py:3380-3386`; `PREREG_ARM3E.md:74,108` | **E2a synthetic ReLU sample counts differ from §3.3 prereg (`2400 / 1500` vs `2000 / 1000`).** `PREREG_ARM3E.md:74` (§3.3) specifies *"disjoint Train `N=2000` / Test `N=1000` samples"*, whereas `run_e2a_synthetic_relu_deadzone` draws `size=2400` Train / `size=1500` Test samples (`:3383-3386`) and §6.5 (`:108`) reconciled `k_topk` without updating `N`. | Minor prereg-text drift only. Train/Test remain disjoint independent seeded draws, and all E2a gates (`dead_mean_max_p=0.0 < 0.05`, `ratio=4.5 >= 3.0`, `TDT F1=0.9412`, `402.7x` FLOPs) and headline verdict are invariant. | Align `size=2000`/`size=1000` or note `2400/1500` in an append-only §6 clarification (preserving original 96-line prefix SHA). |
| **P2-R2-2** | `arm3e_verify.py:1842,4340-4364,4440-4484,4584,5777,5815-5866` | **`tokens_processed` omits single-layer Jacobian & `D3` probe forwards.** Dense stages record `int(adapter.tokens_processed)` (`:4584`), incremented only inside `WhiteboxAdapter.forward_trace` (`:1842`), omitting single-layer MLP `D3` probes (`:4346,4354`) and Jacobian perturbation passes (`:4440,4477`). Similarly, `inkling` (`:5777,5866`) omits `_compute_single_layer_jacobian_and_gains` passes (`:5815`). *(Router normalization: external review cited `metrics_siligemma2.json:2814` as an example, whereas `siligemma2` runs no Jacobian/D3 probes and counts `tokens_proc = sum(len(s) for s in all_seqs)` exactly at `:4920`; affected stages are `qwen_base`, `qwen_inst`, `gemma4`, `gemma4_had163`, and `inkling`.)* | Diagnostic-only telemetry denominator understatement (`energy_j_per_tok` is explicitly disclaimed via `UNCONTROLLED_LAPTOP_NOT_CLAIMED` and unused in `KG_3E_1..4` or `validate_nvml_receipt`). | Include probe-pass token counts or document `tokens_processed` as main full-forward token count. |

*(Router Cross-Check Notes: Normalized external citations `PREREG_ARM3E.md:63 -> :74` for §3.3 E2a `N=2000/1000` and `P2-R2-2` affected-stage scope above. Verified benign external note that `siliqwen2`/`siligemma2` write a diagnostic `l_cross` from Test `c->r` at `:4812,5130` while `derive_verdict_from_receipts` exempts them from `l_cross_selection_split` at `:6619` and never reads `m_sq["l_cross"]`/`m_sg["l_cross"]`. Confirmed `PREREG_ARM3E.md` §6 (`:98-108`) is strictly append-only with zero threshold relaxation — §6.3 matched `LT` drop is strictly tighter than the original disjunction — and all `37/37` R5 negative controls exercise real verifier rejection codes.)*

---

## 5. Verification Summary & Gate Status

- **R1 Remediation Closure:** `15/15` (`P1-1..4`, `P2-1..11`) verified **`CLOSED`**.
- **R2 Gate (`EXP-Q129` `0 P0 / 0 P1` bar):** **`PASS`** (`P0: 0 | P1: 0 | P2: 2`).
- **Stage-1 Headline Outcome (`PARTIAL_HONEST_MIXED_OR_OBSTRUCTION`, `overall_pass=false`, `N0`):** **CONFIRMED INVARIANT & HONEST** (`KG_3E_1=false`, `KG_3E_2=false`, `KG_3E_3=false`, `KG_3E_4=true`), with zero waivers and full bit-exact artifact/report/hash parity (`payload_sha256=ec744733c49eff18f216f372c6b4d6f62ceec769ce09173c7a6b1029176637e9`).
