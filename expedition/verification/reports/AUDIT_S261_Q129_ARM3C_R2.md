# Blinded External Re-Audit Report — Track S261 / EXP-Q129 Arm 3C (Round 2)

- **Target:** `track-s261-transverse-interpretability/arm3c_innercv_curl_and_crossfamily/` (read-only boundary: `track-s261-transverse-interpretability/PRIOR_ART_ADDENDUM_Q129_BOOST.md`; untouched sealed parent/sibling anchors verified)
- **Prior Report:** `verification/reports/AUDIT_S261_Q129_ARM3C_R1.md` (`sha256:0b943b690fbebf7444422d2cc9fcb6e6a627db9d8736320596cd72184e542d45`, `NEEDS-FIX`, `P0: 0 | P1: 1 | P2: 9`)
- **Audit Round:** `R2` (Independent Blinded External Re-Audit, `SOP-11` / `H4` non-Claude ML domain, strictly CPU-only / `0` GPU / `0` model weights)
- **Timestamp (UTC):** `2026-12-03T00:37:14Z`
- **Auditor Harness / Model:** `qwen` / `qwen4-max` (invoked via `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --prompt $HOME/.cache/aletheia-snaps/q129_3c_r2_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/q129_3c_r2_audit/qwen_r2.log --cwd $HOME/.cache/aletheia-snaps/q129_3c_r2_audit/r2 --timeout 1200 --scope systems`; `rc=0`, `elapsed=745.3s`, `models={'qwen4-max': 42}` with zero fallback, `41` assistant turns, `48` read-only tool calls [`read_file=33` across all `12/12` snapshot files including `arm3c_verify.py:1-6404` complete in `<=450L` slices, `grep_search=14`, `glob=1`], `0` shell/write/edit/delegation calls, `homing=ORBITING p_fail=0.26 score=+0.47 (0.2ms)`; `prompt_sha256=937b7606bdac81ce6d238e13df562b9bf87a6d3afa9c664e85160d51087570b8` [`92` lines, `9,393` B, `0` reviewer/vendor/tier/CLI names, `0` host paths outside snapshot], `raw_log_bytes=233684`, `raw_log_sha256=a51ae60c59b6e000290664ed2f39e3f24aef68ae49191d6c929caedbd6f7578e`, extracted critique saved to `scratch/BLIND_AUDIT_Q129_ARM3C_R2_QWEN.md` [`74` lines, `13,024` B, `sha256=f5cb2d7860a033d646191891a3052f6ddbe62b451f99332f2c20c8caf4eeb015`]; isolated read-only snapshot `$HOME/.cache/aletheia-snaps/q129_3c_r2_audit/r2/` `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, post-run snapshot-vs-target SHA-256 parity `100%`)
- **Audit Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 2` — **ALL `10/10` Round-1 findings (`P1-1` + `P2-1..9`) are verified `CLOSED`**. Two minor non-blocking `P2` observations remain: `R2-P2-1` vacuous `files_scanned=0` fields inside `VERIFICATION_ATTESTATION.json:45-58` due to top-level vs `summary` JSON key extraction, and `R2-P2-2` prereg-locked `KG_3C_3c` Holm on raw i.i.d. permutation `p` alongside co-logged `circ_shift_p` (`passing_geom_predictors=[]`, outcome-neutral). The router independently verified all code citations, JSON/SHA parity, `3x -I` bit-identical parity, `31/31` R5 controls, `--torch-selftest`, `audit-check` [`11/11` files, `0` findings], and parent/sibling anchors, normalizing minor line-offset differences in the external citation log. The honest Stage-1 verdict **`FAIL_INTEGRITY_OR_NULL_COLLAPSE` (`overall_pass=false`, `N0`, `KG_3C_1..3=FAIL`, `KG_3C_4=PASS`)** **STANDS**.)

---

## 1. Audited Snapshot SHA-256 Manifest (12 Files, `0` Weights / `.pt` / `.npy` / `.pyc` / ELF / Symlinks / CRLF)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `PRIOR_ART_ADDENDUM_Q129_BOOST.md` | 18 | 4,614 | `92304afda20e7a287d94b6eb65360b9e384b6f7f4b05142b7fdafb30183c2bc5` |
| `arm3c_innercv_curl_and_crossfamily/PREREG_Q129_ARM3C.md` | 108 | 21,061 | `259e9e1d9e22c550cab71d42ee9fb8f7bb678e5ee585917fd87811baf536a1a6` |
| `arm3c_innercv_curl_and_crossfamily/STAGE1_REPORT.md` | 128 | 13,068 | `2ae9d1b3d2aa3bbbaa5afc1fdac60a93e6605494679b19f3766deb0cb4a70ff9` |
| `arm3c_innercv_curl_and_crossfamily/STAGE1_VERDICT.json` | 2,362 | 78,287 | `fcdb10a2a6eefdfac5e190556313fe98d6449fb058be91d14bf20a1757d55119` |
| `arm3c_innercv_curl_and_crossfamily/VERIFICATION_ATTESTATION.json` | 166 | 4,928 | `96b89ea110ebea2283897c5a2226ea55e2f2e6d78daa9b912b223105d211b638` |
| `arm3c_innercv_curl_and_crossfamily/arm3c_verify.py` | 6,403 | 325,759 | `9e49aa4ae5cbe90c4f7214b107ac701024534d3fc4e496c2e1fd098f2c4610e4` |
| `arm3c_innercv_curl_and_crossfamily/metrics_c1_c2_gemma4.json` | 9,503 | 267,885 | `a7396b41a14fc894992faea1a19a981612275668fa1e683f52f3fdabed4bd4bf` |
| `arm3c_innercv_curl_and_crossfamily/metrics_c1_c2_qwen_base.json` | 9,502 | 273,145 | `20c49d722bf25ff17fd54a8cbcd4dddf0321f8e5c8c7c9a7b310b10750c451cf` |
| `arm3c_innercv_curl_and_crossfamily/metrics_c1_qwen_inst.json` | 9,160 | 264,398 | `221b44ab661b9065ff283bd5926dfe407f675838ea0aefd2a81d15dfc8385df1` |
| `arm3c_innercv_curl_and_crossfamily/metrics_c2_fit_bridges_cpu.json` | 5,003 | 166,413 | `73cf4b8b30db1d19a412743e18819f47909df983b444dbc94f13ddf0554ae0d2` |
| `arm3c_innercv_curl_and_crossfamily/metrics_c2_graft_gemma4_to_qwen.json` | 8,351 | 224,437 | `e57d2d2f0c5d548c3bcb8ea594b137876d7e664207bb9ab2f240451741bb2fef` |
| `arm3c_innercv_curl_and_crossfamily/metrics_c2_graft_qwen_to_gemma4.json` | 8,352 | 222,906 | `cad861193cf1a9f99e84898f50d2591a99619ed0c01aed8ffee31e107a03c97e` |
| **Parity:** Source-vs-snapshot SHA-256 (pre- & post-run) | 12 | — | `PARITY_OK` (`100%` match; `VERIFICATION_ATTESTATION.json` manifest `10/10` match) |

Sealed parent & sibling read-only anchors verified untouched:
- `PREREG_Q129.md`: `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55`
- `PRIOR_ART_AND_GAP_AUDIT_Q129.md`: `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c`
- `PRIOR_ART_ADDENDUM_Q129_BOOST.md`: `92304afda20e7a287d94b6eb65360b9e384b6f7f4b05142b7fdafb30183c2bc5`
- `arm3_real_llm_tomography/metrics_{gemma4,qwen_base,qwen_inst}.json`: `b0fcce96...`, `0a473e5a...`, `50aef85d...`
- `arm3b_platos_key_bridge/PREREG_Q129_ARM3B.md`: `5171059d...`

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated CPU Parity (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error` on `arm3c_verify.py`):**
  - `--check --test`: **PASS (`RCs=0/0/0`)**, **BIT-IDENTICAL** (`5,937` bytes, `sha256:68cc426a2f7a8b03221f513349509dab9bddf4717ccff4a24eaee75fd4f7b2cb`) — exact match with `VERIFICATION_ATTESTATION.json:60-89`.
  - `--cpu-selftest --check --test`: **PASS (`RCs=0/0/0`)**, **BIT-IDENTICAL** (`6,903` bytes, `sha256:edb322128e3f6de35c1e5057d7ccb5a103cd3af0a8ad152a6c846b02849c8557`) — exact match with `VERIFICATION_ATTESTATION.json:90-104`.
  - `cpu_selftest.status: "PASS"` (`anchors_verified: 8`, `c1_prompts_per_task: 32`, `c2_corpus_meta`: `entity_disjoint_verified: true`, `strict_surface_entity_target_disjoint_verified: true`, `cross_split_{entity,target,surface,stem}_overlaps: 0/0/0/0`, `n_train/val/test_prompts: 480/96/128`, `n_swap_pairs: 64 [32/32]`, `c2_split_tok_counts: {train: 4440, val: 928, test: 1120}`, `c2_depth_map_gemma4_len: 28`, `c2_depth_map_unique: 28`, `rand_orth_qr_resid: 0.0`, `schur_idempotence_err: 0.0`, `sym_skew_ratio: 0.0`, `hygiene_scanned_files: 11`).
  - `check.check_integrity_pass: true`, `overall_pass: false`, `scientific_outcome: "FAIL_INTEGRITY_OR_NULL_COLLAPSE"`, `novelty_tag: "N0"`, `kill_gates: {KG_3C_1: false, KG_3C_2: false, KG_3C_3: false, KG_3C_4: true}`, `payload_sha256: 1cc941b1c44120370baebdd322cac29337afade62a1e00b0cf66dce1f68d14dc`, `verdict_sha256: fcdb10a2a6eefdfac5e190556313fe98d6449fb058be91d14bf20a1757d55119`, `report_sha256: 2ae9d1b3d2aa3bbbaa5afc1fdac60a93e6605494679b19f3766deb0cb4a70ff9`.
  - `test.all_passed: true`, **`n_controls: 31`** (`R5_01`..`R5_26b`, every named fail-closed error code verified).
- **Synthetic Tiny CPU Torch Self-Test (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B arm3c_verify.py --torch-selftest`):**
  - **PASS (`rc=0`)**: `mock_c1_max_kl_cap: 0.149854`, `mock_c2_tomo_depths: 6`, `mock_c2_fit_depths: 6`, `mock_c2_extract_q_depths: 6`, `mock_c2_val_depth: 4`, `mock_c2_tokens_graft: 11780`.
- **Static & Host-Hygiene Audit (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s261-transverse-interpretability/arm3c_innercv_curl_and_crossfamily --scripts --safety-scan --include-host-hygiene --strict-ancestors`):**
  - **PASS (`0` findings)**: `files_scanned: 11`, `py_files_scanned: 1`, `json_files_scanned: 8`, `crlf_count: 0`, `pycache_count: 0`, `leak_count: 0`, `syntax_error_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `json_error_count: 0`, `ancestor_permission_findings_count: 0` (`checked_dirs: 7`), `safety_scan.clean: true` (`finding_count: 0`), `symlink_count: 0`, `/tmp/q129_arm3c_staging*` zero leftovers.

---

## 3. R1 Remediation Closure Verification (`10/10 CLOSED`)

| R1 ID | Status | Verified Code / Receipt Evidence (`file:lines`) | Cross-Check Result |
| :--- | :---: | :--- | :--- |
| **P1-1** | **CLOSED** | `_normalize_surface_stem` (`arm3c_verify.py:1607-1632`); `assert_strict_disjointness` (`:1635-1710`, 8 fail-closed checks: text, entity-key, normalized entity, target/foil, cross-role entity<->target, global surface word, morphological stem, and whole-word prefix `len>=4`); `build_c2_crossfamily_corpus` (`:1713-2048`); `R5_20a..R5_22` (`:6223-6247`); assembly check (`:5150-5156`); `STAGE1_VERDICT.json` `c2_corpus_disjointness`; `metrics_c2_fit_bridges_cpu.json` + extraction receipts (`split_tok_counts={train: 4440, val: 928, test: 1120}`). | Independent corpus check confirmed `0` exact/stem/entity/target/whole-word-prefix overlaps across `Train(480)/Val(96)/Test(128)`; 4-char initial substrings (`gree`: Greece/green, `scot`: Scott/Scotland, `fran`: Frank/France, `plat`: plate/Plato) are unrelated distinct lexemes. |
| **P2-1** | **CLOSED** | `run_stage_via_isolated_worker` (`arm3c_verify.py:4767-4857`) wraps GPU stages in `host_resource_guard.py --exec --min-mem-gib 5 --require-gpu-idle --timeout-seconds 900`, verifies `guard_env_active is True` and parent post-exit `nvidia-smi < 50 MiB`; `_validate_stage_runtime_and_nvml` (`:4907-4966`) enforces `guard_invoked`, `guard_env_active`, `guard_min_mem_gib`, `guard_require_gpu_idle`, `alloc=0`, `post_exit_mib`; `R5_23_guard_not_invoked` (`:6250-6252`). | All `5` GPU receipts log `guard_invoked=true`, `guard_env_active=true`, `guard_min_mem_gib=5`, `guard_require_gpu_idle=true`, `post_teardown_allocated_bytes=0`, `post_teardown_nvidia_smi_mib=2.0`. |
| **P2-2** | **CLOSED** | `run_r5_tests` docstring updates `18 -> 31` (`arm3c_verify.py:6097-6098`), executes `31` non-vacuous controls (`:6115-6272`) + `require(len(results) == 31)` (`:6272`); `VERIFICATION_ATTESTATION.json` (`1-166`) records `10/10` artifact SHAs + `3x -I` parity + `31/31` R5 + `--torch-selftest`. | `3x -I` stdout SHA-256s (`68cc426a...`, `edb32212...`) and `10/10` artifact SHAs match `VERIFICATION_ATTESTATION.json` byte-for-byte. (Supplementary `audit_check` block has minor schema-nesting nit `R2-P2-1`.) |
| **P2-3** | **CLOSED** | `_orthogonalize_against_span` (`arm3c_verify.py:3183-3205`) uses thin QR (`diag_r > 1e-12*max`) + 2-pass MGS; Part C1 (`:3405-3417`) enforces `abs(dot(r_vec, av/norm)) < 1e-11` (`RAND_ORTH_RESIDUAL`). | `cpu_selftest` reports `rand_orth_qr_resid: 0.0`. |
| **P2-4** | **CLOSED** | `_unit_vec_checked` (`arm3c_verify.py:3208-3222`) raises `NON_FINITE_STEER_VEC` / `DEGENERATE_STEER_VEC` (zero `q_unsup[0]` fallback anywhere); C1 loop (`:3409,3431-3437`) tracks `degenerate_direction_count`; `R5_24a/b` (`:6255-6256`). | All `3` C1 receipts log `degenerate_direction_count=0`. |
| **P2-5** | **CLOSED** | `OBLIQUE_RANKS=(8,16,32,64,128)` (`arm3c_verify.py:158`), `compute_real_schur_oblique_projector` (`:2232-2292`) rejects `k_eff >= m`; `fit_crossfamily_layer_bridges` (`:3950-3991`) enforces `rank_k_eff < m_eff` and logs `subspace_ridge_256d` separately; assembly (`:5165-5174`) & `R5_25` (`:6259-6261`) reject `k_eff >= m_eff`. | Fit receipt has `112/112` entries (`28` layers x `2` directions x `2` token modes / diagnostics) with `rank_k_eff=128`, `m_eff=256`, `strict_k_lt_m=True`; `256D subspace-ridge (k=m=256)` logged separately (`0.889035`/`0.510425` vs strict `k<m` `P_obl` `0.879966`/`0.508584`; `STAGE1_REPORT.md:25,70-71`). |
| **P2-6** | **CLOSED** | `_decode_nvml_throttle_mask` (`arm3c_verify.py:697-705`) + `NVML_DOC_THROTTLE_BITS`/`0x1FF` (`:170-181`); `NvmlEnergyMonitor` (`:708-987`) tracks `_mem_ok`/`_mem_fail` and gates `telemetry_complete`; `validate_nvml_telemetry_bounds` (`:990-1046`) re-decodes mask and requires `nvml_mem_fail_cnt == 0`; `R5_26a/b` (`:6264-6270`). | All `5` GPU receipts log `nvml_mem_fail_cnt=0`, `nvml_throttle_fail_cnt=0`, `nvml_poll_fail_cnt=0`, mask `0x404` -> `['SwPowerCap']` + undoc `0x400`. |
| **P2-7** | **CLOSED** | `read_regular_bytes_nofollow` (`arm3c_verify.py:304-337`) verifies `O_NOFOLLOW` ancestor chain + leaf, `S_ISREG` pre/post, `st_ino`, `st_dev`, `st_size == len(data)`, and `st_mtime_ns`. | Verified directly in source; `atomic_write_bytes_nofollow` (`:340-377`) + `R5_19` (`:6215-6220`) sound. |
| **P2-8** | **CLOSED** | `spearman_circ_shift_p` (`arm3c_verify.py:2412-2430`), `compute_autocorr_hac_and_block_boot` (`:2433-2494`), `compute_depth_corr_autocorr_adjusted` (`:2497-2610`); `mknn_crossover` (`:5328-5385`) logs only `circ_shift_p`, `block_perm_p`, `hac_p`, `hac_n_eff`, and `CBB/MBB 95% CIs` (0 raw i.i.d. `p`). | Cross-check confirmed `0` `raw_p`/`iid` keys in `mknn_crossover` (`G->Q`: `rho=-0.479048`, `circ_p=0.107143`; `Q->G`: `rho=-0.396774`, `circ_p=0.250000`; `STAGE1_REPORT.md:100-101`). |
| **P2-9** | **CLOSED** | `analytical_dofs_pinned` (`STAGE1_VERDICT.json`, `arm3c_verify.py:5547-5553`) pins `c1_depth_pooling_rule`, `val_depth_selection_objective` (`:4485-4490`), `delta_r2_obl_proc_definition` (`:5440`), `oblique_rank_constraint`, `c2_corpus_disjointness_policy`; `STAGE1_REPORT.md:20,25` uses `"Closes Arm 3 R2 P2"`. | Verified across `arm3c_verify.py`, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md`. |

---

## 4. Enumerated R2 Findings (`P0: 0 | P1: 0 | P2: 2`)

### `[P0]` Critical — None
No integrity breach, fabricated receipt, corpus leak, test-fold selection leak, weight/host-path leak, or `--check`/`--test` parity mismatch was found.

### `[P1]` Significant — None
All `10/10` R1 findings (`P1-1` + `P2-1..9`) are closed cleanly with zero regressions.

### `[P2]` Minor / Attestation & Future Prereg Hardening (2 Observations)

| ID | File:Lines | Evidence & Cause | Impact | Recommended Action |
| :--- | :--- | :--- | :--- | :--- |
| **R2-P2-1** | `VERIFICATION_ATTESTATION.json:45-58` | **Vacuous supplementary `audit_check` summary counters.** `VERIFICATION_ATTESTATION.json:45-58` records `"passed": true` with `"files_scanned": 0`, `"json_files_scanned": 0`, `"py_files_scanned": 0` because the attestation generator queried those keys at top level rather than inside `audit-check --json`'s `"summary"` object. | Attestation-JSON formatting nit only: `KG_3C_4` relies on `audit_arm_workspace_hygiene` (`arm3c_verify.py:538-608`, `require(scanned > 0)`, `STAGE1_VERDICT.json` `scanned_files: 11`), and the router independently ran `aletheia audit-check` confirming `files_scanned: 11, py_files_scanned: 1, json_files_scanned: 8, findings: 0`. | When regenerating attestations in future arms, read `summary.files_scanned`, `summary.py_files_scanned`, and `summary.json_files_scanned` (or attach raw `audit-check --json` `summary`). |
| **R2-P2-2** | `arm3c_verify.py:5447-5460`; `PREREG_Q129_ARM3C.md` §4 (`KG_3C_3c`) | **`KG_3C_3c` Holm family uses raw i.i.d. permutation `p` (prereg-locked, outcome-neutral).** `arm3c_verify.py:5447-5460` feeds `spearman_perm_test` (`:2383`) into `holm_bonferroni` across `28` autocorrelated depths while co-logging `spearman_circ_shift_p` (`STAGE1_REPORT.md:107-128`). Matches locked `PREREG §4` literally (`B=2,000` layer perms). | Zero impact on R1 closure (`P2-8` scoped to `mKNN`) and zero impact on verdict (`passing_geom_predictors=[]` even under raw `p`). | In future preregistrations, anchor 28-depth correlation Holm corrections directly on `circ_shift_p` / NW-HAC `p` rather than i.i.d. permutation `p`. |

*(Router Cross-Check Note: Minor 1–12 line citation offsets in `scratch/BLIND_AUDIT_Q129_ARM3C_R2_QWEN.md` vs on-disk lines — e.g., `R5_20a..R5_26b` at `arm3c_verify.py:6223-6270`, `require(len==31)` at `:6272`, `R5_19` at `:6215-6220`, `STAGE1_REPORT.md` `KG_3C_4` at `:23`, R1 pin at `:25`, `256D` ref at `:70-71`, `mKNN` at `:100-101` — were normalized and verified directly above.)*

---

## 5. Final Verification Matrix & Summary

| Check / Gate | Outcome | Exact Numbers / Evidence |
| :--- | :---: | :--- |
| Blinded External `qwen4-max` R2 Audit | **PASS** | `rc=0`, `745.3s`, `0` fallback, `48` RO calls, `12/12` files (`arm3c_verify.py:1-6404` complete); `10/10` R1 `CLOSED`; `P0=0 \| P1=0 \| P2=2` |
| `3x -I` `--check --test` & `--cpu-selftest` | **PASS** | `RCs=0/0/0`, bit-identical (`68cc426a...` / `edb32212...`), `31/31` R5 controls PASS |
| `--torch-selftest` (CPU-only) | **PASS** | `rc=0`, `mock_c1_max_kl_cap=0.149854`, `mock_c2_val_depth=4`, `mock_c2_tokens_graft=11780` |
| `aletheia audit-check` (target) | **PASS** | `11` files (`1` `.py`, `8` `.json`), `0` safety/leak/bare-assert/CRLF/symlink/`__pycache__`/ancestor findings |
| Sealed Parent / Sibling Anchors | **PASS** | `PREREG_Q129.md` (`6bde60c6...`), `PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b...`), `PRIOR_ART_ADDENDUM_Q129_BOOST.md` (`92304afd...`), `arm3_*`, `arm3b_prereg` unchanged |
| Honest Stage-1 Scientific Outcome | **STANDS** | `FAIL_INTEGRITY_OR_NULL_COLLAPSE` (`overall_pass=false`, `N0`, `KG_3C_1..3=FAIL`, `KG_3C_4=PASS`; leak-free C2 `G->Q`/`Q->G` `sR` `0.1956`/`0.1938`, `W_lin` `0.9292`/`0.6630`, strict `k<m` `P_obl` `0.8800`/`0.5086`, `mKNN` vs swap `rho=-0.479`/`-0.397` [`circ_p=0.1071/0.2500`]) |
