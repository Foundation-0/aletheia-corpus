# Blinded External Re-Audit Report — Track S261 / EXP-Q129 Arm 3D (Round 2)

- **Target:** `track-s261-transverse-interpretability/arm3d_whitened_platos_key/` (`3`-architecture Whitened/ZCA Procrustes & Readout-Weighted Alignment: `Qwen2.5-1.5B` $\leftrightarrow$ `Gemma-4-E2B` $\leftrightarrow$ `Inkling-2-Mini`; `SmolLM2` skipped, `N0`)
- **Prior Report:** `verification/reports/AUDIT_S261_Q129_ARM3D_R1.md` (`sha256:d031fc4c4347f000d7537a19989d53ff0349e5f7b5edd13bd05ff555dece8f5d`, `NEEDS-FIX`, `P0: 0 | P1: 2 | P2: 8`)
- **Audit Round:** `R2` (Independent Blinded External Re-Audit, `SOP-11` / `H4` non-Claude ML domain, strictly CPU-only / `0` GPU / `0` model weights)
- **Timestamp (UTC):** `2026-12-03T01:57:16Z`
- **Auditor Harness / Model:** `opencode` / `opencode-go/glm-5.3` (invoked via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli opencode --model opencode-go/glm-5.3 --prompt $HOME/.cache/aletheia-snaps/s261_arm3d_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/s261_arm3d_audit/opencode_r2.log --cwd $HOME/.cache/aletheia-snaps/s261_arm3d_audit/r2 --timeout 1200 --scope systems`; `rc=0`, `elapsed=660.8s`, `21` steps, `37` read-only tool calls [`22` `read`, `1` `grep`, `14` read-only `shell` inspection/hash/math checks], `0` errors, `0` file writes, `homing=ORBITING p_fail=0.18 score=+0.63 (0.3ms)`; `prompt_sha256=9bb29d8258ba8993ad91cdb53f7077c1c50b955b558fe7b486fd2b2ea52bc366` [`6,196` B, `0` auditor model/vendor/tier/CLI names, `0` host home paths], `raw_log_bytes=1059018`, `raw_log_sha256=25a2526db163e83b1fc9fbc63ba69c8895206206c39ce77691b080757130f131`, extracted critique saved to `scratch/BLIND_AUDIT_Q129_ARM3D_R2_OPENCODE.md` [`94` lines, `15,145` B, `sha256=347612a8ff0752b6b14c421dcdadac15633ccb393989651e640bd7e1dc6236a9`]; isolated read-only snapshot `$HOME/.cache/aletheia-snaps/s261_arm3d_audit/r2/` `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, pre/post `diff -r` parity `100%`)
- **Audit Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 2` — **ALL `10/10` Round-1 findings (`P1-1..2` + `P2-1..8`) are verified `CLOSED`**. Two non-blocking `P2` provenance/defense-in-depth observations remain: `R2-P2-1` PREREG lock-timestamp / receipt wall-clock provenance gap, and `R2-P2-2` asymmetric depth-row length checks in `assemble_verdict_from_receipts` for `per_depth_graft` / `pair_alignments` alongside unpinned `_resolve_hf_snapshot` weight SHAs. The router independently verified all code citations, JSON/SHA parity, `3x -I` bit-identical parity, `30/30` R5 controls, `--cpu-selftest --torch-selftest`, `audit-check` [`12` files, `r4_scripts_passed=1`, `0` findings], and all `8` parent/sibling anchors. The honest Stage-1 scientific verdict **`FAIL_INTEGRITY_OR_NULL_COLLAPSE` (`overall_pass=false`, `N0`, `KG_3D_1=FAIL`, `KG_3D_2=PASS`, `KG_3D_3=FAIL`, `KG_3D_4=PASS`)** **STANDS**.)

---

## 1. Audited Target & Anchor SHA-256 Manifest (12 Target Files + 8 Untouched Anchors)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `arm3d_whitened_platos_key/PREREG_Q129_ARM3D.md` | 117 | 25,233 | `30641d12c8d05af9724da4ed960e37b6d498d3d74dc386ad849559f8b9c8a844` |
| `arm3d_whitened_platos_key/STAGE1_REPORT.md` | 147 | 13,970 | `35cb152ba2fc16de8b5d7068b0e220c4bd29550209f10a09c01f594e96ffb2f9` |
| `arm3d_whitened_platos_key/STAGE1_VERDICT.json` | 6,712 | 249,578 | `86aec61ed3db94b9635e4cf7386e5edc9e8312ff9b62d6128b7700584a02ef2c` |
| `arm3d_whitened_platos_key/arm3d_verify.py` | 6,543 | 318,241 | `c05a17984d85ff470310da1d6c4a74a68785f6ed642d66b2a42adf2d8b904edb` |
| `arm3d_whitened_platos_key/metrics_extract_gemma4.json` | 196 | 3,910 | `1b407e3aa5cc59e3d9b2729e33bd94f063ea310b74e28082fd14f3e826834c79` |
| `arm3d_whitened_platos_key/metrics_extract_inkling.json` | 175 | 3,748 | `948a113c049bf12749e553a4fac410bd4d05c7051c0bde5c8ca931977d4c6154` |
| `arm3d_whitened_platos_key/metrics_extract_qwen_base.json` | 196 | 3,899 | `a0a6c3af1c06cd01b42f507e3c8c66f8f98c8c48174bf0ab01b202368486aed1` |
| `arm3d_whitened_platos_key/metrics_fit_bridges_cpu.json` | 14,157 | 492,355 | `cbf5d7566f7d8372faa4073dc91a4bda51bdab69ab7df8d199df8fd5f65dfd7f` |
| `arm3d_whitened_platos_key/metrics_graft_into_gemma4.json` | 3,911 | 115,776 | `3c9b622f35b1f9388d7586c0b72a0301516522793426c620418273b11d38d19c` |
| `arm3d_whitened_platos_key/metrics_graft_into_inkling_from_gemma4.json` | 1,408 | 40,947 | `a2790a148720a04ab2895dc7665659c526dbd89a64f9a9455cb4ebcc52a0c8b5` |
| `arm3d_whitened_platos_key/metrics_graft_into_inkling_from_qwen.json` | 1,408 | 40,997 | `8108465004814bd6e79091a4fc6c1e6f51af7c1e2a907a85f7e4501c02d35619` |
| `arm3d_whitened_platos_key/metrics_graft_into_qwen.json` | 3,911 | 116,644 | `85bc71d1eefb2d35b5fcb76d40431fb171a6071c9d1b123975bb6ee40ce026ac` |
| **Snapshot Parity:** Pre- and post-audit `diff -r` vs target | 12 | — | `POST_RUN_SNAPSHOT_PARITY_OK` (`100%` match) |

Untouched parent and sibling read-only anchors (`track-s261-transverse-interpretability/`, verified via `sha256sum`):
- `PREREG_Q129.md`: `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55`
- `PRIOR_ART_AND_GAP_AUDIT_Q129.md`: `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c`
- `PRIOR_ART_ADDENDUM_Q129_BOOST.md`: `92304afda20e7a287d94b6eb65360b9e384b6f7f4b05142b7fdafb30183c2bc5`
- `arm3_real_llm_tomography/STAGE1_VERDICT.json`: `3f30dfb431a8761103d9074519b5897971d944e44ab65de12820d1edae62b679`
- `arm3b_platos_key_bridge/PREREG_Q129_ARM3B.md`: `5171059dbb90124633850b36e66735030c30092e816945034a320a12fca9418d`
- `arm3b_platos_key_bridge/STAGE1_VERDICT.json`: `42fffb12ec222bd25bfb0e7077e917e313283f76004ee6b2403315cf4bb1f576`
- `arm3c_innercv_curl_and_crossfamily/PREREG_Q129_ARM3C.md`: `259e9e1d9e22c550cab71d42ee9fb8f7bb678e5ee585917fd87811baf536a1a6`
- `arm3c_innercv_curl_and_crossfamily/STAGE1_VERDICT.json`: `fcdb10a2a6eefdfac5e190556313fe98d6449fb058be91d14bf20a1757d55119`

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated CPU Parity (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3` in `-I -B`, `-I -O -B`, and `-I -B -W error` on `arm3d_verify.py --check --test`):**
  - **PASS (`RCs=0/0/0`)**, **BIT-IDENTICAL** across all three modes (shell `printf '%s'` `5,816` B `sha256:bada0e9930c9d372cdbb489326eb0bbe668aebdb63204aa093b24ae3c7ae3211`; `aletheia audit-check --scripts arm3d_verify.py` exact stdout `5,817` B `sha256:038b58a6612b6722a05ceb75565cb0261e29752661350d10e602512d3cdfb790`).
  - `check.check_integrity: "PASS"`, `overall_pass: false`, `scientific_outcome: "FAIL_INTEGRITY_OR_NULL_COLLAPSE"`, `kill_gates: {KG_3D_1: false, KG_3D_2: true, KG_3D_3: false, KG_3D_4: true}`, `payload_sha256: 4f814b682e5ae8d8c051bdba7b2b27bde508ee81c480e8c18523d2d181cdd4ff`, `verdict_sha256: 86aec61ed3db94b9635e4cf7386e5edc9e8312ff9b62d6128b7700584a02ef2c`, `report_sha256: 35cb152ba2fc16de8b5d7068b0e220c4bd29550209f10a09c01f594e96ffb2f9`.
  - `test.all_passed: true`, **`30/30` R5 controls PASS** (`R5_01_json_dup_key`..`R5_09a/b/c`..`R5_16a/b/c`..`R5_19a/b`, `R5_20_null_collapse_classification`, `R5_21a/b/c`, `R5_22_incomplete_inkling_graft_methods`).
- **CPU & Synthetic Torch Self-Tests (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B arm3d_verify.py --cpu-selftest --torch-selftest`):**
  - **PASS (`rc=0`)**: `ast_findings: 0`, `corpus_split_tokens: {train: 5145, val: 965, test: 1115}` (`7,225` aligned tokens total), `prereg_sha256: 30641d12...`, `synthetic_theorem: {r2_sr: 0.107167, r2_white: 0.994, r2_ridge: 0.990598, closure: 1.003851}`, `torch_selftest: "PASS"` (`mock_dims: {qwen_base: 24, gemma4: 24, inkling: 36}`, `pairs_verified: 6`, `fisher_and_pullback_verified: true`, `staging_cleaned: true`).
- **Static, R4 & Host-Hygiene Audit (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check ... --scripts arm3d_verify.py --safety-scan --include-host-hygiene --strict-ancestors --json`):**
  - **PASS (`0` findings)** on target (`files_scanned: 12`, `py_files_scanned: 1`, `json_files_scanned: 9`, `r4_scripts_checked: 1`, `r4_scripts_passed: 1`, `stdout_bit_identical: true`, `crlf_count: 0`, `pycache_count: 0`, `leak_count: 0`, `syntax_error_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `json_error_count: 0`, `ancestor_permission_findings_count: 0` across `7` checked dirs, `safety_findings_count: 0`, `symlink_count: 0`) and **PASS** on staged snapshot (`files_scanned: 12`, `0` findings).

---

## 3. R1 Remediation Closure Verification (`10/10 CLOSED`)

| R1 ID | Status | Verified Code & Receipt Evidence (`file:lines`) | Independent Cross-Check |
| :--- | :---: | :--- | :--- |
| **P1-1** | **CLOSED** | `build_arm3d_corpus` enforces `train=420 / val=80 / test=96` prompts & `64` swaps (`arm3d_verify.py:2161-2163`) and invokes `verify_corpus_strict_disjointness` (`:2159`, `:2188-2255`), checking normalized texts (`:2220`), raw entities (`:2222`), targets/foils (`:2224`), entity-target union (`:2226`), IOI places/objects (`:2228-2230`), `general_prose` content words (`:2241`, `CORPUS_PROSE_CONTENT_LEAK`) & stems (`:2243`, `CORPUS_PROSE_STEM_LEAK`), tracked-in-prose (`:2248-2250`), and cross-split tracked pools (`:2254-2255`). `R5_09a/b/c` (`:6243-6283`) test raw target, prose target, and prose content leaks fail-closed. | Confirmed `0` `general_prose` content-word overlaps (`tr&va=0, tr&te=0, va&te=0`); all extract receipts log `split_tok_counts={train:5145, val:965, test:1115}`, `strict_global_prose_disjoint_verified: true`. |
| **P1-2** | **CLOSED** | `select_inkling_unembed_row_plan` (`:3485-3526`), `compute_unembed_gram_from_row_unpacker` (`:3529-3592`), and `verify_inkling_unembed_row_coverage` (`:3460-3482`) deterministically union `16,384` strided rows with all `876` active corpus token rows (`849` extra rows outside strided chunks, `17,233` unique total, zero duplicates), plus `R5_21a/b/c` (`:6394-6431`). | `metrics_extract_inkling.json:155-162` confirms `mode="strided_plus_active_corpus_union"`, `rows_total=17233`, `strided_rows=16384`, `active_corpus_tokens=876`, `extra_corpus_rows=849`, `all_active_corpus_covered=true`; `R5_21c` max diff `6.66e-16 < 1e-12`. |
| **P2-1** | **CLOSED** | `PREREG_Q129_ARM3D.md:55` states `{0, 2, 4, ..., 22, 25, 27, ..., 47}` (explicitly noting parity shift at `i = 12`); `PREREG:68` documents column-vector `y = W x` vs row-major `X @ W^T`; `PREREG:29` lists post-R1-fix Arm 3C `STAGE1_VERDICT.json` SHA `fcdb10a2a6eefdfac5e190556313fe98d6449fb058be91d14bf20a1757d55119`. | Exact match with `arm3d_verify.py:109` (`ARM3C_VERDICT_SHA256`), `metrics_extract_inkling.json:73-98` (`layer_map`), and on-disk Arm 3C verdict SHA-256. |
| **P2-2** | **CLOSED** | `read_regular_bytes_nofollow` (`:345-378`) checks pre/post `S_ISREG` (`:358,367`) and `st_ino`, `st_dev`, `st_size == len(data)`, `st_mtime_ns` (`:368-375`). `atomic_write_bytes_nofollow` (`:381-413`) calls `os.replace` (`:410`) followed by `os.fsync(dir_fd)` (`:411`). | Verified directly in source. |
| **P2-3** | **CLOSED** | `decode_nvml_throttle_mask` (`:842-851`) decodes `0x1FF` bits (`NVML_THROTTLE_BIT_NAMES`) and flags `unknown_bits_hex`; `NvmlEnergyMonitor` tracks `_mem_ok`/`_mem_fail` (`:874-875`) and gates `telemetry_complete` (`:1059-1060`); `validate_nvml_receipt` enforces `nvml_mem_fail_cnt == 0` and bit-decode parity (`:1106-1121`); `R5_16a/b/c` (`:6320-6331`). | All `7/7` GPU receipts record `nvml_mem_fail_cnt=0`, `nvml_throttle_mask_hex="0x404"`, `nvml_throttle_reasons=["sw_power_cap"]`, `nvml_throttle_unknown_bits_hex="0x400"`, `nvml_throttle_has_unknown_bits=true`. |
| **P2-4** | **CLOSED** | `GRAFT_METHODS_INKLING = GRAFT_METHODS_FULL` (`:200`, `6/6` methods `:192-199`); `_graft_inkling_recipient_core` executes all `6` methods across `24` depths in batches (`:4524-4820`); `assemble_verdict_from_receipts` (`:5022-5026`) and `R5_22` (`:6433-6436`) reject incomplete method lists (`INCOMPLETE_GRAFT_METHODS`). | Both `metrics_graft_into_inkling_from_qwen.json` and `metrics_graft_into_inkling_from_gemma4.json` verify `6/6` methods x `24` depths (`48` stratified Test prompts, `32` swaps). |
| **P2-5** | **CLOSED** | `cca_reg_mean`, `cca_reg_top16_mean`, and `cca_reg_eff_rank` emitted at `:3120-3123,3266-3268`, documented in `PREREG_Q129_ARM3D.md:86`, and summarized at `:5117-5118,5137-5138`. | Verified across all `6 x 24` rows in `metrics_fit_bridges_cpu.json` and `STAGE1_VERDICT.json`. |
| **P2-6** | **CLOSED** | `assemble_verdict_from_receipts` derives all `5` `KG_3D_4` flags dynamically from `stage_telemetry` (`:5440-5454`) plus `hyg["passed"]` & `len(unlisted_files) == 0`; `audit_arm_workspace_hygiene` includes `len(unlisted_files) == 0` in `passed` (`:722`); `R5_19b` (`:6372-6378`). | Verified in `arm3d_verify.py` and `STAGE1_VERDICT.json` (`scanned_files=12`, `unlisted_files=[]`, `passed=true`). |
| **P2-7** | **CLOSED** | `render_stage1_report` generates explicit `Clause 1a Breakdown` prose (`:5606-5625`), rendered in `STAGE1_REPORT.md:64`. | Verified `STAGE1_REPORT.md:64` names `layer_perm_white_null` on `4/6` pairs (`gemma4_to_qwen`, `qwen_to_gemma4`, `inkling_to_qwen`, `qwen_to_inkling`; `Holm p = 0.0346..0.0728`), matching `STAGE1_VERDICT.json`. |
| **P2-8** | **CLOSED** | Section 5 banner (`arm3d_verify.py:1786`) updated to `7,225 Aligned Tokens`; zero occurrences of stale `7,251` remain; parity and `audit-check` receipts independently attested. | Verified `rg "7,251\|7251"` returns `0` matches and `5145 + 965 + 1115 = 7225`. |

---

## 4. Enumerated R2 Findings (`P0: 0 | P1: 0 | P2: 2`)

### `[P0]` Critical — None
Zero fabricated metrics, zero Train/Val/Test leaks, zero Test-fold hyperparameter selection, zero target-to-donor hidden leakage, zero weight/host-path leaks, and zero `--check`/`--test` parity defects.

### `[P1]` Significant — None
All `10/10` R1 findings (`P1-1..2`, `P2-1..8`) are verified `CLOSED` with zero regressions.

### `[P2]` Minor / Provenance & Verifier Hardening (2 Observations)

| ID | File:Lines | Evidence & Mechanism | Impact | Recommended Action |
|---|---|---|---|---|
| **R2-P2-1** | `PREREG_Q129_ARM3D.md:4,102`; stage receipts | **PREREG lock timestamp & receipt wall-clock provenance gap.** `PREREG_Q129_ARM3D.md:4` retains the initial Round-0 UTC lock timestamp `2026-12-02T19:16:00Z`, whereas the R1-fix remediation updated `PREREG_Q129_ARM3D.md` (`18:36:01-0600` = `2026-12-03T00:36:01Z`) prior to rerunning `arm3d_verify.py` (`18:43:54-0600`) and all `8` stages (`18:45:28..19:39:48-0600`), and stage receipts store `elapsed_s` without embedded UTC start/end timestamps. | Documentation/provenance nit only: content SHA-256 (`30641d12...`) is pinned across all `8` receipts and verdict, preserved mtimes strictly order `PREREG` before code/execution, and the Stage-1 outcome is an honest negative (`KG_3D_1=FAIL`, `KG_3D_3=FAIL`). | In future arms/amendments, record an explicit R1-fix amendment timestamp in `PREREG` and embed UTC ISO-8601 start/end timestamps inside every stage receipt. |
| **R2-P2-2** | `arm3d_verify.py:5018-5028,5068,5184,5218-5224,5300,1186-1190` | **Asymmetric depth-row length validation in `assemble_verdict_from_receipts` & unpinned snapshot weight SHA.** `:5068` enforces `len(rows) == n_depths` (`24`) on `pair_bridges[pkey]`, whereas `per_depth_graft` (`:5184`) and `pair_alignments` (`:5218,5300`) are iterated/averaged without explicit `require(len(...) == n_depths)` guards (only optional `swap_top1_all` at `:5232` checks `== n_depths`). Additionally, `_resolve_hf_snapshot` (`:1186-1190`) picks `cands[-1]` without logging the local model snapshot revision/weight SHA in extraction receipts. | Pure defense-in-depth hardening gap: all delivered receipts in this run were verified at exact `24/24` depths across all `6` pairs (`fit` and `graft`), and `run_check` checks byte-canonical verdict parity against `STAGE1_VERDICT.json`. | Add `require(len(pdg) == n_depths)` and `require(len(al_rows) == n_depths)` inside `assemble_verdict_from_receipts`, and record resolved HF snapshot commit/config SHA in extraction receipts. |

*(Router Cross-Check Note: Independent recomputation in `scratch/BLIND_AUDIT_Q129_ARM3D_R2_OPENCODE.md` confirmed bit-exact agreement on `qwen_to_gemma4` vs `layer_perm_white_null` [`hac_p=0.058560`, `block_ci=[0.066183, 0.881939]`, `block_perm_p=0.006497`], `gemma4_to_qwen` `sR`-vs-`W_white` KL bootstrap [`mean=2.317787`, `ci_lo=2.073320`, `p=0.0005`, `holm_p=0.003`], `mknn_raw` vs `sR negKL` [`rho=-0.521418`], and `cka_readout_pullback` vs `W_white negKL` [`rho=0.657391`], all verified against `STAGE1_VERDICT.json`.)*

---

## 5. Final Verification Matrix & Honest Scientific Summary

| Check / Gate | Outcome | Exact Numbers / Evidence |
| :--- | :---: | :--- |
| Blinded External `opencode-go/glm-5.3` R2 Audit | **PASS** | `rc=0`, `660.8s`, `21` steps, `37` RO calls (`22` `read`, `1` `grep`, `14` RO `shell`), `0` errors/writes; `10/10` R1 `CLOSED`; `P0: 0 \| P1: 0 \| P2: 2` |
| `3x -I` `--check --test` (`B` / `O -B` / `B -W error`) | **PASS** | `RCs=0/0/0`, bit-identical (`bada0e99...` / `038b58a6...`), `30/30` R5 controls PASS, `payload_sha256=4f814b68...` |
| `--cpu-selftest --torch-selftest` (CPU-only) | **PASS** | `rc=0`, `ast_findings=0`, `corpus={5145, 965, 1115}` (`7,225` tokens), `closure=1.003851`, `6` mock pairs PASS, `staging_cleaned=true` |
| `aletheia audit-check` (target + snapshot + R4) | **PASS** | `12` files, `r4_scripts_checked=1/1`, `0` safety/leak/bare-assert/CRLF/symlink/`__pycache__`/ancestor findings |
| Untouched Parent / Sibling Anchors (`8` + `PREREG`) | **PASS** | All `9` SHA-256 hashes verified exact before & after audit (`ARM3C_VERDICT_SHA256=fcdb10a2...`) |
| Honest Stage-1 Verdict (`PREREG §5`) | **STANDS** | **`FAIL_INTEGRITY_OR_NULL_COLLAPSE`** (`overall_pass=false`, `N0`, `smollm2_skipped=true`): `KG_3D_1=FAIL` (`1a=False` `layer_perm_white_null` `4/6` `Holm p=0.0346..0.0728`, `1b=False` `GQ=2/2`, `Ink=2/4` [`79.9%`, `69.8%`], `mean=90.2%`/`unit=92.7%`); `KG_3D_2=PASS` (`2a=True` `6/6` KL red `+17.8%..+78.8%` `Holm p=0.0030`, `2b=True` `mKNN_fail=6/6`); `KG_3D_3=FAIL` (`0` passing `(target, metric)` pairs, best `cka_readout_pullback` `+0.381`/`+0.409`); `KG_3D_4=PASS` (`7/7` guarded, VRAM `1.066..4.518 <= 6.5 GiB`, RSS `1.710..2.184 < 2.5 GiB`, `alloc_post=0`, post-exit `2.00 MiB`, real NVML `mem_fail=0`). |
