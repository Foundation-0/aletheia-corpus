# Blinded External Audit Report — `Foundation-0/wc-opti` Round 05 (`experiments/round_05_sigma_quarter_selector/`, R2)

- **Target:** `Foundation-0/wc-opti@f1cd2ba34d5a4cf6fe6bce38a8cce57f4acac66a` (`experiments/round_05_sigma_quarter_selector/`, `README.md`, `experiments/INDEX.md`; `isPrivate=true` verified via `gh repo view`; R1 ancestor `711ccc1eb5df`, plan ancestor `2c7a0dccd9e6`; `DIFF_IMMUTABLE=0` across `experiments/round_01..04/`, `PREREGISTRATION.md`, and `round5_modal_raw.json` for `711ccc1eb5df..f1cd2ba34d5a`; `0` diff lines on `PREREGISTRATION.md` across `2c7a0dccd9e6..f1cd2ba34d5a`).
- **Audit Round:** `R2` (Zero-Trust Cross-Architecture Blinded External Audit, `SOP-11` / `SOP-11b` / strict `H4` non-Claude ML/quantization/kernel domain, CPU-only / `0` local GPU launches).
- **Timestamp (UTC):** `2026-12-03T20:38Z`
- **External Auditor Lane Selection & Provenance:**
  - **ZDR Gate:** Checked `$HOME/Projects/expedition/scratch/HERMES_HY4_RECIPE.md` §3, which confirms `hermes` via Nous Portal is **NOT ZDR-suitable for private repositories** (`provider_routing.data_collection: "deny"` unsupported; backend routing centralized). Because `Foundation-0/wc-opti` is private (`isPrivate=true`), routed per brief fallback + `SOP-11` + `H4` to ZDR-compliant native **`qwen` CLI / `qwen4-max`** (cross-architecture vs R1's `commandcode` / `deepseek-v4-pro`, `0` Claude, `0` non-ZDR `:free` endpoints).
  - **Invocation & Telemetry:** `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope systems --timeout 1200 --cwd $HOME/.cache/aletheia-snaps/wc_opti_r05_audit/r2 --prompt $HOME/.cache/aletheia-snaps/wc_opti_r05_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/wc_opti_r05_audit/EXT_R2.log` (`rc=0`, `elapsed=622.2s`, `duration_ms=620913`, `session_id=86486a99-124b-4a73-8d71-a18e5ca9aef0`, `permission_mode=plan`, `16` turns, `44` strictly read-only tool calls [`31` `read_file` + `13` `grep_search`, `0` write/edit/bash/subagent calls], `subtype=success`, `is_error=false`, `usage={input_tokens: 2561445, cache_read_input_tokens: 2312034, output_tokens: 75490, total_tokens: 2636935}`; `prompt_bytes=7219` `prompt_sha256=ae269e78d2965f7d95ca40e33bedf05c95ce91e26dc675b1eebd459a3f07c177`, `raw_log_bytes=298107` `raw_log_sha256=fa2bd6f6549ee477450d521af6bda7e5149a4a8d54b5307fb40b9bcabce9fb2f`, extracted critique at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_OPTI_R05_R2.md` [`66` lines, `11429 B`, `sha256:d96636e1b447a90556c3813cca00402fc47d9e21dc2d2ff48dba21a4b0ac9233`, `aletheia audit-check --safety-scan --include-host-hygiene` `PASS` `0` findings]; isolated `chmod -R a-w` snapshot verified byte-unchanged post-run `POST_RUN_PARITY_RC=0`, cleaned + `rmdir` -> `SNAP_GONE=1`, strictly blinded prompt with `0` auditor model/vendor/tier/CLI names or host paths).
- **Audit Verdict:** **`REVISE`** (**`P0: 0 | P1: 1 | P2: 10`**; per brief, **`[BLINDED PASS]` NOT posted to `Foundation-0/wc-opti#2`** pending closure of `R2 P1-1`).
  - Blinded external CLI (`qwen` / `qwen4-max`) independently returned **`VERDICT: REVISE`** (`COUNTS: P0=0 | P1=1 | P2=10`), identifying a newly introduced entry-doc misattribution (**`P1-A`** in `README.md:41` and `experiments/INDEX.md:5`) where the R2 patch fixed `REPORT.md:15` and `INDEX.md:14` while newly placing the 9-cell `D^*+U_64` range (`-12.4%..-44.2%`) unqualified next to `27/27` (`-7.8%..-44.2%` true all-27 range) and baking that substring requirement into `verify.py:1213-1214,1280-1281` and `test_round5.py:59,85`.
  - Independent router verification confirmed `0` `P0` defects, confirmed all deterministic checks (`3x -I -B` bit-identical parity, `214/214` `aletheia mutate`, `31` `pytest` passed, `39/39` R5 negative controls, `audit-check` `0` findings across `round_05/`, `README.md`, and `INDEX.md`), confirmed closure of `R1 P1-2`, `R1 P1-4`, `R1 P2-1..5`, and the `REPORT.md:15`/`INDEX.md:14` half of `R1 P1-1`, and directly verified **`P1-A` (`R2 P1-1`)** plus all **`10` `P2`** technical observations in the committed source and raw JSON.

---

## 1. Audited Target SHA-256 Manifest (`Foundation-0/wc-opti@f1cd2ba34d5a`)

| File (`Foundation-0/wc-opti@f1cd2ba34d5a`) | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `README.md` | 89 | 11,481 | `874535d74f809919c90dbd3c188db28260d51f146ce0551bc3cac7bd2ab58f7c` |
| `experiments/INDEX.md` | 14 | 7,734 | `6a6334ae0ae3e43b73ec0edf6d562fbabf74903ea36e8b121a513d32c33637b3` |
| `experiments/round_05_sigma_quarter_selector/PREREGISTRATION.md` | 108 | 15,536 | `11ca81691611acaa30969982c27b6897b28960924d1f631cbf149492c83289ad` |
| `experiments/round_05_sigma_quarter_selector/REPORT.md` | 164 | 22,289 | `5792298bbd0dfaee2a3b0c34a0b81ab22f4256507c4bde24042f9e5b2730a99f` |
| `experiments/round_05_sigma_quarter_selector/modal_round5_h200.py` | 2,216 | 119,452 | `3e5fbce922a12ae748e42f0eb386ec2b49f5d301709d3f07ce9c95b7ca0cd6f7` |
| `experiments/round_05_sigma_quarter_selector/round5_modal_raw.json` | 18,257 | 699,987 | `e7ecaba5daa11f507b2b15442508f7fb4d8a48907141f4aa29d38b2c31f93727` |
| `experiments/round_05_sigma_quarter_selector/results.json` | 1,257 | 43,899 | `bb53f3119583f570afe1ec468867931577dc472ed728117951c1045c15266fba` |
| `experiments/round_05_sigma_quarter_selector/verify.py` | 1,517 | 79,249 | `4b36881879e5eecf266d0b4e9faed2b43a37377346c37a63f6a8fdcb3352b6d0` |
| `experiments/round_05_sigma_quarter_selector/test_round5.py` | 628 | 38,387 | `19344da7b21dbe80a588d9e345ffb6844fa1c83a6f98bd91db7a46ce8e2b82a8` |
| **Snapshot & History Hygiene:** `POST_RUN_PARITY_RC=0`, `SNAP_GONE=1`, `DIFF_IMMUTABLE=0` | 24,250 | 1,038,014 | `PREREGISTRATION.md` (`2c7a0dc..f1cd2ba`) = `0` diff lines |

---

## 2. Independent Deterministic Verification Receipts (CPU-Only)

All local checks ran under `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` with single-thread BLAS and `0` local GPU launches:

- **`3x -I -B` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, via `$HOME/.venvs/aletheia-gpu/bin/python3`):**
  - `verify.py`: **PASS (`3/3` BIT-IDENTICAL)** (`stdout=847 B`, `sha256=5ac14821c07b936f34db89d011c6f72b9a007e23e39c60a0814dce3d022ffe39`, `wall=0.118/0.233/0.120 s`, `RC=0/0/0`).
  - `verify.py --test --require-top-docs` (`39/39` R5 controls): **PASS (`3/3` BIT-IDENTICAL)** (`stdout=1787 B`, `sha256=9927ba42a623995855cd43f397663e6b4251b28ad2f8dd2cf90201f264bf0260`, `wall=0.751/0.835/0.740 s`, `RC=0/0/0`).
  - `verify.py --test` (`39/39` R5 controls in-repo): **PASS (`3/3` BIT-IDENTICAL)** (`stdout=1787 B`, `sha256=9927ba42a623995855cd43f397663e6b4251b28ad2f8dd2cf90201f264bf0260`, `wall=0.740/0.827/0.829 s`, `RC=0/0/0`).
  - `test_round5.py` (`9` unittest cases): **PASS (`3/3` BIT-IDENTICAL)** (`stdout=63 B`, `sha256=34d05fc010c85127ce7a511f72926716eb30b4b04d0696c25b8291f41f5aabe2`, `wall=5.469/5.277/5.659 s`, `RC=0/0/0`).
  - Pure stdlib `/usr/bin/python3 -I -B experiments/round_05_sigma_quarter_selector/verify.py --test --require-top-docs`: **PASS (`RC=0`)**.
- **`pytest -p no:cacheprovider -q experiments/round_05_sigma_quarter_selector/test_round5.py tests`:** **PASS (`31 passed in 8.87s`)**.
- **`aletheia mutate` (`verify.py`, `--work-root $HOME/Projects/wc-opti --test-cmd "$HOME/.venvs/aletheia-gpu/bin/python3 -I -B experiments/round_05_sigma_quarter_selector/test_round5.py" --workers 4 --timeout 30 --max-mutants 0 --json`):**
  - **PASS (`214/214` killed, `100.0%`, `0` survived, `null_mutant=passed`, `truncated=false`)**.
- **`aletheia audit-check` (`--safety-scan --include-host-hygiene`):**
  - `experiments/round_05_sigma_quarter_selector` (`--strict-ancestors --prereg-check --plan-commit 2c7a0dccd9e6 --data-commit f1cd2ba34d5a --scripts verify.py test_round5.py`): **PASS (`status=PASS`, `0` findings)**: `files_scanned=7`, `r4_scripts_checked=2`, `r4_scripts_passed=2`, `prereg_check.passed=true`, `ancestor_permissions.passed=true`, `safety_scan.clean=true`, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`.
  - `README.md` & `experiments/INDEX.md`: **PASS (`status=PASS`, `0` findings each)**.
- **Supporting Checks (`0` GPU):**
  - `modal_round5_h200.py --cpu-selftest`: **PASS (`status="PASS"`, `local_gpu_used=false`, `wall_s=2.112`)**.
  - `scripts/check_submission_readiness.py --repo .`: **PASS (`files=132`, `total_bytes=3846741`, `manifests=2`, `errors=0`)**.
  - Regression: `round_01..04/verify.py` (**`4/4 PASS`**); `git status --ignored -s` clean; `__pycache__` / `.pyc` / weight files across repo = **`0`**.
- **Independent Raw JSON Cross-Checks (`round5_modal_raw.json`):**
  - Arm A: `D^* > S14` **`27/27`**; `d_star_u64` vs `id` **`-12.44%..-44.16%`** (`qwen3_14b -12.44%..-23.83%`, `gemma4_26b_a4b -25.04%..-44.16%`, `gemma4_31b -20.67%..-34.22%`); all `27` `d_star_*` vs `id` **`-7.79%..-44.16%`**; `s12_u64` overshoot **`9/9`**; `R5` wrong-inv **`0.685121..0.763662`** L2 / **`2.518836..3.396915` dB**; `d_star_u64 < d_star_id < d_star_had163` on `NVFP4_g16` across **`3/3`** models (`G2` honest `FALSIFIED`).
  - Arm B: `189/189` wins vs `Id`, `171/189` wins vs `S14+U_64`, `174/189 (92.1%)` oracle agreement, `0` mismatches across all `8` `per_projection` cross-checked fields (`id`, `s14_u64`, `cal_selected`, `oracle`), `L2_gate_proj NVFP4_g16` (`s14_id` `43.623605 dB`, `+5.769984 dB` vs `S14+U_64`, `+5.909020 dB` vs `Id`), `8/9` cells non-degenerate (`n_distinct >= 2`; `gemma4_26b_a4b int4_g64` `21/21` `d_star_u64`), smallest shuffled-null margin `0.000047` (`gemma4_31b int4_g64`).
  - Arm C: Unrounded vs rounded TM geomeans `1.388370`/`1.388383` (`1.3884x`), `1.383469`/`1.383486` (`1.3835x`), `3.171187`/`3.171205` (`3.1712x`), `3.101398`/`3.101388` (`3.1014x`); `32/32` NVML (`sample_count=37..40`, `poll_fail=0`, `thr_fail=0`, `poll_ok+poll_fail==sample_count` & `thr_ok+thr_fail==sample_count` across `32/32`, `419.43..699.01 W`, `10/32` FP32 `throttle_mask_or=4` `SW_POWER_CAP`, `0/16` BF16 throttled, `0/32` thermal/HW throttles).

---

## 3. R1 Remediation Closure Audit (`AUDIT_WC_OPTI_R05_R1.md` Checklist)

| R1 Finding | R2 Status | Verification Summary |
|---|---|---|
| **`R1 P1-1`** (`REPORT.md:15` / `INDEX.md:14` `-20.7%`) | **CLOSED in `REPORT.md:15` & `INDEX.md:14`; REOPENED in `README.md:41` & `INDEX.md:5` (`R2 P1-1`)** | `REPORT.md:15` and `INDEX.md:14` state both `-12.4%..-44.2%` (`D^*+U_64`) and `-7.8%..-44.2%` (all `27` cells); however `f1cd2ba34d5a` newly placed unqualified `27/27 -12.4%..-44.2%` in `README.md:41` and `INDEX.md:5`. |
| **`R1 P1-2`** (`verify.py` prose parity & `per_projection` check) | **CLOSED** | `verify.py:340-387` cross-checks all `arm_b.per_projection` `id`/`s14_u64`/`oracle`/`delta` fields against `arm_a`; `verify.py:893-1197` checks Table `0..6` + prose tokens (`39/39` R5 controls, `214/214` `mutate`). |
| **`R1 P1-3`** (Cross-doc `INDEX.md` / `README.md` parity) | **PARTIAL (`R2 P1-1`)** | Added `verify_index_parity`, `verify_readme_parity`, `--require-top-docs`; however `verify.py:1213-1214,1280-1281` and `test_round5.py:59,85` allow unqualified `27/27 ... -12.4%..-44.2%`. |
| **`R1 P1-4`** (Arm C `GSR-64`/`Block-H16` framing) | **CLOSED** | Explicitly labeled as combined structural + fusion speedup vs `GSR-64`/`Block-H16` across `REPORT.md` (§0, T0, §3, T6), `INDEX.md:5,14`, and `README.md:41`, enforced in `verify.py`. |
| **`R1 P2-1..5`** (Erratum, NVML scope, `SW_POWER_CAP=4`, unfused BW, `P2-5` runner fix) | **CLOSED** | Disclosed in `REPORT.md:18,30,38,115,118,119`; `verify.py:187-203,514-541` checks unfused BW/delta & fail-closed throttle masks; `modal_round5_h200.py:1476,1487,1501,1508,1529` updated cleanly. |

---

## 4. Enumerated R2 Findings (`P0: 0 | P1: 1 | P2: 10`)

### `[P0]` Critical — None

Zero fabricated metrics, zero eval leakage (`cal_rel_out_l2`-only selection enforced at `verify.py:342-345` & `modal_round5_h200.py:783`, item-SHA disjointness at `verify.py:253-258`), zero Triton kernel algebra errors (`0.0` BF16 ortho, `1.91e-6` `ieee` parity), zero unlogged gate waivers (`4/7 PROMOTE`, `3/7 FALSIFIED`), zero diffs to `PREREGISTRATION.md` or `round_01..04/` or `round5_modal_raw.json`, and zero secret/path/weight leaks.

### `[P1]` Significant (`1` Newly Introduced Entry-Doc Misattribution & Verifier Blind Spot Blocking R2 Sign-Off)

- **`R2 P1-1` (External `P1-A`) — `README.md:41`, `experiments/INDEX.md:5`, `verify.py:1211-1223,1279-1291`, `test_round5.py:59,85`: Entry-point summaries attribute the 9-cell `D^*+U_64` range (`-12.4%..-44.2%`) directly to all `27/27` `D^*` wins.**
  - **Evidence:** `README.md:41` reads `D^*=Σ^{1/4}|W|^{-1/2} 27/27 -12.4%..-44.2%`, and `experiments/INDEX.md:5` (`Progression Chain`) reads `D^*=Σ^{1/4}|W|^{-1/2} 27/27 wins -12.4%..-44.2%`, omitting both `(D^*+U_64)` and the true 27-cell range `-7.8%..-44.2%` (`qwen3_14b / int4_g64 / d_star_id`: `0.074841` vs `0.081167` = `-7.79%`, `results.json:392,414`). In contrast, `REPORT.md:15` and `experiments/INDEX.md:14` state both ranges with explicit qualifiers.
  - **Mechanism:** `verify_index_parity` (`verify.py:1213-1214`) and `verify_readme_parity` (`verify.py:1280-1281`) check `27/27` and `dsu_hi_pct..dsu_lo_pct` (`-12.4%..-44.2%`) as separate substring needles on the same line without requiring `(D^*+U_64)` or `all_dstar_hi_pct..all_dstar_lo_pct` (`-7.8%..-44.2%`), and `test_round5.py:59,85` mirrors the same unqualified juxtaposition in its synthetic fixtures. Readers of `README.md` or the `INDEX.md` progression chain infer a `>= 12.4%` minimum reduction across all 27 `D^*` cells vs the actual `>= 7.8%` (`1.6x` / `4.6 pp` overstatement of the lower bound).
  - **Fix (minimal, preserves frozen JSON & prereg):** In `README.md:41` and `experiments/INDEX.md:5`, qualify `D^*+U_64` and include `-7.8%..-44.2%` all-27 (e.g., `27/27 (-7.8%..-44.2%, D^*+U_64 -12.4%..-44.2%)`); enforce `"D^*+U_64"` and `f"{dm['all_dstar_hi_pct']}..{dm['all_dstar_lo_pct']}"` in `verify.py:1211-1223,1279-1291` plus matching negative controls in `test_round5.py` / `verify.py` (`_sample_index_md` / `_sample_readme_md`).

### `[P2]` Minor / Precision / Hardening (`10` Items)

1. **`P2-1` (Provenance Passthrough — `verify.py:229-245,698-703`; `REPORT.md:3`):** `verify.py` forwards `run_id`, `container_image`, `hardware` (`gpu_name`, `compute_capability`, `total_vram_gib`, software versions) verbatim and leaves `arm_a.models[m].hf_id`, per-projection `shape`, `wall_s`, and `REPORT.md:3` hardware prose unchecked against `raw["hardware"]`. Manually verified consistent (`NVIDIA H200`, `sm_90`, `139.81 GiB`, `2.11.0+cu130`, `CUDA 13.0`, `Triton 3.6.0`).
2. **`P2-2` (NVML Arithmetic Tautology & Sample-Sum Check — `verify.py:187-220`; `modal_round5_h200.py:1005-1046`):** Definitional consistency checks (`energy_joules ≈ nvml_avg_power_w * wall_s`, etc.) are documented at `verify.py:187-190` and `REPORT.md:118`; `poll_ok + poll_fail == sample_count` and `thr_ok + thr_fail == sample_count` hold across all `32/32` raw records (`0` mismatches) though not asserted in `verify.py`.
3. **`P2-3` (Unchecked Raw Arm B Diagnostics — `verify.py:324-444`; `PREREGISTRATION.md:70`; `round5_modal_raw.json:12933-12973`):** `verify.py` re-derives canonical metrics directly from `arm_a` and `cal_selected_map`, leaving raw `ties_vs_*`, `losses_vs_*`, `wins_vs_d_star_u64`, `selected_op_counts`, and the preregistered `primary_perm_map` / `primary_perm_mean_eval_rel_out_l2` unchecked/unreported (`0.056222` in `qwen3_14b nvfp4_g16`).
4. **`P2-4` (Shuffled-Null Seed Stride & Identity-Skip Drift — `PREREGISTRATION.md:70` vs `modal_round5_h200.py:811,819-821` & `verify.py:392,400-401`):** Code uses `20260501 + model_idx*100 + q_idx*10` instead of `+ cell_idx`, and rotates an exact identity permutation (`perm_ops[1:] + perm_ops[:1]`). Deterministic and immaterial to `G4(b)` (`min margin = 0.000047` on `gemma4_31b int4_g64`, `>25x` above max possible identity-draw bias `~1.7e-6`).
5. **`P2-5` (Arm C Triton Grid Axis Order — `PREREGISTRATION.md:75` vs `modal_round5_h200.py:1236`; `REPORT.md:115`):** `PREREGISTRATION.md:75` specifies `(cdiv(M, BLOCK_M), K // 64)` whereas `modal_round5_h200.py:1236` & `REPORT.md:115` launch `(K // 64, cdiv(M, BLOCK_M))` (`pid_k = program_id(0)`, `pid_m = program_id(1)`). Mathematically identical outputs.
6. **`P2-6` (Two Timing Regimes Side-by-Side — `modal_round5_h200.py:1287-1298` vs `1330-1337`; `REPORT.md:18`):** Single-call synced CUDA-event TM (`0.04911` vs `0.05033 ms` = `0.9758x` on `2048x5120 bf16_dstar_u64`) sits beside `128`-call pipelined-batch NVML (`84,096` vs `52,096` steps in `~2.15 s` = `1.6135x` throughput, `1.7548x` `tok/J`). `REPORT.md:18` attributes `<1.0x` to `20.97 MB < 50 MB` L2 residency without noting per-call sync/launch-overhead amortization between the two regimes.
7. **`P2-7` (Nominal `14 B/elem` Unfused FP32 BW & BF16 Scale Asymmetry — `modal_round5_h200.py:1471,1482-1501`):** `REPORT.md:115,119` discloses the `22 B/elem` eager cast buffer, while `unfused_gb_per_s` & `gb_per_j` still use nominal `14 B/elem`; separately, BF16 unfused multiplies by BF16 `d_b` while fused Triton loads FP32 `d_f` (timing-only baseline).
8. **`P2-8` (Cross-Round Comparisons — `REPORT.md:16,18`; `verify.py:1163`):** `REPORT.md:16` hardcodes `+12.02 dB` vs Round 04's `31.60 dB` (confirmed in `experiments/round_04_h4had16_bw16_nvfp4/REPORT.md`, outside standalone R5 bundle), and `REPORT.md:18` calls `1.91e-6` a `>8,000x` resolution of Round 04's `0.015526` BF16-vs-FP32 error (whereas Round 05's like-for-like BF16-IO `u64` error is `0.018466`, and `1.91e-6` is the new `ieee` FP32-output kernel).
9. **`P2-9` (Post-Run `modal_round5_h200.py` `P2-5` Update — `modal_round5_h200.py:1476,1487,1501,1508,1529`; `REPORT.md:119`):** Committed runner now pre-allocates unfused `out=` buffers and computes unrounded TM geomeans for future runs while preserving frozen raw JSON (`< 1e-4` diff: `1.388370..1.388383` -> `1.3884`), explicitly disclosed at `REPORT.md:119`.
10. **`P2-10` (Test & Negative-Control Hardening — `test_round5.py:578-581`; `verify.py:1309-1446`; `README.md:71-72`):** `test_08` asserts 3 source-code substrings in `modal_round5_h200.py` instead of invoking `run_cpu_selftest()` (also omitted from `README.md:71-72`), and `run_r5_negative_controls` (`verify.py:1429` comment `# R5-29..34` covers `7` controls) leaves `NVML_PHYSICS`/`NVML_GBJ_PARITY`/`NVML_TOTAL_TOKENS_PARITY`/`RESULTS_JSON_MISMATCH` to `test_round5.py`.

---

## 5. Required Action Before R3 Sign-Off (`PASS`)

Fix **`R2 P1-1`** (`README.md:41`, `experiments/INDEX.md:5`, `verify.py:1211-1223,1279-1291`, and `test_round5.py:59,85`) so both entry-point summaries state `(D^*+U_64)` / `-7.8%..-44.2%` all-27 explicitly alongside `27/27` and `verify.py` enforces both (`all_dstar_hi_pct..all_dstar_lo_pct` + `D^*+U_64`) without touching locked `PREREGISTRATION.md` or frozen `round5_modal_raw.json`. Once fixed, re-verify `3x -I -B`, `aletheia mutate`, `pytest`, `audit-check`, and run a delta R3 cross-check before posting `[BLINDED PASS]` on `Foundation-0/wc-opti#2`.
