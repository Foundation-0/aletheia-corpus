# Independent R2 Audit Report: Track S240 (`EXP-S240-SILQING-LAMQ`)

- **Target:** `$HOME/Projects/expedition/track-s240-silqing-lamq/`
- **Audit Mode:** CPU-only blinded 2-CLI R2 sign-off on read-only snapshot (`$HOME/.cache/aletheia-snaps/s240_r2_audit/`) + independent `3x -I` verification + `aletheia audit-check`
- **Overall Verdict:** **PASS WITH FINDINGS** (`0` Critical, `0` High, `1` Medium, `9` Low)
- **Track Status Verified:** `HONEST_PARTIAL_KILL_GATE_DISCLOSURE` (`KG-SL21-1=True`, `KG-SL21-2=False`, `KG-SL21-3=False`, `KG-SL21-4_in_script=False`)

---

## 1. Independent Execution & Hygiene Checks

1. **`aletheia audit-check`:**
   - Command: `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s240-silqing-lamq" --safety-scan --include-host-hygiene --strict-ancestors`
   - Result: **PASS** (`files_scanned=5`, `py_files_scanned=2`, `json_files_scanned=2`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `syntax_error_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`, `json_error_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`).
2. **`3x -I` Independent CPU Verification:**
   - Commands (`3x` consecutive runs via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`):
     - `verify_s240_lamq_siliquant.py --check` -> `{"ast":{"bare_asserts":0},"hygiene":{"elf_count":0,"home_leaks":0,"lone_cr":0,"pycache_count":0,"weights_count":0},"mode":"check","r5_probes_blocked":41,"status":"PASS"}` (identical across all 3 runs).
     - `-m pytest -q test_s240_cpu.py` -> `7 passed in 0.17s` (all 3 runs).
3. **Preregistration & Arithmetic Parity:**
   - `PREREGISTRATION.json` untouched (`1f9fdf432d194783807fe2d98d9c694fc728c663bff96ee84845e7d609ad6460` via `payload_sha256`, matching `STAGE1_VERDICT.json:106` and `STAGE1_REPORT.md:4`; raw file SHA-256 `6c17e528ff0ef70979dc918b80590032c95812094f52f68b6979e7b33923c2fd`).
   - Exact-Q footprints, `total_params=26,065,933,824`, `small_backbone_bytes=78,081,024` (`500` tensors, `38,797,824` params), `bpw_exact_q` fractions, `KG-SL21-1..3` ratios/deltas, `ppl=exp(nll)`, NVML energy (`62.0382324 W * 469.3896274 s / 17553 tok = 1.6589815 J/tok`, `8.0889174 Wh`), and `STAGE1_VERDICT.json` <-> `STAGE1_REPORT.md` parity all recompute cleanly.

---

## 2. R1 Finding Closure Verification (`3H / 6M / 6L` — ALL CLOSED)

- **H1 (CLOSED — Fail-closed teardown):** `STAGE1_VERDICT.json:104-105` sets `post_teardown_alloc_bytes: null` and `post_teardown_alloc_scope: "not_logged_in_s240_cache_requires_live_gpu_rerun"`, with `KG-SL21-4_in_script: false` (`:101`). `_load_and_validate_cache_bundle` (`verify_s240_lamq_siliquant.py:829-858`) requires strict-int `post_teardown_alloc_bytes` (`CACHE_MISSING_TEARDOWN` / `CACHE_TEARDOWN_TYPE`), and `rederive_kill_gates` (`:668-683`) maps `None -> vram_teardown_ok=False`.
- **H2 (CLOSED — NVML scope):** `STAGE1_VERDICT.json:2-17` uses key `arm2_core_nvml_telemetry` with `scope: "arm2_core_only"` and `thr_cnt_meaning: "nvml_api_poll_success_failure_counts"`; `STAGE1_REPORT.md:23-25` explicitly labels `scope=arm2_core_only, NOT full 4-arm run`.
- **H3 (CLOSED — Protocol deviations & untouched preregistration):** `PREREGISTRATION.json` is untouched; `STAGE1_VERDICT.json:107-116` and `STAGE1_REPORT.md:29-32` disclose `arm3_q_k_proj_swap` (`delta=-28311552 B`) and `arm3_lm_head_tier_width_reversal`. `get_arm_quant_spec("arm3_inverted_matched_null", legacy_executed=False)` (`verify_s240_lamq_siliquant.py:351-367`) enforces preregistered `8.5/6.5 bpw` for future runs, while `rederive_kill_gates` (`:593-609`) enforces disclosure (`PROTOCOL_DEVIATION_UNDISCLOSED`).
- **M1 (CLOSED — Arm 1 passkey provenance):** `STAGE1_VERDICT.json:134-135` sets `passkey_not_rerun_in_s240: true`, `passkey_source: "track-s232-silqing-v2_seed219501"`, and `STAGE1_REPORT.md:12` states `40/40 (imported S232 ref; not re-run in S240)`.
- **M2 (CLOSED — Arm 3 `lm_head` inversion disclosure):** Disclosed in `protocol_deviations[1]` (`STAGE1_VERDICT.json:112-115`) and `STAGE1_REPORT.md:32` with exact `208,487,700 B` parity.
- **M3 (CLOSED — Derived `small_backbone_bytes` & non-circular `bpw`):** `compute_small_backbone_spec()` (`verify_s240_lamq_siliquant.py:379-419`) derives `500` tensors / `38,797,824` params / `78,081,024` bytes from layer/controller shapes; `rederive_kill_gates` (`:606-611`) recomputes footprints from spec and checks `bpw_exact_q` and `bpw_float` against `bpw_audit_tol`.
- **M4 (CLOSED — `bpw` scope):** `footprint_accounting_scope` in `STAGE1_VERDICT.json:20` and `STAGE1_REPORT.md:21` clarifies quantized weight payloads + FP16 group scales only, excluding `SECDED(72,64)` parity (`+12.5%`), `.slqi` container metadata, and vocab padding (`201,024` vs `200,058`).
- **M5 (CLOSED — SHA-256 `cache_manifest.json`):** `_load_and_validate_cache_bundle` (`verify_s240_lamq_siliquant.py:801-820`) verifies `cache_manifest.json` `prereg_sha256` and per-file SHA-256 (`CACHE_AUTH_MISMATCH`), covered by R5 negative probes.
- **M6 (CLOSED — CPU test suite & `-B`):** `test_s240_cpu.py:11` sets `sys.dont_write_bytecode = True`, and `test_check_flow_and_disk_artifacts` (`:64-73`) runs `_check_flow` and asserts properties of the on-disk `STAGE1_VERDICT.json`.
- **L1–L6 (CLOSED):** `41` R5 must-fail probes in `run_r5_must_fail_probes` (`>= 30` preregistered, `>= 38` in test); AST bare-assert scan covers both `verify_s240_lamq_siliquant.py` and `test_s240_cpu.py`; `arc_easy_acc` and `passkey_hits <= passkey_total` bounds checked in `rederive_kill_gates`.

---

## 3. Remaining / New Findings

### Medium (`1`)

- **R2-M1 — `--finalize-from-cache` can silently drop H3/M2 disclosures on augmented legacy cache (`verify_s240_lamq_siliquant.py:596, 1718, 1728, 1799`)**
  - `_finalize_verdict` hardcodes `"protocol_deviations": []` (`:1728`) and recomputes footprints with `legacy_executed=False` (`:1718`), while `rederive_kill_gates` infers `legacy_arm3 = len(devs) > 0` (`:596`).
  - `_load_and_validate_cache_bundle` carries no Arm 3 spec provenance field. If `--finalize-from-cache` were re-run on a legacy Arm 3 cache whose teardown fields were manually backfilled, it would emit preregistered Arm 3 footprints alongside legacy Arm 3 quality metrics and drop `protocol_deviations`. (Delivered artifacts are unaffected and honest; current S240 cache fails closed via `CACHE_MISSING_TEARDOWN`.)
  - **Fix:** Bind `legacy_executed` / spec provenance into authenticated cache files and `cache_manifest.json`.

### Low (`9`)

- **R2-L1** — Arm 1 passkey `40` (`verify_s240_lamq_siliquant.py:861-863`) is hardcoded when `arm1_pk0.json` is absent rather than loaded from an authenticated S232 cache artifact (disclosed; non-gate-bearing).
- **R2-L2** — `validate_nvml_telemetry` (`verify_s240_lamq_siliquant.py:569-586`) checks bounds/positivity only, not cross-field energy consistency (`avg_w * duration_s ≈ energy_wh_run * 3600 ≈ energy_j_per_tok * total_tokens`); delivered values are consistent.
- **R2-L3** — Latent full-run NVML mislabel: `_finalize_verdict` (`:1726`) and `render_stage1_report` (`:746`) hardcode `arm2_core_nvml_telemetry` / `Arm 2 Core-Only NVML`, even when `_run_live_gpu_flow` (`:1677`) sets `scope="full_4arm_run"` (delivered `arm2_core_only` artifact is accurate).
- **R2-L4** — Public reference anchor constants (`9.45 GB`, `78.78% Macro-4`, `-2.88 pp`, `0 ECC`) in `render_stage1_report` (`:739`) / `STAGE1_REPORT.md:18` are hardcoded descriptive anchors without in-track verification.
- **R2-L5** — R5 probe comment numbering (`verify_s240_lamq_siliquant.py:927, 946`) says `21-31` for a 12-probe block (`21-32`); actual count (`41`) is exact.
- **R2-L6** — `STAGE1_VERDICT.json:114` / `STAGE1_REPORT.md:32` cite `+2.14%` for naive `lm_head` bit-inversion budget overshoot; hand-recomputation gives `~1.7-1.8%` of Arm 2 total (illustrative rationale only; non-gate-bearing).
- **R2-L7** — `scan_python_ast_self` (`verify_s240_lamq_siliquant.py:556-565`) checks `ast.Assert` only (no `eval`/`exec`/`shell=True` screening); `aletheia audit-check --safety-scan` covers safety scanning externally.
- **R2-L8** — `STAGE1_VERDICT.json` includes `post_teardown_alloc_scope` (`:105`) and populated `protocol_deviations` (`:107-116`) not emitted directly by `_finalize_verdict` (`_check_flow` enforces rederive + render parity on the augmented artifact).
- **R2-L9** — `STAGE1_REPORT.md:1` (and `render_stage1_report`) title cites `EXP-Q117b` while the experiment ID is `EXP-S240-SILQING-LAMQ` (cosmetic template label).

---

## 4. Conclusion

**PASS WITH FINDINGS** (`0` Critical, `0` High, `1` Medium, `9` Low). All `3H / 6M / 6L` R1 findings are verified closed, `3x -I` checks and `aletheia audit-check` pass cleanly, and the delivered `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` are arithmetically sound and honestly disclosed. Remediate **R2-M1** before any future `--finalize-from-cache` re-run.
