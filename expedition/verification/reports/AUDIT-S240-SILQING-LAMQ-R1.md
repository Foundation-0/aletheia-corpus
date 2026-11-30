# Independent R1 Audit Report: Track S240 (`EXP-S240-SILQING-LAMQ`)

- **Target:** `$HOME/Projects/expedition/track-s240-silqing-lamq/`
- **Audit Mode:** CPU-only blinded 2-CLI R1 audit on read-only snapshot (`$HOME/.cache/aletheia-snaps/s240_r1_audit/`) + independent `3x -I` verification + `aletheia audit-check`
- **Overall Verdict:** **PASS WITH FINDINGS** (`0` Critical, `3` High, `6` Medium, `6` Low)
- **Track Status Verified:** `HONEST_PARTIAL_KILL_GATE_DISCLOSURE` (`KG-SL21-1=True`, `KG-SL21-2=False`, `KG-SL21-3=False`, `KG-SL21-4_in_script=True`)

---

## 1. Independent Execution & Hygiene Checks

1. **`aletheia audit-check`:**
   - Command: `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s240-silqing-lamq" --safety-scan --include-host-hygiene --strict-ancestors`
   - Result: **PASS** (`files_scanned=5`, `py_files_scanned=2`, `json_files_scanned=2`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `syntax_error_count=0`, `bare_assert_count=0`, `unseeded_rng_warning_count=0`, `json_error_count=0`, `safety_findings_count=0`, `ancestor_permission_findings_count=0`).
2. **`3x -I` Independent CPU Verification:**
   - Commands (`3x` consecutive runs via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` on snapshot):
     - `verify_s240_lamq_siliquant.py --check` -> `{"status": "PASS", "r5_probes_blocked": 33, "ast": {"bare_asserts": 0}, "hygiene": {"elf_count": 0, "home_leaks": 0, "lone_cr": 0, "pycache_count": 0, "weights_count": 0}}` (identical across all 3 runs).
     - `test_s240_cpu.py` -> `Ran 5 tests in 0.077s / 0.080s / 0.079s — OK` (all 3 runs).
3. **Preregistration & Arithmetic Parity:**
   - `PREREGISTRATION.json` canonical JSON SHA-256 (`payload_sha256`): `1f9fdf432d194783807fe2d98d9c694fc728c663bff96ee84845e7d609ad6460` (matches `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`).
   - Exact-Q footprints, parameter count (`26,073,186,000`), `bpw_exact_q` fractions, `KG-SL21-1..3` ratios/deltas, and `STAGE1_VERDICT.json` <-> `STAGE1_REPORT.md` numeric parity all recompute cleanly.

---

## 2. Findings

### High

- **H1 — `--finalize-from-cache` bypasses `KG-SL21-4` VRAM-leak measurement (`verify_s240_lamq_siliquant.py:1579`, `STAGE1_VERDICT.json:100-101,120`)**
  - `--finalize-from-cache` calls `_finalize_verdict(prereg, quality, nvml_res, 0, _check_nvidia_smi_mib())`, hardcoding `post_teardown_alloc_bytes=0` instead of reading measured teardown allocations from the eval runs, and runs `nvidia-smi` in the finalize process (which never initializes CUDA).
  - `STAGE1_VERDICT.json` was produced via `--finalize-from-cache` (evidenced by `passkey_source` at line 120 and `passkey_hits: null` for Arm 0/Arm 3 at lines 109, 140), making `KG-SL21-4_in_script=true` vacuously satisfied for VRAM teardown.

- **H2 — NVML telemetry is single-arm core-phase data presented as run-level telemetry (`verify_s240_lamq_siliquant.py:1578`, `STAGE1_VERDICT.json:86-98`, `STAGE1_REPORT.md:22-24`)**
  - `--finalize-from-cache` hardcodes `nvml_res` to `arm2_lamq_siliquant_core_nvml.json` (`duration_s=469.39`, `total_tokens=17553`, `energy_wh_run=8.088917`).
  - `STAGE1_REPORT.md` presents this under `100 Hz NVML Telemetry` without noting that it covers only Arm 2's core phase rather than the 4-arm evaluation. Mitigated by `energy_power_status: UNCONTROLLED_LAPTOP_NOT_CLAIMED`.

- **H3 — Arm 3 `q_proj`/`k_proj` bit allocations are swapped relative to `PREREGISTRATION.json` (`PREREGISTRATION.json:55` vs `verify_s240_lamq_siliquant.py:335-336`)**
  - `PREREGISTRATION.json:55` specifies `q_proj/k_proj (8.5/6.5 bpw)`, whereas `get_arm_quant_spec("arm3_inverted_matched_null")` assigns `q_proj: (6, 32)` (6.5 bpw) and `k_proj: (8, 32)` (8.5 bpw).
  - Under the preregistered mapping, Arm 3 would be `8,343,397,596` B (+28,311,552 B) vs `8,315,086,044` B; both satisfy the +-0.5% budget and fail `KG-SL21-3`, but the implementation deviates from the immutable preregistration.

### Medium

- **M1 — Arm 1 passkey `40/40` imported cross-track without inline report caveat (`verify_s240_lamq_siliquant.py:1571-1574`, `STAGE1_VERDICT.json:120`, `STAGE1_REPORT.md:12`)**
  - `passkey_hits=40` for Arm 1 is hardcoded from `track-s232-silqing-v2_seed219501` when no pk cache exists. `STAGE1_VERDICT.json` discloses `passkey_source`, but `STAGE1_REPORT.md` renders `40/40` with no provenance caveat. (Does not affect `KG-SL21-2`, which uses Arm 2's passkey.)

- **M2 — Arm 3 `lm_head` inversion reverses tier widths rather than bits on the same rows (`PREREGISTRATION.json:55` vs `verify_s240_lamq_siliquant.py:342-348`)**
  - Preregistration states `inverted lm_head tiers (top-8K 2b, tail 8b)`, while code assigns `0..68986` to 2b and `191866..200058` (8,192 rows) to 8b, preserving exact byte count (`208,487,700` B) while degrading ~69K rows to 2b.

- **M3 — `small_backbone_bytes = 92_100_000` is an unverified constant and `bpw_audit_tol` is self-referential (`verify_s240_lamq_siliquant.py:374-375,533-536`)**
  - `small_backbone_bytes` is hardcoded rather than derived from model metadata/safetensors, and `rederive_kill_gates` checks `bpw_float` against the same `compute_arm_footprint_exact_q` formula.

- **M4 — Reported `bpw` excludes `SECDED(72,64)` and `.slqi` container overhead attributed in `STAGE1_REPORT.md` (`verify_s240_lamq_siliquant.py:265-276`, `STAGE1_REPORT.md:19`)**
  - `_quant_bytes_exact` counts raw quantized weights + 2-byte FP16 group scales only, excluding `SECDED(72,64)` parity overhead (~12.5%), `.slqi` header/directory metadata, and vocab padding.

- **M5 — `--finalize-from-cache` trusts unauthenticated cache files (`verify_s240_lamq_siliquant.py:1554-1579`)**
  - Cache JSON files in `$HOME/.cache/s240_arms/` lack preregistration-hash binding, timestamps, or token-count cross-checks against NVML telemetry.

- **M6 — CPU test suite gaps and `-B` dependency (`test_s240_cpu.py:11-56`)**
  - `test_s240_cpu.py` tests synthetic verdicts rather than loading `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` or calling `_check_flow`; it also imports from `TRACK_DIR` without `sys.dont_write_bytecode = True`, failing its own `pycache_count == 0` check unless run with `-B`.

### Low

- **L1 — NVML throttle mask (`0x7FF`) and `thr_fail_cnt` naming (`verify_s240_lamq_siliquant.py:42,925-933`)**: `thr_ok_cnt`/`thr_fail_cnt` count NVML API call success/failure rather than absence of thermal/power throttling.
- **L2 — Missing `rederive_kill_gates` bounds (`verify_s240_lamq_siliquant.py:556-563`)**: `arc_easy_acc` is not cross-checked against `hits/total` and `pk2_hits <= pk2_tot` is not checked (current values are consistent).
- **L3 — Uniform quantizer mid-rise `q_max` with `round()` (`verify_s240_lamq_siliquant.py:999-1002`)**: `q_max = 2^(b-1) - 1.5` yields 13/61/253 levels for 4/6/8 bits; storage accounting remains valid and uniform across arms.
- **L4 — Expert LRU BF16 round-trip (`verify_s240_lamq_siliquant.py:1187,1208,1214`)**: Cached experts undergo BF16 round-trip while first-use quantization is FP32.
- **L5 — AST check scope (`verify_s240_lamq_siliquant.py:493-501`)**: `scan_python_ast_self` checks only `verify_s240_lamq_siliquant.py` for `ast.Assert`, not `test_s240_cpu.py`.
- **L6 — Small evaluation sample sizes & unused WT2 val parquet (`PREREGISTRATION.json:60-90`)**: Disclosed in preregistration (WT2 4x2048, GSM8K 6 items, ARC-Easy 64 items); `external_cli_gates_required` (`aletheia_audit_check`) is appropriately scoped outside the in-script verdict.

---

## 3. Conclusion

The track's headline result (`HONEST_PARTIAL_KILL_GATE_DISCLOSURE`: `KG-SL21-1=True`, `KG-SL21-2=False`, `KG-SL21-3=False`) is arithmetically sound, reproducible (`3x -I` PASS, `aletheia audit-check` PASS), and honestly disclosed. Before any future `STAGE1_PASS` claim, remediate **H1** (measure real teardown VRAM per eval run), **H2** (aggregate or scope-label NVML telemetry), and **H3** (reconcile Arm 3 `q_proj`/`k_proj` with `PREREGISTRATION.json`).
