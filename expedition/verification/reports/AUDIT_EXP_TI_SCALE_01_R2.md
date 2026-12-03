# Blinded External R2 Confirmation Audit Report — `EXP-TI-SCALE-01` (`scale-14b-31b/`)

- **Target:** `Moissanite-Labs/transverse-interp` / `scale-14b-31b/` (`feat/exp-ti-scale-01@e8dc896e54bd8022aba812b9b4d29d59765db3fa`, parent `ad2120cc3c7b0bd9cb54760ce0f23253042b4f14`, read-only; `0` push/PR; `main`, PR `#6`, PR `#7`, and Issue `#2` untouched) against locked preregistration `$HOME/Projects/expedition/verification/prereg/PREREG_EXP_TI_SCALE_01.json` (`EXP-TI-SCALE-01`)
- **Audit Round:** `R2` (Independent Blinded External Confirmation Audit, `SOP-11` / strict `H4` non-Claude ML domain, strictly CPU-only / `0` GPU / `0` weight loads)
- **Timestamp (UTC):** `2026-12-03T12:23:44Z`
- **External Auditor Harness / Model Provenance:**
  - **Pinned (`qwen` / `qwen4-max`) — Completed `rc=0`:** Invoked via `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --prompt $HOME/.cache/aletheia-snaps/ti_scale_14b_31b_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/ti_scale_14b_31b_audit/ext_r2.log --cwd $HOME/.cache/aletheia-snaps/ti_scale_14b_31b_audit/r2 --timeout 900 --scope systems` (`rc=0`, `elapsed=669.3s`, `duration_ms=668605`, `18` turns / `44` assistant messages, `44` read-only tool calls [`28 read_file`, `16 grep_search`], `is_error=False`, `homing=ORBITING p_fail=0.29 score=+0.42 (0.3ms)`; `prompt_bytes=5,813` `prompt_sha256=fb50647e15a5740bcc9c58fb781cf1f4ccb92975e33de51acd5948ab15817dfd`, sanitized `R1_CHECKLIST.md` `sha256=f93d8f7cae006d961892d886de430b24ecc4f3b2385ffed9c33fe2da692a28dc` [`0` external model/vendor/tier/CLI names, `0` host paths], `raw_log_bytes=240,751` `raw_log_sha256=af5b10d9900bb2d2a8d01eb85ba0fafd304ac6e32582340e0e83324ef87020ab`, extracted critique at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_EXP_TI_SCALE_01_R2_QWEN.md` [`87` lines, `18,395` B, `sha256:e02b8fb0a7ecefe93aa725ef31d836f209a2454b41c2c33fe97fa06aa5873a3b`]; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, pre/post `diff -u` `POST_RUN_DIFF_RC=0`).
- **Audit Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 8`)
  - Blinded external audit (`qwen` / `qwen4-max`) returned **`VERDICT: PASS`** (`COUNTS: P0=0 | P1=0 | P2=9`), independently confirming **all `11/11` R1 findings (`3/3` P1 + `8/8` P2) CLOSED** and finding zero P0/P1 defects.
  - Router cross-checking verified **`0` `P0`**, **`0` `P1`**, confirmed all `11/11` R1 closures, executed and verified all live runtime/hash/parity/`audit-check`/`mutate` gates (which the read-only external harness cannot run via shell), and normalized external `R2-2` (caused solely by the audit snapshot placing `PREREG_LOCKED.json` + `R1_CHECKLIST.md` inside `r2/`, whereas the actual `scale-14b-31b/` bundle has `0` hygiene findings and `r4_scripts_passed=1/1`), leaving **`8` non-blocking P2 hardening/polish notes** (`R2-P2-1..8`).
  - **Scientific Outcome Assessment:** Frozen live H200 `results.json` (`c3271f8c...`, `payload_sha256: 27cfc9fc...`, spend `$1.0584`) is **100% bit-identical** to R1 (`0` lines modified), and headline verdict **`MIXED_PARTIAL_FALSIFICATION_AT_SCALE`** (`Gate 1 PROMOTE` `90.85%`, `Gate 2 FALSIFIED_AT_SCALE`, `Gate 3 FALSIFIED_AT_SCALE`, `N0`) stands completely verified.

---

## 1. Audited Target & Anchor SHA-256 Manifest (`5` Target Files + `1` Locked Prereg)

| File | Lines | Bytes | SHA-256 | R1 Comparison |
| :--- | :---: | :---: | :--- | :--- |
| `scale-14b-31b/REPORT.md` | 76 | 9,717 | `c68e0a78a0a1c883654087f4ff612a1dde1a0ba264e9acf38fde1d7dc62667c6` | Updated (`P1-1`/`P1-3`/`P2-1..2`/`P2-4..5`/`P2-7`) |
| `scale-14b-31b/SHA256SUMS` | 4 | 322 | `bacce7bd58a5cb038dbd83d2681072104bcb42bdbbec463e07a59d7525e89f79` | Updated (`4/4 OK`) |
| `scale-14b-31b/results.json` | 14,453 | 450,279 | `c3271f8c056ddc84effa47a8d961987fbf0b76643b6c84c900e3d7f2e9a69c65` | **UNCHANGED bit-for-bit** (`payload_sha256: 27cfc9fc...`) |
| `scale-14b-31b/run_modal_scale.py` | 1,486 | 72,273 | `5c42b73d37aa4b14203f45b95fec82bdc2e23a22f31b179f1ecc7b983fb7f5a1` | Updated (`P1-1`/`P1-3`/`P2-3`/`P2-5..6`) |
| `scale-14b-31b/verify_scale.py` | 2,910 | 145,770 | `c9e1eebe22e14ecc5d95099e85c3291069b8da5a639d61b8c497f9072eaf0e65` | Updated (`P1-1..3`/`P2-1..5`/`P2-7..8`) |
| `verification/prereg/PREREG_EXP_TI_SCALE_01.json` | 36 | 2,806 | `17a7d806e72a7bdc290a636379aa83c46354a106a716fb5440374912587dda31` | **UNCHANGED bit-for-bit** |
| **Snapshot Isolation & Parity:** `diff -u` vs `scale-14b-31b/` | 5 | 678,361 | `POST_RUN_DIFF_RC=0` (`100%` match; `chmod -R a-w`) | Clean |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

All local deterministic checks ran read-only with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` and `0` GPU / weight loads:

- **`SHA256SUMS` Verification (`sha256sum -c SHA256SUMS`):** **PASS (`4/4 OK`)** on `REPORT.md`, `results.json`, `run_modal_scale.py`, `verify_scale.py`.
- **`3x -I` Parity (`$HOME/.venvs/aletheia-gpu/bin/python3` in `-I -B`, `-I -O -B`, `-I -B -W error`, `RC=0/0/0`, `stderr=""`):**
  - **Zero-Arg Default (`verify_scale.py`):** **PASS** (`5,379` B, `sha256: fdc2e3eb84721354313e770b34c80decba6d18148eb4f11b1787294b9fbf754f`, bit-identical across all `3` modes).
  - **`verify_scale.py --check --test`:** **PASS** (`5,379` B, `sha256: fdc2e3eb84721354313e770b34c80decba6d18148eb4f11b1787294b9fbf754f`, **`ZERO_ARG_MATCHES_CHECK_TEST=True`**; `overall_status: "MIXED_PARTIAL_FALSIFICATION_AT_SCALE"`, `gates_passed_count: 1`, `hygiene_files_checked: 5`, `sha256sums_verified: 4`, `payload_sha256: 27cfc9fc658ecc11015724eb1fe1d4dc6c9a31d39419b3c8562c70c12aa00468`, and **`124/124`** pure-stdlib negative controls PASS).
  - **`verify_scale.py --verify-3x-parity`:** **PASS** (`310` B, `sha256: f39b431450fb41c1aa36e1cdeb87521c999da39e9b181cfefa0afa474f5b2f7e`, `bit_exact: true`, `zero_arg_matches_check_test: true`).
  - **`verify_scale.py --cpu-preflight --with-torch`:** **PASS** (`1,751` B, `64` lines, `sha256: ec5de877b602f483536745824168fd119c9b8fa7220ab9ae0b4a9db2e59e666b`; `synthetic_henrici_nonnormal: 0.889969`, `synthetic_henrici_normal: 0.0`, `synthetic_schur_henrici_nonnormal: 0.979692`, `synthetic_schur_henrici_normal: 0.0`, `gemma4_rope_512_parity: {parity_ok: true, max_abs_err: 0.0}`, `gemma4_rope_sliding_parity: {parity_ok: true, max_abs_err: 0.0}`, `torch_bf16_cast_probe: {h4=0.0, h16=0.0, had163=0.0, h8_unnorm=0.0, h8_norm=0.00060422}`, `negative_controls_passed: 124`).
  - **Isolated `--render` Roundtrip (`3x -I` on temporary `/tmp` copies):** **PASS (`RC=0/0/0`)**, bit-identical stdout (`506a3656c0a2...`), reproducing `REPORT.md` (`c68e0a78a0a1...`), `results.json` (`c3271f8c056d...`), and `SHA256SUMS` (`bacce7bd58a5...`) **100% byte-for-byte**.
- **`aletheia audit-check`:**
  - `scale-14b-31b --scripts verify_scale.py --safety-scan --include-host-hygiene --strict-ancestors`: **PASS (`0` findings)** across `5` files (`py=2`, `json=1`, `crlf=0`, `pycache=0`, `leak=0`, `syntax_error=0`, `bare_assert=0`, `unseeded_rng_warning=0`, `json_error=0`, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `ancestor_permission=0`, `safety=0`, `symlink=0`, `non_regular=0`).
  - Full repo `$HOME/Projects/transverse-interp --safety-scan --include-host-hygiene`: **PASS (`0` findings)** across `116` files (`py=13`, `json=49`, `crlf=0`, `pycache=0`, `leak=0`, `safety=0`).
  - `PREREG_EXP_TI_SCALE_01.json --safety-scan --include-host-hygiene`: **PASS (`0` findings)**.
- **`aletheia mutate` (`--work-root .../scale-14b-31b --test-cmd "python3 -I -B verify_scale.py --test" --guards require --workers 4 --timeout 5 --no-boundaries --max-mutants 0 --json`):**
  - `null_mutant: passed`, `total_mutants: 162`, `killed: 123`, `survived: 39`, **`kill_rate_pct: 75.93`** (up from `19/139 = 13.67%` in R1). All `39` survivors verified directly: `15` are inside `run_cpu_preflight()` (`numpy`/`torch`, outside `--test`), `5` (`L713, 742, 786, 1203, 1322..1367` subset = `7` total) are inside `numpy`/RoPE pre-flight helpers, `2` (`L2339, 2891`) are in `--verify-3x-parity`, `3` (`L2359, 2369, 2420`) are inside `run_negative_control_tests` self-checks, `2` (`M079` `L1455`, `M130` `L2264`) are masked by downstream equivalent checks (`L1658`, `L2272`), `1` (`M038` `L562`) is masked by `L563` `stem4_overlap == 0`, and the remaining `9` (`L364, 366, 404, 424, 638, 664, 2267, 2303`) are defensive invariants / unreachable post-loop guards.
- **Independent Python Cross-Check (`results.json` <-> `REPORT.md`):**
  - `qwen3_14b`: `k64_med=77087.7030` (`77087.7`), `henrici_nn` scaled/unscaled `0.131990/0.134282` (`0.1320/0.1343`), `layer_scalar` `[1.000000, 1.000000]`, L0 `0.516968/0.515368`, E2B-frac `0.4365x (p=0.9525)`.
  - `gemma4_26b`: `k64_med=54.5632` (`54.6`), `henrici_nn` scaled `0.348124/0.346258` (`0.3481/0.3463`) vs unscaled `0.528942/0.527554` (`0.5289/0.5276`), `layer_scalar` `[0.070312, 0.816406]`, L0 `s=0.070312` (`0.000052/0.000028` vs `0.571210/0.686573`), E2B-frac `0.9485x (p=0.5957)` vs unscaled `1.0285x (p=0.1864)`; L9 `v_r=0.256628`, `perm99_r=0.234577`, `count_preserving_r99=0.224084`, `v_c=0.537824`, `v_decoy_wc=0.662427`.
  - `gemma4_31b`: `k64_med=49.5212` (`49.5`), `henrici_nn` scaled `0.340441/0.340696` (`0.3404/0.3407`) vs unscaled `0.510167/0.517220` (`0.5102/0.5172`), `layer_scalar` `[0.036377, 0.992188]`, L0 `s=0.089355` (`0.000004/0.000013` vs `0.652490/1.043750`), E2B-frac `0.8871x (p=0.7486)` vs unscaled `1.0164x (p=0.3668)`.
  - Gate-3 signed `V_r` peak changes (`+2.65%/+5.94%/+5.35%`, `+1.28%/+3.40%/+0.48%`, `-10.83%/-12.08%/+9.03%`) and `had163_beats_rand_orth_cr_peak_drop=False` (`0/3`) verified 100% against `results.json`.

---

## 3. R1 Finding Closure Matrix (`3/3 P1` + `8/8 P2` — ALL `11/11` CLOSED)

| R1 ID | Status | Verified Code & Output Evidence | Closure Summary |
| :--- | :---: | :--- | :--- |
| **`P1-1`** | **CLOSED** | `verify_scale.py:95,1411,1816,2361-2363,2497`; `run_modal_scale.py:45,643,1451`; `REPORT.md:7`; `PREREG_EXP_TI_SCALE_01.json:15` | `SPEND_CAP_USD = 2.50` reconciled in both scripts (with runtime parity check at `run_modal_scale.py:643`), dead `BUDGET_TARGET_USD` removed, `2.50` boundary passes and `2.51` raises `BUDGET_EXCEEDED`, `REPORT.md:7` shows `<= $2.50`, live spend `$1.0584` (`results.json:3604`) intact. |
| **`P1-2`** | **CLOSED** | `verify_scale.py:111-115,2261-2278,2280-2350,2608-2629,2848-2850,2888-2903` | Zero-arg `verify_scale.py` defaults to `--check --test` (`RC=0` across `3x -I`, bit-identical `fdc2e3eb...` to `--check --test`); `audit-check --scripts` R4 passes **`1/1`**; `verify_results_bundle` executes 2-pass replay comparison; `--verify-3x-parity` runs all `3` isolated modes (`f39b4314...`); `6` negative replay controls verified. |
| **`P1-3`** | **CLOSED** | `verify_scale.py:770-845,1468-1470,1841-1889,2745-2750,2824-2827`; `run_modal_scale.py:8-9,1116-1130,1172-1182`; `REPORT.md:20-31` | Documented exact commutator formula `||JJ^T - J^TJ||_F / (||J||_F^2 + 1e-12)` vs classical Schur departure; added complex-eigenvalue-safe `schur_henrici_nn` (`sqrt(max(0, ||J||_F^2 - sum|lam_i|^2)) / (||J||_F + 1e-12)`) in `analyze_projected_jacobian_np`, CPU pre-flight, and future GPU runs; validated `_unscaled` & `layer_scalar` in `evaluate_results`; surfaced all exact `_unscaled` means, E2B-frac ratios, `layer_scalar` ranges, and L0 contrasts in `REPORT.md` §2. |
| **`P2-1`** | **CLOSED** | `verify_scale.py:617-625,1856,2359`; `REPORT.md:24-26,72` | Replaced upper-median indexing with conventional midpoint `_median_f()`; `REPORT.md` reports `77087.7`, `54.6`, and `49.5` (verified exact against `results.json`). |
| **`P2-2`** | **CLOSED** | `verify_scale.py:1677-1678,1807,1837,1919-1925,1982`; `REPORT.md:18,44-50,76` | Surfaced signed peak `V_r` `%` changes, `cr_peak_abs_rel_err`, and `Had.16.3` vs `RandOrth16` (`wins_vs_rand_orth=0/3`) in §1, §4, and §7. |
| **`P2-3`** | **CLOSED** | `run_modal_scale.py:43-44,1421,1428,1434`; `verify_scale.py:1412-1414,2498` | Added `volume_name_sha256_prefix` (`16` lowercase hex) & `modal_app_name` logging + schema guard; `0` internal IDs leaked across all `116` repo files. |
| **`P2-4`** | **CLOSED** | `verify_scale.py:99-110,627-653,1422-1427,1804-1806,1817,2504-2508`; `REPORT.md:8` | Added `NVML_FATAL_THROTTLE_MASK = 0xE8` gating + `5` negative controls and surfaced `throttle_mask=0x5 (GpuIdle|SwPowerCap; fatal_hw_bits=0x0)`. |
| **`P2-5`** | **CLOSED** | `verify_scale.py:1342-1378,1475-1478,1957-1968,2534-2535,2781-2789`; `run_modal_scale.py:839-849`; `REPORT.md:67-68` | Added `verify_gemma4_sliding_rope_parity_np()` with positive + negative preflight tests, wired into `run_modal_scale.py` & optional `evaluate_results` check, and documented `25/30` and `50/60` sliding counts in §6. |
| **`P2-6`** | **CLOSED** | `run_modal_scale.py:53-60,325,336,1415-1420,1436`; `verify_scale.py:1415-1417,2499` | Pinned image deps (`6` exact, `2` bounded ranges), added `runtime_versions` telemetry, and tightened `_fast_svd_torch_f64` Gram-eigh fallback from `1e-11` to `1e-8` in both branches. |
| **`P2-7`** | **CLOSED** | `verify_scale.py:1971-1985`; `REPORT.md:70-76` | Added §7 documenting `mean_abs_cos` 64-row batch prefix proxy, FP32 pre-BF16 SQNR, Von Neumann ceiling exactness vs heuristic, and G26 L9 `v_r` vs `v_c`/`v_decoy_wc`. |
| **`P2-8`** | **CLOSED** | `verify_scale.py:2352-2683`; `aletheia mutate` (`123/162 = 75.93%`) | Expanded `--test` from `16` to `124` non-vacuous negative controls covering strict JSON, nofollow I/O, corpus overlap, `evaluate_results`, `volume_read_only`, NVML, R5 replay, hygiene, and `SHA256SUMS`; mutation kill rate rose `13.67% -> 75.93%`. |

---

## 4. R2 Findings (`0 P0 | 0 P1 | 8 P2` Non-Blocking Hardening Notes)

### `[P0]` Critical — None
### `[P1]` Significant — None
### `[P2]` Minor / Non-Blocking (`8` Items — Follow-Up Polish Only)

1. **`R2-P2-1` — `REPORT.md` §3 / §7 Von Neumann ceiling label clarity (`REPORT.md:35,75`; `verify_scale.py:940-944`):** §7 states `(never exceeded empirically)`, which holds for isotropic `sR` (`0.0021..0.1501 <= 0.3428..0.9712`), whereas anisotropic `W_white` (`0.6728 > 0.3689`, `0.7072 > 0.3428`) is not bounded by that isotropic Procrustes ceiling. Labeling the column `Von Neumann Ceil (sR only)` avoids reader confusion.
2. **`R2-P2-2` — Unguarded nested numeric reads in `evaluate_results` (`verify_scale.py:1508-1518,1659-1662,1675,1689-1693,1707-1709`):** Nested alignment/polymer fields use direct `float(row[...][...])` / `int(ad[...])` instead of `_is_real_num` / `_is_real_int` + `require`, so malformed nested fields raise `KeyError`/`ValueError` rather than coded `VerificationError` (frozen payload remains protected by `payload_sha256` + `strict_json_eq` + `_check_json_clean`).
3. **`R2-P2-3` — NVML unknown/unhandled bits & `nvml_complete` conjunction test coverage (`verify_scale.py:99-110,627-653,1422-1443,2501-2508`):** `parse_nvml_throttle_mask` tolerates bits outside `0x1FF` (`Other(0x...)` rather than failing closed on unknown bits), and `--test` does not yet exercise `0x20` (`SwThermal`), `telemetry_complete=False`, `thr_fail=1`, `poll_ok<10`, `thr_ok<10`, `avg_w`, `energy_wh`, or `estimated_spend_usd < 0`.
4. **`R2-P2-4` — `nofollow_write_ro_dir` test fragility under UID 0 (`verify_scale.py:2434-2440`):** `chmod 0o555` rejects writes cleanly on non-root hosts (`124/124` PASS), but would succeed under root / `CAP_DAC_OVERRIDE` containers unless gated on `os.geteuid() != 0` or using a root-proof `ENOTDIR` target.
5. **`R2-P2-5` — BF16 autograd VJP precision floor at small `layer_scalar` (`run_modal_scale.py:1054,1087,1108-1115`):** `hv` is a `bfloat16` leaf during `torch.autograd.grad`, placing scaled Gemma-4 L0 commutator values (`5.2e-05`, `4e-06`) near the BF16 round-off floor (Gate 2 is unaffected since `num_kv_shared_layers == 0` and `_unscaled` values `~0.57–1.04` sit well above noise).
6. **`R2-P2-6` — Silent fallback when `abs(l_scalar) <= 1e-6` (`run_modal_scale.py:1118-1125`; `verify_scale.py:1468-1470`):** Near-zero `layer_scalar` falls back silently to storing the scaled value in `*_unscaled` without an explicit flag (not triggered live; min live `|s| = 0.036377`).
7. **`R2-P2-7` — `nofollow` I/O cleanup on `VerificationError` (`verify_scale.py:363,373-380,424-435`):** `_open_dir_chain_nofollow` resolves relative paths before walking and catches `OSError` (not `VerificationError` on `BAD_PATH`), and `write_regular_file_atomic` catches `OSError` around temp unlink rather than `BaseException` (triggered only if short-write `require` fires).
8. **`R2-P2-8` — Frozen payload pre-R1 optional provenance & 2 range-pinned packages (`results.json:3602-3625`; `run_modal_scale.py:55,59`):** As expected from preserving the frozen live H200 `results.json` untouched (`27cfc9fc...`), `volume_name_sha256_prefix`, `runtime_versions`, `schur_henrici_nn_*`, and `gemma4_rope_sliding_parity` apply to future GPU runs (`REPORT.md:28,67-68` disclose this accurately); `accelerate` and `nvidia-ml-py` remain range-pinned rather than `==`-pinned.

---

## 5. Router Normalization Notes

- **External `R2-2` Excluded as Snapshot-Harness Artifact:** The external reviewer logged `R2-2` because the isolated read-only snapshot `r2/` placed `PREREG_LOCKED.json` and `R1_CHECKLIST.md` inside `MODULE_DIR` so the `--safe-mode` external CLI could read them, causing `check_module_hygiene(MODULE_DIR)` inside `r2/` to match `RX_INTERNAL`. Router deterministic verification confirmed `$HOME/Projects/transverse-interp/scale-14b-31b/` contains only the `5` clean bundle files, passing zero-arg `3x -I` (`RC=0`), `check_module_hygiene` (`0` findings), and `aletheia audit-check --scripts verify_scale.py` (`r4_scripts_passed=1/1`, `0` findings).
- **Line-Citation Normalizations:** In `$HOME/Projects/expedition/scratch/BLIND_AUDIT_EXP_TI_SCALE_01_R2_QWEN.md`, normalized minor line citations to exact verified lines (`verify_scale.py:790-791` commutator, `796-799` Schur, `1468-1470` `_unscaled` checks, `1475-1478` sliding RoPE check; `REPORT.md:24-26` medians, `28-31` L0 notes, `48-50` §4 rows, `67-68` §6 RoPE; `results.json:3755,3877,4065,4068,6259-6268`).
- **Final Clearance:** All `3/3` P1 and `8/8` P2 findings from R1 are **CLOSED**. Ready for wave-level completion (`0` P0, `0` P1; local branch `feat/exp-ti-scale-01@e8dc896e54bd`, `0` push/PR).
