# SOP-11 / SOP-20 R4 External 2-CLI Adversarial Audit Report — Track S232 (`Silqing-2.0` / `Flagship #1`) + HF Staging Hygiene

- **Audit Target:** `$HOME/Projects/expedition/track-s232-silqing-v2/` (`15` files) + `$HOME/hf-releases/staging-silqing-2.0/` lightweight text/JSON bundle (`8` text/JSON files in snapshot: `README.md`, `config.json`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `silqing_verification_receipt.json`, `special_tokens_map.json`, `tokenizer_config.json`; `0` `.slqi`/tokenizer binaries copied into snapshot).
- **Upstream Claimed Verdict (`STAGE1_VERDICT.json`):** `overall_status = "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"`, `IN_SCRIPT_ALL_PASS = false`, `r5_probes_blocked = 126`, `prereg_sha256 = 7e4de3424c39728ac53d8391a6e5145a633e75519512c671baec3b2070ac027b`, `verdict_payload_sha256 = 5fd37114a49cbe544dab92b6462dc28c4fa2352dd6ce46195d848a057ce9fdba`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `0` GPU loads, `0` Claude invocations, `0` HF uploads), blind prompt (`AUDIT_PROMPT.txt`, zero CLI/model/vendor/tier/home-path/SOP/council names), read-only snapshot `$HOME/.cache/aletheia-snaps/s232_r4_audit/` (`a-w`), cleanly deleted post-verdict.
- **Joint Adjudicated R4 Disposition:** **`NEEDS-FIX`** — **`CRIT=0 | HIGH=0 | MED=1 | LOW=2`** (`S232-R3-M1` and `S232-R3-L3` **`CLOSED`**; `S232-R3-L1` and `S232-R3-L2` **`PARTIAL`** with minor residuals -> `S232-R4-L1` / `S232-R4-L2`; `1` new **`MED`** public-receipt internal-ID hygiene finding `S232-R4-M1`).
  - **Raw External Verdicts:**
    - `vibe` (`mistral-large-4-0`): **`NEEDS-FIX | CRIT=0 | HIGH=0 | MED=0 | LOW=1`** (`RC=0`; `S232-R3-M1`, `S232-R3-L2`, `S232-R3-L3` `CLOSED`; `S232-R3-L1` `OPEN` residual).
    - `qwen` (`qwen4-max`): **`NEEDS-FIX | CRIT=0 | HIGH=0 | MED=1 | LOW=2`** (`RC=0`; `S232-R3-M1`, `S232-R3-L3` `CLOSED`; `S232-R3-L1`, `S232-R3-L2` `OPEN` residuals; `1` new `MED` internal IDs in `staging/silqing_verification_receipt.json`).

---

## 1. R3 Closure Matrix (`2/4 CLOSED`, `2/4 PARTIAL`)

| R3 ID | Summary | R4 Status | Verified Evidence |
| :--- | :--- | :--- | :--- |
| **`S232-R3-M1`** | Bind all `24/24` receipt root keys, enforce closed-keyset guard, + R5 probes | **CLOSED** | `verify_s232_silqing_v2.py:2310-2335` defines `EXPECTED_RECEIPT_ROOT_KEYS` (`24` keys); `build_expected_staging_receipt()` (`:2338-2436`) binds all `24/24` keys to verdict/prereg/constants; `verify_staging_bundle()` (`:2485-2488`) rejects `STAGING_RCPT_EXTRA_KEY` and `STAGING_RCPT_MISSING_KEY`; `:2510` runs `_strict_json_eq(expected_rcpt, rcpt)`. R5 probes (`:2786-2799`) block extra/missing keys and all `9` formerly-unbound keys; live `3x -I` reports `r5_probes_blocked = 126`. |
| **`S232-R3-L1`** | Prior-generation track provenance in header comments | **PARTIAL** | `silqing_arena.hpp:2` and `silqing_avx512.c:2` updated to `Silqing-2.0 (Track S232)`, **but** `silqing_avx512.c:15` still references `-o /tmp/s185_build/silqing_avx512_test`, `silqing_bench_sm86.cu:2` and `silqing_kernels_sm86.cu:2` retain `Silqing (Track S185 / EXP-Q83)`, and `silqing_engine.hpp:3245` references `verify_s185_silqing.py` (`-> S232-R4-L1`). |
| **`S232-R3-L2`** | Telemetry field-name mismatch in `staging/README.md` | **PARTIAL** | `staging/README.md:120` fixed (`gpu_temp_mean_c` / `gpu_temp_max_c` / `peak_temp_c` match receipt), **but** `staging/README.md:107` still reads `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED` whereas `silqing_verification_receipt.json:53` uses `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"` (`-> S232-R4-L2`). |
| **`S232-R3-L3`** | Python-version-conditional R5 probe count (`115` vs `114`) | **CLOSED** | `verify_s232_silqing_v2.py:2572-2575` pairs `if sys.version_info >= (3, 12):` with a balanced `else:` compat probe so `126` R5 probes execute unconditionally across Python versions, enforced fail-closed by `R5_COUNT_SYNC` (`:3782`). |

---

## 2. Adjudicated New / Remaining R4 Findings (`0 CRIT / 0 HIGH / 1 MED / 2 LOW`)

### `MED` Findings (`1`)

1. **`S232-R4-M1` [`Qwen MED-1`, Direct-Verified] — Internal track, experiment, and audit-round identifiers remain in public `staging/silqing_verification_receipt.json`.**
   - **Location & Evidence:**
     - `staging/silqing_verification_receipt.json:503`: `"release_stage": "v2_0_live_silicon_verified_r2_sync"` (embeds internal `r2` audit-round/sync tag).
     - `staging/silqing_verification_receipt.json:124-125`: `"s216_freivalds_64of64"`, `"s216_u129_guard_rc_m2"` (embeds internal track `s216`).
     - `staging/silqing_verification_receipt.json:189,190,237,238,285,286,333,334,381,382`: `"p223a_recall"`, `"p223a_stall_ratio"` across all `5` NVML arms (embeds internal experiment `p223a`).
   - **Note:** Values are grounded and match `STAGE1_VERDICT.json`, and `publish_hf_artifact.sh --dry-run` `GATE_INTERNAL_IDS` passed because its pattern targets `Track S*`/`EXP-Q*`/`KG-*`, not lowercase `r2_sync`/`s216_*`/`p223a_*`. However, `SOP-13` / `SILQING_REPO_SYNC_NOTES.md:42` require zero internal IDs in public staging artifacts.
   - **Fix:** Replace `v2_0_live_silicon_verified_r2_sync` (e.g., `v2_0_live_silicon_verified`), `s216_*` (e.g., `freivalds_64of64`, `u129_guard_rc_m2`), and `p223a_*` (e.g., `prefetch_recall`, `cold_stall_ratio`) in `verify_s232_silqing_v2.py` (`build_expected_staging_receipt()`), regenerate `silqing_verification_receipt.json`, and update `SHA256SUMS`.

### `LOW` Findings (`2`)

1. **`S232-R4-L1` [`Vibe LOW-1`, `Qwen LOW-1`, Direct-Verified] — Residual prior-generation (`S185` / `EXP-Q83`) provenance comments in track-internal C/CUDA headers.**
   - `silqing_avx512.c:15` (`-o /tmp/s185_build/silqing_avx512_test`), `silqing_bench_sm86.cu:2` (`Track S185 / EXP-Q83`), `silqing_kernels_sm86.cu:2` (`Track S185 / EXP-Q83`), `silqing_engine.hpp:3245` (`verify_s185_silqing.py`). Internal track comments only; not in public staging.
2. **`S232-R4-L2` [`Qwen LOW-2`, Direct-Verified] — `provenance_tag` vs `energy_power_status` label mismatch in `staging/README.md:107`.**
   - `staging/README.md:107` writes `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`; `silqing_verification_receipt.json:53` uses `energy_power_status`.

---

## 3. Independent CPU-Only Pre-Checks & Staging Hygiene

1. **`aletheia audit-check` (`--safety-scan --include-host-hygiene --strict-ancestors`):** `PASS` (`0` leaks, `0` safety findings, `0` ancestor permission findings, `0` unseeded RNG warnings across `15` track files; `0` findings on this report).
2. **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `PASS` with bit-identical output across all `9` runs (`verify_s232_silqing_v2.py --check`, `--check-staging`, `test_s232_cpu.py`: `r5_probes_blocked = 126`, `staging_files_verified = 9`, `freivalds_detected = 64/64`, `kv_h8_had163_ortho_err = 0.0`, `cpp_cpu_selftest = "PASS"`, `verify_cpu_selftest = "PASS"`, `prereg_sha256 = 7e4de3424c39728ac53d8391a6e5145a633e75519512c671baec3b2070ac027b`, `verdict_payload_sha256 = 5fd37114a49cbe544dab92b6462dc28c4fa2352dd6ce46195d848a057ce9fdba`).
3. **Staging Checksums & Dry-Run Gate:** `sha256sum -c SHA256SUMS` `9/9 OK`; `publish_hf_artifact.sh --type model --repo ahrazzle/Silqing-2.0 --dir "$HOME/hf-releases/staging-silqing-2.0" --message "R4 dry-run gate verification" --dry-run` `PASS` (`GATE_ROOT_CONFIG=PASS`, `GATE_LICENSE=PASS`, `GATE_README_FETCH=PASS`, `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS`, `GATE_SHA256SUMS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS`, `DRY_RUN_COMPLETE=PASS`; `0` uploads performed).
