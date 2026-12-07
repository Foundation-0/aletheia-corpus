# SOP-11 / SOP-20 R3 External 2-CLI Adversarial Audit Report — Track S232 (`Silqing-2.0` / `Flagship #1`) + HF Staging Hygiene

- **Audit Target:** `$HOME/Projects/expedition/track-s232-silqing-v2/` (`15` files) + `$HOME/hf-releases/staging-silqing-2.0/` lightweight text/JSON bundle (`8` text/JSON files in snapshot: `README.md`, `config.json`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `silqing_verification_receipt.json`, `special_tokens_map.json`, `tokenizer_config.json`; `0` `.slqi`/tokenizer binaries copied into snapshot).
- **Upstream Claimed Verdict (`STAGE1_VERDICT.json`):** `overall_status = "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"`, `IN_SCRIPT_ALL_PASS = false`, `KG-SQ3-1 = false` (`WT2 +0.0124`, `Passkey 40/40`, `Countdown +0.0009`, `GSM8K +0.0258 > +0.02`), `KG-SQ3-2 = true` (`B=1 1.371e-5`, `B=2 pos=0..259 3.529e-5`, `b1_seq1031_max_logit_err 8.392e-5`, `B=16 2.131e-4`), `KG-SQ3-3 = false` (`cold_stall = 0.3439 > 0.25`), `KG-SQ3-4 = false` (`B=1 K=3 36.47 < 48.0`, `B=16 K=3 134.07 < 155.0`), `KG-SQ3-5_in_script = true` (`115` R5 probes blocked).
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `0` GPU loads, `0` Claude invocations, `0` HF uploads), blind prompt (`AUDIT_PROMPT.txt`, zero CLI/model/vendor/tier/home-path/SOP/council names), read-only snapshot `$HOME/.cache/aletheia-snaps/s232_r3_audit/` (`a-w`), cleanly deleted post-verdict.
- **Joint Adjudicated R3 Disposition:** **`NEEDS-FIX`** — **`CRIT=0 | HIGH=0 | MED=1 | LOW=3`** (`3/3` R2 findings **`CLOSED`**; `1` residual `MED` receipt root-metadata / closed-keyset gap in `verify_staging_bundle` + `3` non-blocking `LOW` doc/provenance/portability items).
  - **Raw External Verdicts:**
    - `vibe` (`mistral-large-4-0`): **`PASS | CRIT=0 | HIGH=0 | MED=0 | LOW=1`** (`RC=0`, `3/3` R2 `CLOSED`; `1` cosmetic `LOW` header provenance label).
    - `qwen` (`qwen4-max`): **`NEEDS-FIX | CRIT=0 | HIGH=0 | MED=1 | LOW=2`** (`RC=0`, `3/3` R2 `CLOSED`; `1` `MED` unbound receipt root metadata + closed-keyset gap + `2` `LOW` doc/portability items).

---

## 1. R2 Closure Matrix (`3/3 CLOSED`)

| R2 ID | Summary | R3 Status | Verified Evidence |
| :--- | :--- | :--- | :--- |
| **`S232-R2-M1`** | `verify_staging_bundle` hashes all non-weight `SHA256SUMS` entries, binds `file_sha256` & 6 receipt sections, + R5 probes | **CLOSED** | `verify_s232_silqing_v2.py:2296-2306` (`STAGING_REQUIRED_NONWEIGHT_FILES` lists all `8` non-weight files incl. `LICENSE`, `special_tokens_map.json`, `tokenizer.json`, `tokenizer_config.json`; `STAGING_REQUIRED_ALL_FILES` adds `inkling2_formb.slqi`), `:2330-2351` (hashes all `8` non-weight files + pins `.slqi` sum & optional `verify_weights_hash`), `:2360-2361` (`STAGING_RCPT_FILE_SHA256` binds `receipt["file_sha256"]` to `SHA256SUMS` minus self), `:2381-2465` (binds `calibrated_kv_centroids`, `exact_kv_algebra`, `compile_and_sass`, `artifact`, `parity_and_safety`, `evaluation_summary`), `:2796-2821` (`r2_m1_*` R5 probes; total `115` R5 probes blocked). |
| **`S232-R2-L1`** | Stale R5 banner comment (`>= 44` -> `>= 64`) | **CLOSED** | `verify_s232_silqing_v2.py:2044` updated to `# Comprehensive R5 Must-Fail Negative-Control Probes (>= 64 Named Codes; 115 Live)`, aligned with `PREREGISTRATION.json` (`min_r5_probes_blocked = 64`) and `test_s232_cpu.py:232`. |
| **`S232-R2-L2`** | Stale pre-R2 numbers in `SILQING_REPO_SYNC_NOTES.md` | **CLOSED** | `SILQING_REPO_SYNC_NOTES.md:38-42` §2.2 refreshed to final R2 figures (`WT2 +0.0124/+0.0434`, `B=2 err 3.529e-5`, `GSM8K +0.0258`, `B=1 K=3 36.47 tok/s`, `cold_stall = 0.3439`, `B=16 K=3 134.07 tok/s` `+11.0%` over `120.74 tok/s`). |

---

## 2. Adjudicated New / Remaining R3 Findings (`0 CRIT / 0 HIGH / 1 MED / 3 LOW`)

### `MED` Findings (`1`)

1. **`S232-R3-M1` [`Qwen MED-1`, Direct-Verified] — `verify_staging_bundle` leaves 9 of 24 receipt root keys unbound and lacks a closed-keyset guard.**
   - **Location:** `verify_s232_silqing_v2.py:2353-2469` (`verify_staging_bundle`), `staging-silqing-2.0/silqing_verification_receipt.json` (`24` root keys).
   - **Evidence:** `verify_staging_bundle` binds `15` root keys (`prereg_sha256`, `arch_sha256`, `energy_power_status`, `file_sha256`, `gate_summary`, `nvml_benchmarks`, `quality`, `t32k_arena_live`, `calibrated_kv_centroids`, `exact_kv_algebra`, `compile_and_sass`, `artifact`, `parity_and_safety`, `evaluation_summary`, `overall_status`), but never validates the remaining `9` root keys (`selected_default_kv_profile`, `energy_disclaimer`, `upstream_license`, `upstream_license_link`, `upstream_model`, `github_repo`, `huggingface_repo`, `release_stage`, `schema`) or rejects unexpected extra root keys.
   - **Fix:** Bind all `9` remaining receipt root keys to `verdict` / `prereg["governance"]` / expected constants, assert `set(rcpt.keys()) == EXPECTED_RECEIPT_ROOT_KEYS`, and add corresponding R5 negative-control probes.

### `LOW` Findings (`3`)

1. **`S232-R3-L1` [`Vibe LOW-1`, Direct-Verified] — Prior-generation track provenance in header comments.**
   - `silqing_avx512.c:2` and `silqing_arena.hpp:2` still carry `Silqing (Track S185 / EXP-Q83)` header comments (cosmetic only; non-public track headers).
2. **`S232-R3-L2` [`Qwen LOW-1`, Direct-Verified] — Minor telemetry field-name mismatch in `staging/README.md:120`.**
   - `README.md:120` lists `gpu_temp_c` / `gpu_temp_max_c` whereas `silqing_verification_receipt.json` logs `gpu_temp_mean_c` / `gpu_temp_max_c` / `peak_temp_c`.
3. **`S232-R3-L3` [`Qwen LOW-2`, Direct-Verified] — Python-version-conditional R5 probe count (`115` on `>=3.12`, `114` on `<3.12`).**
   - `verify_s232_silqing_v2.py:2530-2531` runs `ast_dup_type_alias` only when `sys.version_info >= (3, 12)`. `--check` fails closed via `R5_COUNT_SYNC` (`L3801`) on older interpreters; document or make the probe unconditional.

---

## 3. Independent CPU-Only Pre-Checks & Staging Hygiene

1. **`aletheia audit-check` (`--safety-scan --include-host-hygiene --strict-ancestors`):** `PASS` (`0` leaks, `0` safety findings, `0` ancestor permission findings, `0` unseeded RNG warnings across `15` track files; `0` findings on this report).
2. **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `PASS` with bit-identical output across all `9` runs (`verify_s232_silqing_v2.py --check`, `--check-staging`, `test_s232_cpu.py`: `r5_probes_blocked = 115`, `staging_files_verified = 9`, `freivalds_detected = 64/64`, `kv_h8_had163_ortho_err = 0.0`, `cpp_cpu_selftest = "PASS"`, `verify_cpu_selftest = "PASS"`, `verdict_payload_sha256 = 4f368fb91dfb1f14b3bab7a2961e6c46d23bdfd3bd1dba03b1ecf2c419c0ec6c`).
3. **Staging Checksums & Dry-Run Gate:** `sha256sum -c SHA256SUMS` `9/9 OK`; `publish_hf_artifact.sh --type model --repo ahrazzle/Silqing-2.0 --dir "$HOME/hf-releases/staging-silqing-2.0" --dry-run` `PASS` (`GATE_ROOT_CONFIG=PASS`, `GATE_LICENSE=PASS`, `GATE_README_FETCH=PASS`, `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS`, `GATE_SHA256SUMS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS`, `DRY_RUN_COMPLETE=PASS`; `0` uploads performed).
