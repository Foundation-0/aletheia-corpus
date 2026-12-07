# SOP-11 / SOP-20 R5 External 2-CLI Adversarial Audit Report — Track S232 (`Silqing-2.0` / `Flagship #1`) + HF Staging Hygiene

- **Audit Target:** `$HOME/Projects/expedition/track-s232-silqing-v2/` (`15` files) + `$HOME/hf-releases/staging-silqing-2.0/` lightweight text/JSON bundle (`8` text/JSON files in snapshot: `README.md`, `config.json`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `silqing_verification_receipt.json`, `special_tokens_map.json`, `tokenizer_config.json`; `0` `.slqi`/tokenizer binaries copied into snapshot).
- **Upstream Claimed Verdict (`STAGE1_VERDICT.json`):** `overall_status = "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"`, `in_script_all_pass = false`, `r5_probes_blocked = 130`, `prereg_sha256 = 7e4de3424c39728ac53d8391a6e5145a633e75519512c671baec3b2070ac027b`, `verdict_payload_sha256 = a0ffe8e2101702bf01efd917ee0b55b5e7c081a9ea2b23177c3daeda37a015f5`.
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `0` GPU loads, `0` Claude invocations, `0` HF uploads), blind prompt (`AUDIT_PROMPT.txt`, zero CLI/model/vendor/tier/home-path/SOP/council names), read-only snapshot `$HOME/.cache/aletheia-snaps/s232_r5_audit/` (`a-w`), cleanly deleted post-verdict.
- **Joint Adjudicated R5 Disposition:** **`PASS`** — **`CRIT=0 | HIGH=0 | MED=0 | LOW=4`** (`S232-R4-M1`, `S232-R4-L1`, and `S232-R4-L2` all **`CLOSED`**; `0` CRIT/HIGH/MED regressions; `4` non-blocking **`LOW`** observations).
  - **Raw External Verdicts:**
    - `vibe` (`mistral-large-4-0`): **`PASS | CRIT=0 | HIGH=0 | MED=0 | LOW=2`** (`RC=0`; `S232-R4-M1`, `S232-R4-L1`, `S232-R4-L2` all `CLOSED`).
    - `qwen` (`qwen4-max`): **`PASS | CRIT=0 | HIGH=0 | MED=0 | LOW=2`** (`RC=0`; `S232-R4-M1`, `S232-R4-L1`, `S232-R4-L2` all `CLOSED`).

---

## 1. R4 Closure Matrix (`3/3 CLOSED`)

| R4 ID | Summary | R5 Status | Verified Evidence |
| :--- | :--- | :--- | :--- |
| **`S232-R4-M1`** | Internal track/experiment/round IDs in public `staging/silqing_verification_receipt.json` + fail-closed regex + `130` R5 probes | **CLOSED** | `verify_s232_silqing_v2.py` enforces `STAGING_INTERNAL_ID_RE` fail-closed across all `8` authored staging text/JSON files (`STAGING_INTERNAL_ID`) and binds `4` dedicated R4 tamper probes (`_r2_sync`, `s216_`, `p223a_`, `Track S232`). Live `3x -I` reports `r5_probes_blocked = 130`, synced across `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `staging/silqing_verification_receipt.json` (`R5_COUNT_SYNC`). Zero `s216`/`p223a`/`r2_sync`/`s185`/`exp-q` hits in `staging/`. |
| **`S232-R4-L1`** | Residual `S185` / `EXP-Q83` provenance comments in track-internal C/CUDA headers | **CLOSED** | Exhaustive scan across `silqing_avx512.c`, `silqing_bench_sm86.cu`, `silqing_kernels_sm86.cu`, `silqing_engine.hpp`, and remaining track sources confirms `0` occurrences of `S185` / `EXP-Q83`; build paths uniformly use `/tmp/s232_build`. |
| **`S232-R4-L2`** | `provenance_tag` vs `energy_power_status` label mismatch in `staging/README.md` | **CLOSED** | `staging/README.md` uses `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"`, matching `staging/silqing_verification_receipt.json` and `STAGE1_VERDICT.json`; `0` occurrences of `provenance_tag` in `staging/`. |

---

## 2. Adjudicated Non-Blocking `LOW` Observations (`0 CRIT / 0 HIGH / 0 MED / 4 LOW`)

1. **`S232-R5-L1` [`Qwen LOW-1`, Direct-Verified] — Residual `"r5_probes_ge_min": true` key in `staging/silqing_verification_receipt.json:148`.**
   - Cosmetic internal audit-round term inside `gate_5_details` (whereas top-level `evaluation_summary` uses `negative_control_probes_blocked`); non-blocking.
2. **`S232-R5-L2` [`Vibe LOW-1`, Direct-Verified] — Prior-generation `S184b` comment in `track/silqing_kernels_sm86.cu:3`.**
   - `// Ported from SiliGemma 1.0 (S184b) and extended for Inkling-2-Mini Loop + Form B:` — track-internal comment only; not in public staging.
3. **`S232-R5-L3` [`Vibe LOW-2`, Direct-Verified] — Public `aletheia` tag/reference in `staging/README.md:13`.**
   - Frontmatter tag `- aletheia` and stack table reference; non-blocking.
4. **`S232-R5-L4` [`Qwen LOW-2`, Direct-Verified] — Stale `126 Live` comment in `track/verify_s232_silqing_v2.py:2044`.**
   - Section header comment reads `126 Live` while `130` live R5 probes execute and are enforced by `R5_COUNT_SYNC`; documentation drift only.

---

## 3. Independent CPU-Only Pre-Checks & Staging Hygiene

1. **`aletheia audit-check` (`--safety-scan --include-host-hygiene --strict-ancestors`):** `PASS` (`0` leaks, `0` safety findings, `0` ancestor permission findings, `0` unseeded RNG warnings across `15` track files; `0` findings on this report).
2. **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `PASS` with bit-identical output across all `9` runs (`verify_s232_silqing_v2.py --check`, `--check-staging`, `test_s232_cpu.py`: `r5_probes_blocked = 130`, `staging_files_verified = 9`, `freivalds_detected = 64/64`, `kv_h8_had163_ortho_err = 0.0`, `cpp_cpu_selftest = "PASS"`, `verify_cpu_selftest = "PASS"`, `prereg_sha256 = 7e4de3424c39728ac53d8391a6e5145a633e75519512c671baec3b2070ac027b`, `verdict_payload_sha256 = a0ffe8e2101702bf01efd917ee0b55b5e7c081a9ea2b23177c3daeda37a015f5`).
3. **Staging Checksums & Dry-Run Gate:** `sha256sum -c SHA256SUMS` `9/9 OK`; `publish_hf_artifact.sh --type model --repo ahrazzle/Silqing-2.0 --dir "$HOME/hf-releases/staging-silqing-2.0" --message "R5 dry-run gate verification" --dry-run` `PASS` (`GATE_ROOT_CONFIG=PASS`, `GATE_LICENSE=PASS`, `GATE_README_FETCH=PASS`, `GATE_NO_PYCACHE=PASS`, `GATE_LEAK_SCAN=PASS`, `GATE_INTERNAL_IDS=PASS`, `GATE_SHA256SUMS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS`, `DRY_RUN_COMPLETE=PASS`; `0` uploads performed).
