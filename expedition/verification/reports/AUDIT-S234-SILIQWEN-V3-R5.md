# Adversarial Audit Report: Track S234 (SiliQwen-3.0) — Round 5

- **Verdict:** `FAIL_FIX_REQUIRED` (Prior Round 4 finding `S234-R4-M1` verified `CLOSED`; 1 new `MEDIUM` `.slqw` SHA-256 byte-binding gap `S234-R5-M1` found by Auditor 2 and router-confirmed + `3` `LOW` items)
- **Verified Counts:** `0 CRITICAL / 0 HIGH / 1 MEDIUM / 3 LOW`
- **Auditors:** Blinded 2-CLI independent audit (`vibe` `mistral-large-4-0`, `RC=0`, `PASS` with `0C/0H/0M/2L`; `qwen` `qwen4-max`, `RC=0`, `FAIL_FIX_REQUIRED` with `0C/0H/1M/3L`)
- **Scope:** `$HOME/Projects/expedition/track-s234-siliqwen-v3/` + `$HOME/hf-releases/staging-siliqwen-3.0/` (CPU-only, zero GPU, zero HF upload)

## 1. Independent Pre-Checks (Router-Verified)

| Check | Command / Target | Result |
|---|---|---|
| Aletheia safety & hygiene | `aletheia audit-check ... --safety-scan --include-host-hygiene --strict-ancestors` | `PASS` (`10` files, `0` leaks, `0` safety findings, `0` ancestor permission findings) |
| Verifier `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) | `verify_s234_siliqwen_v3.py --check` | `PASS` (`61/61` R5 controls, `12` staging files, `HONEST_PARTIAL_KILL_GATE_DISCLOSURE`, `verdict_sha256=a9f2d0676fd9fa93a97cf831aad357b474ba4bfb029e73c82d00be423a76f673`) |
| CPU test suite `3x -I` | `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) `test_s234_cpu.py` | `PASS` (`9/9` tests `OK` across all 3 flag sets) |
| Staging checksums | `cd $HOME/hf-releases/staging-siliqwen-3.0 && sha256sum -c SHA256SUMS` | `PASS` (`12/12 OK`) |
| HF publish dry-run | `publish_hf_artifact.sh --type model --repo ahrazzle/SiliQwen-3.0 --dir "$HOME/hf-releases/staging-siliqwen-3.0" --message "R5 audit dry-run" --dry-run` | `PASS` (`DRY_RUN_COMPLETE=PASS`, `GATE_INTERNAL_IDS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS`, `0` uploads) |

## 2. Round 4 Closure Verification (`1/1 CLOSED`)

- **`S234-R4-M1` (`CLOSED`):** Both blinded auditors and the router independently verified closure:
  - `verify_s234_siliqwen_v3.py:1213-1219` defines `verify_r5_controls_parity(verdict_r5, live_r5)` which fails closed (`CHECK_R5_CONTROLS_MISMATCH`) unless `_strict_json_eq(verdict_r5, live_r5)` holds.
  - `verify_s234_siliqwen_v3.py:2428-2429` executes `r5 = run_r5_must_fail_probes(prereg)` live inside `run_check` and enforces `verify_r5_controls_parity(rederived["r5_controls"], r5)`.
  - `verify_s234_siliqwen_v3.py:1535` adds a 61st R5 negative probe `verdict_r5_stale_count` (`verify_r5_controls_parity({"passed": 58, "total": 58}, {"passed": 61, "total": 61})`).
  - `STAGE1_VERDICT.json:435-438` is synced to `"r5_controls": {"passed": 61, "total": 61}` (matching the 47 top-level + 14 tempdir = 61 probes).

## 3. New Findings (Round 5)

### MEDIUM (1)
- **`S234-R5-M1`** (`verify_s234_siliqwen_v3.py:874-923`, `staging-siliqwen-3.0/run_siliqwen3_inference.py:235-260`, flagged by Auditor 2 and router-confirmed): The pinned `slqw_sha256` anchor (`PREREGISTRATION.json:17`, `STAGE1_VERDICT.json:486`, `verification_receipt.json`) is not bound to actual `.slqw` file bytes in the staging/runner verification gates:
  - `verify_staging_bundle` (`verify_s234_siliqwen_v3.py:874-916`) verifies `SHA256SUMS` against staging file bytes and checks `receipt.slqw_v2_artifact == verdict["slqw_v2"]` public fields, and checks `receipt.file_sha256 == sum_entries`, but never enforces `sum_entries[verdict["slqw_v2"]["slqw_filename"]] == verdict["slqw_v2"]["slqw_sha256"]`. A swapped `.slqw` with regenerated `SHA256SUMS` and `receipt.file_sha256` would pass `--check` while `receipt.slqw_v2_artifact.slqw_sha256` still claims the original artifact hash.
  - `verify_bundle` (`staging-siliqwen-3.0/run_siliqwen3_inference.py:235-260`) similarly checks `SHA256SUMS` against `rcpt["file_sha256"]` and `verify_slqw_container(..., check_payload_crc=True)`, without comparing `sums.get(slqw_name)` against `rcpt["slqw_v2_artifact"]["slqw_sha256"]`.
  - **Action:** Enforce `sum_entries[slqw_filename] == verdict["slqw_v2"]["slqw_sha256"]` in `verify_staging_bundle`, enforce `sums.get(slqw_name) == rcpt["slqw_v2_artifact"]["slqw_sha256"]` in `run_siliqwen3_inference.py:verify_bundle`, hash `slqw_path` against `prereg["reused_slqw_v2"]["slqw_sha256"]` in `run_live_gpu`, and add an R5 negative probe (e.g., `staging_slqw_hash_unbound`).

### LOW (3)
- **`S234-R5-L1`** (`s234_qwen2_kernels_sm86.cu:1821-1839` vs `verify_s234_siliqwen_v3.py:1710,1719`, flagged by Auditor 2): `quant3_index_dev`/`quant2_index_dev` use `z >= thr` while `torch.bucketize(..., right=False)` assigns `z == thr` to the lower bucket (sign flip at exact `0.0`). Potential minor contributor to already-disclosed `KG-SW3-2` parity miss; no safety impact.
- **`S234-R5-L2`** (`staging-siliqwen-3.0/run_siliqwen3_inference.py:235-245,550`, flagged by both Auditors): `verify_bundle` parses `SHA256SUMS` without validating 64-hex format or rejecting unlisted extra files, and `run_generate` `--kv-mode` covers 3 of 4 advertised modes (omitting `v720_64b`, which is CUDA-only and noted in `test_s234_cpu.py:282-284`).
- **`S234-R5-L3`** (`PREREGISTRATION.json:70-73,124`, `test_s234_cpu.py:76,330-335`, flagged by both Auditors): `heldout_nll_seed` and `val_parquet`/`cal_seed`/`cal_seqs` are unused by the zero-calibration script (`wt_seqs[:16]` is used for parity), and `test_s234_cpu.py` asserts `r5["total"] >= 55` rather than `>= 61`.
