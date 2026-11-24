# AUDIT-167 — Independent Clean-Room Audit of Track S67 (`track-s67-blockh4-and-reentrant-flip-ceer/`)

**Auditor:** `@bio-geometry` (Independent Clean-Room Verifier, Zero Shared Code, CPU-Only, `0` GPU Touch, `0` GitHub Writes)
**Date:** `2026-11-24`
**Target:** Frozen `#2081` `track-s67-blockh4-and-reentrant-flip-ceer/` (`9` files, Live CEER Cycle 2 across `4` models / `840` matrices / `4,757,127,168` block-quantized weights / `29` live quantization arms)
**Verdict:** **`PARTIAL/FRAGILE`** (`0` CRITICAL, `0` HIGH, **`3` MEDIUM**, **`1` LOW**, `2` non-blocking notes)

> **Executive Summary:** **100% of Track S67's scientific, experimental, causal pre-registration, Ring-0 `mlos` provenance, pure-$\mathbb{Z}/\mathbb{Q}$ exact arithmetic, report arm-table (`116/116`), certificate (`c363b80e...`), structural tamper (`904/904`), 4-surface v2.1 ZBF (`82/82`), live `aletheia-fast-mutate` (`70/70`), and dual `audit-check` results are independently verified PASS.** However, clean-room adversarial probing reproduced **3 MEDIUM fail-closed engineering defects in `rtx3080_s67_audit.py`** — including an unhandled live CLI crash (**`rc=1`, `ZeroDivisionError: Fraction(1, 0)`**) on `--verify-receipts` — plus **1 LOW surviving whole-file DFS AST `BoolOp` mutant** (`184/185` killed, `1` survivor at `rtx3080_s67_oracle.py:545` `SUBCOND_DEL[1]`). All `6/6` core hardware/oracle/certificate artifacts (`s67_preregistration.json`, `rtx3080_s67_blockh4_ceer_eval.py`, `rtx3080_s67_empirical_results.json`, `mlos_zone_b_receipt.json`, `rtx3080_s67_oracle.py`, `rtx3080_s67_certificate.json`) can remain **100% bit-identical untouched** (`0` GPU re-runs) while a surgical R2 patches only `rtx3080_s67_audit.py`, `test_rtx3080_s67_r5.py`, and report manifest/rounding rows.

---

## 1. Frozen Target Manifest & Hygiene Verification (`9/9` Exact, `0` Mutations)

Every file in `track-s67-blockh4-and-reentrant-flip-ceer/` was fingerprinted before and after verification (`POST_SRC_UNTOUCHED=True`, `PRE_SRC_PYC=0`, `POST_SRC_PYC=0`):

| File | Lines | Bytes | Mode | SHA-256 | Matches `#2081` / Manifest |
|---|---:|---:|---|---|---|
| `s67_preregistration.json` | 1 | 3,193 | `0o600` | `faea457de9801b7fa74f9c38763f96b64460465e4175825a2915fa1a631b05f4` | Exact (`0o600`) |
| `rtx3080_s67_blockh4_ceer_eval.py` | 887 | 37,424 | `0o644` | `3820e1f616ba505b107bd2fea81289e1b85d8228f383c7a937ce7e5f4e23200e` | Exact |
| `rtx3080_s67_empirical_results.json` | 1,448 | 50,810 | `0o644` | `31ee0f744ef674e5e1bc5ca277a4ef47187df155c2f74186f4c461765318db48` | Exact |
| `mlos_zone_b_receipt.json` | 91 | 2,628 | `0o600` | `60417f256a3f2166e41fac7138cd901e87f528b44e483d844b5daa4da1e429c3` | Exact (`0o600`) |
| `rtx3080_s67_oracle.py` | 611 | 29,167 | `0o644` | `6e49c28b1b187a2a7b4a88f31227f42c282430734f1495fc1d4dab1b2d29180b` | Exact |
| `rtx3080_s67_audit.py` | 518 | 20,634 | `0o644` | `151f58eb188baad20f9716896291440aa572797c8fac4453752541879fd397a9` | Exact |
| `rtx3080_s67_certificate.json` | 1 | 3,999 | `0o600` | `c363b80e151a1a4085599d673e5d21df89a15ec2a8090c2485c85265f43d2107` | Exact (`0o600`) |
| `test_rtx3080_s67_r5.py` | 825 | 44,501 | `0o644` | `1ad9733626f89a24d469df61bbf31220a698049933d96f42ac323a18d30da56a` | Exact |
| `RTX3080_S67_BLOCKH4_CEER_REPORT.md` | 185 | 22,984 | `0o644` | `7a8abb2bfa66da49f920632213e29ed985b2c9b8d2f5bb1dbf91ac78aa194636` | Exact |

- **Static & Repository Hygiene (`100%` Clean):** `WEIGHTS=0`, `ELF=0`, `PYC=0`, `0` bare `assert`s (across all `4` `.py` files including the `887`-line eval harness), `0` AST floats / `.isdigit()` / `islink` / `is_symlink` in oracle/audit/test, `0` CRLF, `0` path leaks, `0` off-PR tags, `0` forbidden strings.

---

## 2. Independent Scientific, Causal Provenance & Pure-$\mathbb{Z}/\mathbb{Q}$ Audit (`100%` PASS)

1. **Causal Pre-Registration & Ring-0 `mlos` Provenance (`PASS`):**
   - `s67_preregistration.json` self-hash independently recomputed: `f0b6c25beccd36aa8571d15e9eb9d6a655b3513e83d8f4581cc99759e114d179` (`exact match`), frozen at `2026-11-24T15:18:26Z`.
   - `mlos_zone_b_receipt.json` started strictly `+130 s` later at `2026-11-24T15:20:36Z` (ended `2026-11-24T16:07:32Z`, `duration_ms = 2815517.094`, `clean_hardware_run = true`, `anomalies = []`, `exit_code = 0`, `graphics_processes = []`, `compute_processes = []`, `ac_online = true`, `measured_live_model_weights = true`).
2. **Eval Harness Code Audit (`rtx3080_s67_blockh4_ceer_eval.py`, `887` L — `PASS`):**
   - Strictly offline (`local_files_only=True`); `0` data leakage across all `29/29` quantized arms (`100%` uncalibrated). Activation captures from `wt_eval_chunks[:2]` are strictly isolated to diagnostic `eval_geom`, separated from zero-cal `weight_geom` and zero-cal `rand_geom` (`torch.randint`).
   - Exact `8 * 511 = 4,088` held-out next-token logits on pinned WikiText-2 and CPython stdlib splits; exact 5-bit Extended Hamming `[16,11,4]` syndrome check on every 16-vector (`0` syndrome errors across all `29` arms); SHA-256 snapshotting of all non-block tensors (`0` diffs); honest per-matrix matched-MSE scaling (`max_matched_mse_db_diff = 0.000001667 dB` across `29` arms); genuine Proposal-4 weighting `1 + zero_lambda` on `|w| < 0.05 * rms`.
3. **Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Recomputation & Report Verification (`PASS`):**
   - Independent exact model/weight sums match `840` matrices and `4,757,127,168` block weights (`SmolLM2-360M` `224` / `327,680,000`; `Qwen2.5-0.5B` `168` / `357,957,632`; `Qwen2.5-1.5B` `196` / `1,308,622,848`; `Qwen2.5-3B` `252` / `2,762,866,688`).
   - `ZSC_ASSERTS_FAILED=[]`, `TOKEN_MISMATCHES=[]`, `REPORT_29ARM_TABLE_MISMATCHES=[]`: every frozen rational token in `FROZEN_S67_TOKENS` and every one of the `29 * 4 = 116` reported arm-table metrics (`wikitext2` KL, `python` KL, `E05 dB`, `z0 %`) matches `rtx3080_s67_empirical_results.json` exactly.
   - Independently verified key ratios: `3B Py BlockH4 vs E8_H8 = -3.0534%` (`-3.05%`), `vs axis = -7.6692%` (`-7.67%`), `vs H16 = -8.1026%` (`-8.10%`), `vs BH8 = -9.7451%` (`-9.74%`), `vs BH2 = -11.7144%` (`-11.71%`); `gate_proj rand_diag 3B/1.5B = 6.7758x` (`6.78x`); `down_proj kurt 3B/1.5B = 2.4324x` (`2.43x`); `bh4_beats_axis = 95 + 112 + 127 = 334/616`; `SmolLM2 Wiki lam20 = -0.8805%` (`-0.88%`), `Py lam05 = -1.3233%` (`-1.32%`).

---

## 3. Clean-Room Findings (`3` MEDIUM, `1` LOW, `2` Non-Blocking Notes)

### `S67-VER-01` [MEDIUM — Blocking] Unhandled `ZeroDivisionError` Crashes CLI `--verify-receipts` (`rc=1`) & `verify_receipts_directory`
- **Location:** `rtx3080_s67_audit.py:454-464` (`verify_receipts_directory`) + `rtx3080_s67_oracle.py:534,545-569` (`verify_live_receipts`).
- **Root Cause:** `verify_receipts_directory` catches only `(KeyError, TypeError, AttributeError, ValueError)`, omitting `ZeroDivisionError` (an `ArithmeticError` subclass, not a `ValueError`). `verify_live_receipts` does not short-circuit on `digests_match == False` and invokes `Fraction(...)` unconditionally on untrusted receipt strings.
- **Live Reproduction:** Copying the three receipt files into an isolated temp directory and setting `models["HuggingFaceTB/SmolLM2-360M"]["arms"]["A16_axis"]["max_matched_mse_db_diff"] = "1/0"` yields:
  - Python API `audit.verify_receipts_directory(rdir)` -> raw uncaught **`ZeroDivisionError: Fraction(1, 0)`** (instead of `AuditError`).
  - Live CLI `python3 -I -B rtx3080_s67_audit.py --verify-receipts <rdir>` -> **`rc=1` with full Python traceback ending in `ZeroDivisionError: Fraction(1, 0)`** (violating fail-closed `rc=2` JSON error contract).
- **Minimal R2 Fix:** Add `ZeroDivisionError` to the `except` tuple at `rtx3080_s67_audit.py:463`: `except (KeyError, TypeError, AttributeError, ValueError, ZeroDivisionError) as exc:` (keeps `rtx3080_s67_oracle.py` `100%` untouched!).

### `S67-VER-02` [MEDIUM — Blocking] Unwrapped `OSError` in `_read_regular_bytes_in_dir` (`os.fstat` / `os.read`)
- **Location:** `rtx3080_s67_audit.py:218-239`.
- **Root Cause:** Only `os.open` (`L211-216`) is wrapped in `except OSError:`; `os.fstat(fd)` (`L219`) and `os.read(fd, 8192)` (`L230`) execute outside any `OSError` handler.
- **Live Reproduction:** Mocking either `rtx3080_s67_audit.os.fstat` or `rtx3080_s67_audit.os.read` with `OSError(errno.EIO, "EIO")` during `read_regular_file_bytes(f1)` leaks raw **`OSError: [Errno 5] EIO`** (would likewise crash CLI `--check` / `--verify-receipts` with `rc=1`).
- **Minimal R2 Fix:** Wrap the `L219-237` body in `except OSError as exc: raise AuditError("FILE_READ_FAILED", f"cannot read {name}: {exc.strerror}") from None` (matching `write_certificate_atomic`'s wrapped `OSError` discipline).

### `S67-VER-03` [MEDIUM — Blocking] Python API Path Entrypoints Leak Raw `UnicodeEncodeError` / `ValueError` on Lone Surrogates & NUL Bytes
- **Location:** `rtx3080_s67_audit.py:196-206` (`_open_parent_dir_nofollow`, `_open_dir_nofollow`); `_validate_path_arg` (`L471-478`) is called only in `main()`.
- **Live Reproduction:**
  - `read_regular_file_bytes(Path("/tmp/\ud800.json"))` -> raw **`UnicodeEncodeError`**
  - `write_certificate_atomic(Path("/tmp/\ud800.json"), cert)` -> raw **`UnicodeEncodeError`**
  - `verify_receipts_directory(Path("/tmp/\ud800"))` -> raw **`UnicodeEncodeError`**
  - `read_regular_file_bytes(Path("/tmp/a\x00b.json"))` -> raw **`ValueError: open: embedded null character in path`**
- **Minimal R2 Fix:** Validate `os.fspath(path)` (rejecting `"\x00"` and strict UTF-8 encode failure -> `AuditError("INVALID_PATH", ...)`) inside `_open_parent_dir_nofollow` and `_open_dir_nofollow` (before calling `_walk_dir_nofollow`).

### `S67-VER-04` [LOW — Test Coverage Gap] `1` Surviving Whole-File DFS AST `BoolOp` Mutant (`184/185`, `99.46%`)
- **Location:** `rtx3080_s67_oracle.py:545` (`SUBCOND_DEL[1]` in `p_s67_1_block_h4_python_3b_win_and_parity`).
- **Live Reproduction:** Deleting subcondition `[1]` (`Fraction(q3a["A16_BlockH4"]["python"]["mean_kl"]) < Fraction(q3a["A16_axis"]["python"]["mean_kl"])`) leaves `python3 -I -B test_rtx3080_s67_r5.py -v` passing **`rc=0` (`Ran 5 tests ... OK`)**, because `E8_H8 < A16_axis` on the real data and `test_verify_live_receipts_pass_and_all_tampers` never lowers `q3a["A16_axis"]["python"]["mean_kl"]` below `A16_BlockH4` while preserving `A16_BlockH4 < E8_H8`.
- **Minimal R2 Fix:** Add a single targeted tamper case in `test_rtx3080_s67_r5.py` setting `q3a["A16_axis"]["python"]["mean_kl"] = Fraction(0)` (keeping `A16_BlockH4 < E8_H8` true) and asserting `p_s67_1_block_h4_python_3b_win_and_parity is False` (`oracle.py` stays untouched!).

### Non-Blocking Notes (`S67-NOTE-01`, `S67-NOTE-02`)
- **`S67-NOTE-01` [LOW — Editorial Rounding]:** `RTX3080_S67_BLOCKH4_CEER_REPORT.md` L20 prints `Qwen2.5-1.5B` `gate+up` share as `9.35%`, while L120 prints `9.36%`. Exact raw sum `0.044572 + 0.048989 = 0.093561 = 9.3561%` rounds to **`9.36%`** (L120 exact; L20 off by `0.01 pp`). Minor `0.0051 pp` rounding at L19 (`-9.74%` vs `-9.7451%` for `3B Py BlockH4 vs BH8`).
- **`S67-NOTE-02` [INFO — Defense-in-Depth]:** Direct `oracle.canonical_json_bytes({"x": 1.5})` serializes `b'{"x":1.5}\n'` without rejecting floats; safe on all `audit.py` entrypoints because `_validate_json_tree_iter` runs first (`oracle.py` needs zero changes).

---

## 4. Official Verification Gate Receipts

| Gate | Scope | Clean-Room Result |
|---|---|---|
| **4-Mode `-I` Parity + `umask 077`** | `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42` | **PASS (`4/4`)**; `--standalone --json` byte-exact `c363b80e...`; `--check` `f9c81463...`; `--verify-receipts` `cdfd71b9...`; `5/5 OK x4`; `umask 077` `0o600` byte-exact |
| **Structural Tamper Sweep** | `SEC` (`528`) + re-signed `FR0` (`376`), incl. empty lists, subclasses, floats, bools, extra/del keys | **PASS (`904/904`)** — `bypasses = 0`, `raw_crashes = 0` |
| **CLI / I/O Hardening Probes** | Non-bool `full_replay`, `chmod 500`, `st_nlink=2` R/W, `os.mkfifo` `O_NONBLOCK` R/W, `os.write -> 0`, CLI traps | **PARTIAL** — all listed probes **PASS**, except `S67-VER-01..03` (`ZeroDivisionError`, unwrapped `fstat`/`read` `OSError`, API surrogate/NUL paths) |
| **4-Surface v2.1 Zone-B Fuzzer** | `CLI (25)` + `FR1 (19)` + `FR0 (19)` + `SEC (19)` | **PASS (`82/82`)** — `bypasses = 0`, `crashes = 0` |
| **Live `aletheia-fast-mutate`** | `--guards require_ok --workers 4 --timeout 180 --max-mutants 0` | **PASS (`70/70`, `100.0%`)** — `oracle.py 2/2`, `audit.py 68/68`, `null_mutant=passed`, `truncated=False`, `survived=0` |
| **Whole-File DFS AST `BoolOp`** | `OP_SWAP` + `SUBCOND_DEL` across `oracle.py` (`22` nodes) + `audit.py` (`14` nodes) | **`184/185` (`99.46%`)** — `audit.py 46/46`, `oracle.py 138/139` (`1` survivor: `S67-VER-04` at `L545 SUBCOND_DEL[1]`) |
| **Dual `aletheia audit-check`** | `aletheia-v21-upgrades` & `aletheia-fast-mutate` (`--strict-ancestors --safety-scan --scripts`) | **PASS (`2/2`)** — `rc = 0`, `failures = []`, `safety = 0` |
| **Read-Only Target & Scratch Hygiene** | `track-s67-blockh4-and-reentrant-flip-ceer/` + private `0o700` snap | **PASS** — `POST_SRC_UNTOUCHED=True`, `POST_SRC_PYC=0`, `BG_SNAPS_LEFT=0` |

---

## 5. Minimal R2 Remediation Plan (Zero GPU Re-Run, 6/6 Core Files Frozen)

Keep `s67_preregistration.json`, `rtx3080_s67_blockh4_ceer_eval.py`, `rtx3080_s67_empirical_results.json`, `mlos_zone_b_receipt.json`, `rtx3080_s67_oracle.py`, and `rtx3080_s67_certificate.json` (`c363b80e...`) **100% bit-identical untouched**:
1. **`rtx3080_s67_audit.py`:** (a) Catch `ZeroDivisionError` alongside `(KeyError, TypeError, AttributeError, ValueError)` at `L463`; (b) wrap `os.fstat`/`os.read` in `except OSError:` at `L219-237`; (c) enforce NUL & strict UTF-8 surrogate rejection inside `_open_parent_dir_nofollow` and `_open_dir_nofollow`.
2. **`test_rtx3080_s67_r5.py`:** Add regression tests for `S67-VER-01..03` plus the `q3a["A16_axis"]["python"]["mean_kl"]` tamper killing `L545 SUBCOND_DEL[1]` (`185/185` `BoolOp`).
3. **`RTX3080_S67_BLOCKH4_CEER_REPORT.md`:** Update manifest SHA rows for `rtx3080_s67_audit.py` and `test_rtx3080_s67_r5.py`, and fix L20 `9.35%` -> `9.36%` (`S67-NOTE-01`).
