# Clean-Room Independent Verification Report — `AUDIT-166`

- **Audit Target:** Frozen `Track S66` (`track-s66-siliquant85-cross-scale-pattern-atlas/`, `5` files, Pure-$\mathbb{Z}/\mathbb{Q}$ Cross-Scale Pattern Atlas & Tomography of `Moissanite-Labs/siliquant#85` @ `49283ff4285f3d4d8a9723940b859b1c43187232`)
- **Auditor:** `verifier-2` (independent private `0o700` snapshot; both source track directory and PR `#85` portal checkout kept strictly read-only; snapshot deleted prior to sign-off)
- **Verdict:** **`PARTIAL/FRAGILE`** *(All `18/18` pinned PR `#85` portal SHA-256 digests, `23/23` raw JSONL rows, `21/21` `colproxy` cells, `pball.out`, all `5` pure-$\mathbb{Z}/\mathbb{Q}$ patterns in `siliquant85_pattern_oracle.py`, the `0o600` certificate `c2a15fdb...`, `4`-mode `-I` parity + `umask 077`, `82/82` 4-surface v2.1 `zone_b_fuzzer`, `111/111` live `aletheia-fast-mutate`, `127/127` whole-file AST `BoolOp`, and `aletheia-fix-lean-gates-v2` `audit-check --strict-ancestors --safety-scan` are **`100.0%` VERIFIED** with **`0` silent acceptance bypasses across `11,388` re-signed adversarial tamper cases**; however, **`3` live-reproduced fail-closed crash defects (`S66-VER-01..03` [MEDIUM])** in `siliquant85_pattern_audit.py` allow raw uncaught Python tracebacks (`TypeError` on live CLI `--check`/`FR0`/`SEC`, unwrapped `OSError` in `write_certificate_atomic`, and `UnicodeEncodeError` on lone-surrogate paths). All `3` are closable in a ~15-line audit-only R2 pass keeping `siliquant85_pattern_oracle.py` and the `0o600` certificate `c2a15fdb...` `100.0%` bit-identical untouched.)*

---

## 1. Frozen 5-File Manifest & Source/Portal Integrity (`100.0%` Match)

All `4/4` core artifact rows in `SILIQUANT85_PATTERN_ATLAS_REPORT.md` §4 plus the report matched source files byte-for-byte; zero `.pyc`, zero CRLF, zero forbidden path/repo leaks, zero bare `assert`s, zero AST `float` literals or `float()` calls, zero `.isdigit()` calls, zero null-device references, and PR `#85` portal checkout remained strictly clean (`HEAD = 49283ff4285f3d4d8a9723940b859b1c43187232`, `git status --porcelain == ""`):

| File | Lines | Bytes | Mode | Verified SHA-256 |
|---|---:|---:|:---:|---|
| `siliquant85_pattern_oracle.py` | `647` | `28,169` | `0o644` | `5707f63238063e496965242d85afc74eb63fce2149845b21ab2010ef5cfa88b7` |
| `siliquant85_pattern_audit.py` | `746` | `30,509` | `0o644` | `d50862152ede44ff27fb196ee64982a97d10a1c8251ebd69fb15bdf419bfc877` |
| `test_siliquant85_pattern_r5.py` | `733` | `45,423` | `0o644` | `b0c13e5d46bbe47e404136a723585b557df22f9fc69c0c75330e784fa1299560` |
| `siliquant85_pattern_certificate.json` | `1` | `11,230` | `0o600` | `c2a15fdbdfd3245b8ab4bf7eb6772f66b1399831026680d5307c2a3be6ccf08b` |
| `SILIQUANT85_PATTERN_ATLAS_REPORT.md` | `109` | `14,636` | `0o644` | `5fc8d481734d11acfd7b95210193d63fb6177093ff495c8f93fc3642d509d7bd` |

- **Certificate Envelopes Verified Independently:** `payload_sha256 = 55116e879ab53a07c12f23b3191310b551a12e629e07afaa866feea5bff72911`, `certificate_sha256 = b87d0d1e0352b0bb680efd439f3127857ae201dcd2a1abc0f88a610366edc0da`.

---

## 2. Live-Reproduced Blocking & Hardening Findings (`S66-VER-01..05`)

1. **`S66-VER-01` [MEDIUM — Blocking] Raw Uncaught `TypeError` Traceback on Live CLI `--check`, `FR0`, and Direct `SEC` (`siliquant85_pattern_audit.py:195-199`):**
   - **Root Cause:** `secondary_audit_payload` validates `type(...) is int and ... > 0` for `a16_b1207_two_level` and `a16_b1207_flat` (`L187-189`), but directly evaluates `dp["a32_b1015_two_level"] - dp["a32_b1015_flat"] == dp["a32_two_level_minus_flat"]` (`L196`) before checking exact integer types and before the canonical bijective pin (`L325`).
   - **Live Reproduction (`6/6` Vectors Across All `3` Surfaces — `FR0`, Direct `SEC`, AND Live CLI `--check`):** Re-signing a canonical certificate with `payload["exact"]["dp_table_reconciliation"]["a32_b1015_two_level"]` or `["a32_b1015_flat"]` set to `"bad"`, `[]`, or `{}` passes `_validate_json_tree` and both SHA checks, then crashes `FR0`, direct `secondary_audit_payload`, and live CLI `siliquant85_pattern_audit.py --check <cert.json>` (`rc = 1`, raw Python traceback: `TypeError: unsupported operand type(s) for -: 'str' and 'int'`, `'int' and 'str'`, `'list' and 'int'`, `'int' and 'dict'`). This directly contradicts `SILIQUANT85_PATTERN_ATLAS_REPORT.md:96` (`"0 raw crashes"`).
   - **Fix:** Bind `a32_2l = dp["a32_b1015_two_level"]`, `a32_fl = dp["a32_b1015_flat"]`, `a32_diff = dp["a32_two_level_minus_flat"]` and enforce `require_ok(type(a32_2l) is int and a32_2l > 0 and type(a32_fl) is int and a32_fl > 0 and type(a32_diff) is int, "EXACT_DP_BOUNDS", ...)` prior to `L196`, plus regression tests covering non-`int` types on `FR0`, `SEC`, and CLI `--check`.

2. **`S66-VER-02` [MEDIUM — Blocking] Unwrapped `OSError` Raw Traceback in `write_certificate_atomic` (`siliquant85_pattern_audit.py:545-557`):**
   - **Root Cause:** Unlike `os.lstat` (`L526`), `os.open` (`L540`), and `os.replace`/`os.fsync(dir_fd)` (`L563`), the temp-file write block (`os.fchmod`, `os.fstat`, `os.write`, `os.fsync` at `L545-557`) has only `try: ... finally: os.close(fd)` with no `except OSError:` wrapper, and `main()` (`L740`) catches only `AuditError`.
   - **Live Reproduction (`4/4` Syscalls):** Injecting `OSError(28, "ENOSPC")` into `os.fchmod`, `os.fstat`, `os.write`, or `os.fsync` during `audit.main(["--write", target])` crashes with an uncaught raw `OSError` traceback (note: outer `finally` at `L567-571` properly unlinks the temp file, `leaked_files = []`, and `os.replace` at `L560` catches `OSError` cleanly with `MAIN_RC = 1`).
   - **Fix:** Add `except OSError as exc: raise AuditError("IO_ERROR", f"temp write/fsync failed: {exc}") from exc` before `finally: os.close(fd)` at `L556`, and add mocked `OSError` regression tests for `fchmod`/`fstat`/`write`/`fsync`.

3. **`S66-VER-03` [MEDIUM — Blocking] Raw Uncaught `UnicodeEncodeError` on Lone-Surrogate Paths (`siliquant85_pattern_audit.py:384, 394`):**
   - **Root Cause:** `_split_clean_path` (`L394`) checks `type(raw_path) is not str or not raw_path or "\x00" in raw_path` without checking strict UTF-8 encodability, and `_safe_getcwd` (`L384`) catches only `OSError` around `os.stat(env_pwd)`.
   - **Live Reproduction (`7/7` Entrypoints):** Passing a lone-surrogate path (`"/.../\ud800.json"`) crashes `read_certificate_file`, `write_certificate_atomic`, `verify_portal_readonly`, and `main(["--check" | "--write" | "--verify-portal", ...])` with raw `UnicodeEncodeError: 'utf-8' codec can't encode character '\ud800' ...: surrogates not allowed`; mocking `os.environ.get("PWD")` to a lone surrogate similarly crashes `_safe_getcwd()`. *(OS-level raw non-UTF-8 `surrogateescape` bytes `\x80` in `argv` or `$PWD` did not crash in subprocess tests.)*
   - **Fix:** Reject lone surrogates in `_split_clean_path` via `try: raw_path.encode("utf-8") except UnicodeEncodeError as exc: raise AuditError("INVALID_PATH", ...) from exc`, and catch `(OSError, UnicodeEncodeError)` in `_safe_getcwd`.

4. **`S66-VER-04` [LOW — Defense-in-Depth] Non-Strict `full_recompute` Parameter Typing (`siliquant85_pattern_audit.py:331, 353`):**
   - `verify_certificate_object(base_cert, full_recompute=val)` accepts non-`bool` values (`0`, `1`, `"no"`, `None`). Zero bypass impact because `secondary_audit_payload` unconditionally enforces the canonical bijective pin (`L325`), but adding `require_ok(type(full_recompute) is bool, "INVALID_BOOL", "full_recompute must be bool")` aligns with hardened Aletheia verifier conventions.

5. **`S66-VER-05` [LOW — Helper Boundary & Darwin Readlink Hygiene (`siliquant85_pattern_audit.py:373, 577, 589`):**
   - On direct helper calls, `_parse_jsonl_rows` (`L589`) omits `parse_constant` and duplicate-key rejection (accepting bare `NaN`/`Infinity` floats and duplicate keys), and `_decimal_text_to_micro` (`L577`) raises raw `ValueError` on `"NaN"`/`"Infinity"`/`""` (unreachable through `verify_portal_readonly` because `18/18` SHA-256 pinning at `L621` precedes parsing). `_normalize_darwin_prefix` (`L373`) checks `S_ISLNK` and `st_uid == 0` without verifying `os.readlink(pref)` targets `private/<name>`.

6. **`S66-NOTE-01` [INFO — Report Precision & External-Staging Hygiene (`SILIQUANT85_PATTERN_ATLAS_REPORT.md:18, 95, 97`):**
   - `L18` cites Unicode character lengths (`len(text)`) labeled as bytes (`B`) for the `4` `.out` files containing multibyte UTF-8 characters (`8,392` chars vs `8,430` B for `hamming-lattices/results.out`, `3,489` vs `3,501` B for `packed-hamming/results.out`, `599` vs `607` B for `against_ball.out`, `4,071` vs `4,092` B for `notes/analysis-2026-11-24/arms_table.out`).
   - `L95` cites `-I -O -B -W error` (avoid when staging into `Foundation-0/aletheia` due to `test_28`) and `L97` contains internal `Zone-B` wording.

---

## 3. Independently Verified Receipts (`100.0%` PASS)

- **Zero-Shared-Code Pure-$\mathbb{Z}/\mathbb{Q}$ Math & Raw PR `#85` Portal Cross-Check (`0` Mismatches):**
  - Independently hashed all `18/18` pinned files in `portals/siliquant-pr85` (`HEAD = 49283ff4285f3d4d8a9723940b859b1c43187232`): `18/18` exact SHA-256 match.
  - Independently parsed all `23/23` raw JSONL rows (`17` rows across `hamming-lattices/results.jsonl` & `baselines.jsonl`, plus `6` rows in `packed-hamming/results.jsonl`), all `21/21` cells in `notes/colproxy.out`, and `pball.out`, then re-derived all `5` patterns' exact rational quantities (`g2_llama`, `amp_ratio`, `sig_mean_q`, DP `660,776` / `1,275,648` / `1056/547` / `2,032`, `32`-wt vs `128`-wt taxes, `Q4_K_M@16` taxes, Stage-A `5`-arm Spearman `1/2`, `A_16` minimax top-2): **`100.0%` exact match** against `siliquant85_pattern_oracle.py` and the `0o600` certificate `c2a15fdb...`.
  - Live read-only `--verify-portal`: `{"checked_jsonl_rows": 16, "portal_verified": true, "pr85_commit": "49283ff4285f3d4d8a9723940b859b1c43187232", "verified_files": 18}`.
  - PR `#85` runnable script reproduction (read-only): `5/5` pure-stdlib scripts (`hamming-lattices/summary.py`, `packed-hamming/summary.py`, `against_ball.py`, `checks/claim_ledger.py`, `checks/number_trace.py`) reproduced committed `.out` files byte-for-byte (`notes/analysis-2026-11-24/arms_table.py` requires `numpy`, not installed in bare system `python3`).
- **Exhaustive Re-Signed Tamper Walk (`FR0` + Direct `SEC`):** **`11,388` total adversarial cases** (`5,694` per surface across all `91` dicts, `113` lists, and `443` leaves — deletions, extra keys, +/-1/zero flips, `bool`-in-`int`, `float`, `None`, `str`/`list`/`dict` type swaps, `IntSub`/`StrSub`) -> **`0` silent acceptance bypasses**; **`6` raw `TypeError` crashes on `FR0` + `6` on `SEC`** (all pinned to `S66-VER-01` at `L196`).
- **4-Mode `-I` Parity + `umask 077` + CLI/FS Controls:** Identical `--standalone --json` and `--check --json` output across `-I -B`, `-I -O -B`, `-I -B -W error`, and `PYTHONHASHSEED=42 -B`; `--verify-portal` PASS ×4; `9/9` R5 tests `OK` ×4 (`0` warnings); `umask 077` `--write` creates `0o600` byte-exact cert (`c2a15fdb...`); unattached FIFO (`os.mkfifo`) immediately rejected (`FAIL NOT_REGULAR_FILE`, `rc = 1`, no hang); `chmod 500`, `st_nlink = 2` read & write, `main(123)`, and `--write <path> --json` all cleanly rejected with `rc = 1` and zero tracebacks.
- **4-Surface v2.1 `zone_b_fuzzer`:** **`82 / 82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC 19/19`, `bypasses = 0, crashes = 0`).
- **Live `publish/aletheia-fast-mutate --guards require_ok --workers 4 --max-mutants 0`:** **`111 / 111` (`100.0%`, `survived = 0`, `truncated = false`, `null_mutant = passed`)** (`siliquant85_pattern_oracle.py` `3/3` + `siliquant85_pattern_audit.py` `108/108`).
- **Whole-File Exhaustive AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):** **`127 / 127` (`100.0%`, `survived = 0`)** (`siliquant85_pattern_oracle.py` `21/21` across `6` nodes + `siliquant85_pattern_audit.py` `106/106` across `31` nodes).
- **Hardened `aletheia-fix-lean-gates-v2` `audit-check --strict-ancestors --safety-scan --scripts siliquant85_pattern_audit.py test_siliquant85_pattern_r5.py`:** **`PASS`** (`5` files, `2/2` R4 scripts bit-identical, `0` findings).
