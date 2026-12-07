# Clean-Room Independent Verification Report — `AUDIT-166R2`

- **Audit Target:** Frozen `Track S66` R2 (`track-s66-siliquant85-cross-scale-pattern-atlas/`) & Staged Public Branch `publish/siliquant-s66-pr85-pattern-atlas/` (`studies/siliquant85-cross-scale-pattern-atlas/`, `HEAD = b001348e8b3219ea64d6b77e91f38246820eff9b`, `Moissanite-Labs/siliquant`, `Refs #77, #85`)
- **Auditor:** `verifier-2` (independent private `0o700` snapshot; `track-s66-*`, `publish/siliquant-s66-*`, and `portals/siliquant-pr85/` kept strictly read-only; snapshot deleted prior to sign-off)
- **Verdict:** **`VERIFIED`** *(`0` CRITICAL, `0` HIGH, `0` MEDIUM, `0` LOW blocking defects; ALL `5/5` `AUDIT-166` findings `S66-VER-01..05` + `S66-NOTE-01` independently confirmed closed with live evidence; frozen `siliquant85_pattern_oracle.py`, `0o600` cert `c2a15fdb...`, and PR `#85` portal checkout `100.0%` bit-identical untouched; `11,388/11,388` re-signed adversarial tamper cases rejected with `0` bypasses and `0` crashes; `82/82` 4-surface v2.1 `zone_b_fuzzer`; `117/117` live `aletheia-fast-mutate`; `136/136` whole-file DFS AST `BoolOp`; `3/3` `siliquant` repo checks `RC = 0`; dual `audit-check PASS`; `11/11` `git merge-tree --write-tree RC = 0` vs `origin/main` + all open PRs `#57, #67, #81..#88`. Ready for live push to `Moissanite-Labs/siliquant` upon user authorization.)*

---

## 1. Staged Git Identity, Freeze Preservation & 5-File Manifest (`100.0%` EXACT)

- **Git Checkout:** `publish/siliquant-s66-pr85-pattern-atlas/` on branch `studies/siliquant85-cross-scale-pattern-atlas`
  - `HEAD = b001348e8b3219ea64d6b77e91f38246820eff9b`
  - `PARENT = ed5fbd540e8fd4332aff333e40d6e3f5a6554e7e` (`origin/main`)
  - `TREE = b039e8430020e630491a20fd795e4100977d47c7`
  - `COMMITS_AHEAD = 1`, `DCO = 1/1`, `DIRTY = 0`, strictly additive `5 files changed, 2331 insertions(+)`, `SRC_PYC = 0`, `DST_PYC = 0`, `PORTAL_DIRTY = 0` (`HEAD = 49283ff4285f3d4d8a9723940b859b1c43187232`).
- **Bit-Identical Parity & R1 Freeze Lock:** **`5/5 cmp -s`** exact between `track-s66-siliquant85-cross-scale-pattern-atlas/` and `publish/siliquant-s66-pr85-pattern-atlas/studies/siliquant85-cross-scale-pattern-atlas/`; both frozen R1 core artifacts (`siliquant85_pattern_oracle.py` `5707f632...` and `0o600` `siliquant85_pattern_certificate.json` `c2a15fdb...`) remain `100.0%` bit-identical untouched; `0` CRLF, `0` leaks, `0` bare `assert`s, `0` AST `float` literals or `float()` calls, `0` `.isdigit()` calls, `0` null-device references.

| File | Lines | Bytes | Mode | Verified SHA-256 | R1 Freeze |
|---|---:|---:|:---:|---|---|
| `siliquant85_pattern_oracle.py` | `647` | `28,169` | `0o644` | `5707f63238063e496965242d85afc74eb63fce2149845b21ab2010ef5cfa88b7` | Bit-identical untouched |
| `siliquant85_pattern_audit.py` | `784` | `31,848` | `0o644` | `89366c99b00a2c8a535e0acd9c14763f1700afa54004da1ff9867f3550ba3a6a` | R2 hardened |
| `test_siliquant85_pattern_r5.py` | `790` | `49,527` | `0o644` | `46577ac45dbac2834d0a4d50603b03b24e67c5711543225d37bbe06dbf826ee1` | R2 tests added |
| `siliquant85_pattern_certificate.json` | `1` | `11,230` | `0o600` | `c2a15fdbdfd3245b8ab4bf7eb6772f66b1399831026680d5307c2a3be6ccf08b` | Bit-identical untouched |
| `SILIQUANT85_PATTERN_ATLAS_REPORT.md` | `109` | `14,689` | `0o644` | `33898fac439c000285ef3efb14fcb014574402a4da2a3219f43c3e07d7e93f56` | R2 updated |

- **Certificate Envelopes Verified Independently:** `payload_sha256 = 55116e879ab53a07c12f23b3191310b551a12e629e07afaa866feea5bff72911`, `certificate_sha256 = b87d0d1e0352b0bb680efd439f3127857ae201dcd2a1abc0f88a610366edc0da`.

---

## 2. Independent Adversarial Closure of ALL `AUDIT-166` Findings (`S66-VER-01..05` + `S66-NOTE-01`)

1. **`S66-VER-01` [MEDIUM] — CLOSED (`18/18` Targeted Probes + `11,388/11,388` Exhaustive Sweep):**
   - Re-signing `a32_b1015_two_level`, `a32_b1015_flat`, and `a32_two_level_minus_flat` with `"bad"`, `[]`, `{}`, `True`, `0`, and `-1` now fails closed with typed `AuditError("EXACT_DP_BOUNDS")` across ALL three surfaces (`FR0`, direct `secondary_audit_payload`, and live CLI `--check` exiting `rc = 1`, `tb = False`).
   - Full exhaustive re-signed tamper walk across all `91` dicts, `113` lists, and `443` leaves (`5,694` cases × `2` surfaces = **`11,388` adversarial cases**): **`0` bypasses, `0` raw crashes** (`FR0: acc=0, cr=0`; `SEC: acc=0, cr=0`).
2. **`S66-VER-02` [MEDIUM] — CLOSED (`5/5` Mocked `ENOSPC` Syscalls):**
   - Injecting `OSError(28, "ENOSPC")` into `os.fchmod`, `os.fstat`, `os.write`, `os.fsync`, and `os.replace` returns typed `AuditError("IO_ERROR")` on direct `write_certificate_atomic` and clean `rc = 1` (no traceback) on `main(["--write", target])`, with **`leaked_files = []`** across all `5/5` fault points.
3. **`S66-VER-03` [MEDIUM] — CLOSED (`7/7` Lone-Surrogate Entrypoints):**
   - Lone surrogate `"\ud800"` cleanly raises `AuditError("INVALID_PATH")` on `read_certificate_file`, `write_certificate_atomic`, and `verify_portal_readonly`, returns clean `rc = 1` (no traceback) on `main(["--check" | "--write" | "--verify-portal", ...])`, and safely falls back to `os.getcwd()` in `_safe_getcwd()` when `$PWD` contains a lone surrogate (`0` raw `UnicodeEncodeError`).
4. **`S66-VER-04` [LOW] — CLOSED (`4/4` Non-Bool `full_recompute`):**
   - `verify_certificate_object(base_cert, full_recompute=val)` cleanly raises `AuditError("INVALID_BOOL")` for `0`, `1`, `"no"`, and `None`.
5. **`S66-VER-05` [LOW] — CLOSED:**
   - `_decimal_text_to_micro` rejects `"NaN"`, `"Infinity"`, `"-Infinity"`, `"sNaN"`, `""`, and `"abc"` (`6/6`) with typed `AuditError("PORTAL_DECIMAL_INVALID")`.
   - `_parse_jsonl_rows` rejects bare `NaN`, bare `Infinity`, and duplicate JSON keys (`3/3`) with typed `AuditError("PORTAL_JSONL_SCHEMA")`.
   - `_normalize_darwin_prefix` (`L372-394`) verifies root-owned symlink AND `readlink_fn(pref) in ("private" + pref, "/private" + pref)` — normalizes verified `private/var` -> `/private/var/x`, rejects wrong target `/evil/var` and non-root `uid=1000`.
6. **`S66-NOTE-01` [INFO] — CLOSED:**
   - `SILIQUANT85_PATTERN_ATLAS_REPORT.md` `L18` records exact UTF-8 byte counts (`8,430` B, `3,501` B, `607` B, `4,092` B); `L95` cleanly states 4-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`); `L97` removes internal terminology (`0` hits).
7. **Additional FS Control:** Scratch unattached FIFO (`os.mkfifo`) immediately rejected via `O_NONBLOCK` (`FAIL NOT_REGULAR_FILE`, `rc = 1`, `tb = False`, no hang).

---

## 3. Official Gate & Repository Staging Receipts (`100.0%` PASS)

- **4-Mode `-I` Parity + `umask 077` + Live Read-Only Portal:**
  - Across `-I -B`, `-I -O -B`, `-I -B -W error`, and `PYTHONHASHSEED=42 -B`: `--standalone --json` and `--check --json` emit bit-identical `c2a15fdbdfd3245b8ab4bf7eb6772f66b1399831026680d5307c2a3be6ccf08b` (×4); `--verify-portal` returns `{"checked_jsonl_rows": 16, "portal_verified": true, "pr85_commit": "49283ff4285f3d4d8a9723940b859b1c43187232", "verified_files": 18}` (×4); `test_siliquant85_pattern_r5.py` passes **`9/9 OK` ×4** (`0` warnings); `umask 077` `--write` creates `0o600` byte-exact cert (`c2a15fdb...`).
- **4-Surface v2.1 `zone_b_fuzzer`:** **`82 / 82 PASS`** (`CLI 25/25`, `FR1 19/19`, `FR0 19/19`, `SEC 19/19`, `bypasses = 0, crashes = 0`).
- **Live `publish/aletheia-fast-mutate --guards require_ok --workers 4 --timeout 180 --max-mutants 0`:** **`117 / 117` (`100.0%`, `survived = 0`, `timeout = 0`, `truncated = false`, `null_mutant = passed`)** (`siliquant85_pattern_oracle.py` `3/3` + `siliquant85_pattern_audit.py` `114/114`).
- **Whole-File Exhaustive DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`):** **`136 / 136` (`100.0%`, `39` nodes, `survivors = []`)** (`siliquant85_pattern_oracle.py` `21/21` across `6` nodes + `siliquant85_pattern_audit.py` `115/115` across `33` nodes).
- **`Moissanite-Labs/siliquant` Repo Checks (in Private Snap):** `checks/claim_ledger.py`, `checks/plan_before_data.py`, and `checks/number_trace.py` **`3 / 3 RC = 0`**.
- **Dual `audit-check --strict-ancestors --safety-scan --scripts` (`aletheia-fix-lean-gates-v2` & `aletheia-fast-mutate`):** **`PASS ×2`** (`5` files, `2/2` R4 scripts bit-identical, `0` safety findings, `0` failures).
- **Read-Only `git merge-tree --write-tree` (in Private Snap):** **`11 / 11 RC = 0`** vs `origin/main` (`ed5fbd54`) + ALL `10` open `Moissanite-Labs/siliquant` PRs (`#57 [3be6bfde]`, `#67 [45cd17ca]`, `#81 [ff6c4c3e]`, `#82 [863c1752]`, `#83 [1fab8913]`, `#84 [b40e8d2f]`, `#85 [49283ff4]`, `#86 [2838cba6]`, `#87 [c36a843c]`, `#88 [67c77065]`).
