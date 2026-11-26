# External & Deterministic Delta-2 Audit — `aletheia#123` `S121`–`S127` Follow-Ups (`#4081`)

- **Timestamp (UTC):** `2026-11-26T18:52:00Z`
- **Target Repo & Commit:** `publish/aletheia-issue123-s121-s127-followups` (`fix/issue-123-s121-s127-followups @ c2944ef2b4e03b278e7d400a0a0eda7f4de72107`). Note: parent commit is `49abcbac6641328f8a980690ee4dbbe05008a779` (`PR #126`, whereas stale local `refs/remotes/origin/main` points to `d8642c10a7a268d528983379ec3c9dcac4ca71f2`); `git diff --stat 49abcbac6641..c2944ef2b4e0` confirms strictly `4` modified files under `studies/tracks_s121_s124_s127/` (`aletheia/audit_check.py`, `aletheia/lean_r13b.py`, and `tests/test_lean_r13b_r5.py` are untouched relative to post-`#126` `49abcbac6641`).
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - External collaborator: `claude 2.1.332` (`--tools "Read,Grep,Glob"`, `9,354 B` read-only static audit — disjoint family from prior `#4043` external run)
  - Independent local deterministic & adversarial verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `git diff 49abcba..c2944ef`, `git merge-tree --write-tree`, `aletheia audit-check --strict-ancestors`, `3× -I`, R5 suite, `aletheia mutate`, and live Zone-B bundle tamper repros
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited Artifact SHA-256 Manifest (`4` Files Relative to `PR #126` `49abcbac6641`)

| File | SHA-256 |
|---|---|
| `studies/tracks_s121_s124_s127/README.md` | `0e5acf8f546087d141304c224256a43828168753cb09f8c307094343395d1416` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/mlos_zone_b_w11_loopcd_platosphere.json` | `3ee24c5ae3f2bca8083bd9abb2946c9667275ac12ec667e83877d780a0f318bb` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py` | `1769ad8a137d4a7935a1bbcdcaa475a013b05f566de6989921629e8df12dcf16` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/test_w11_live_loopcd_platosphere_r5.py` | `fed293875646352731ce9f407ef746cd65fc07247f6af53c1d10159ceaf674fd` |

---

## 2. Deterministic & Mutation Verification Gates (`PASS` Baseline)

| Gate | Result | Evidence |
|---|---|---|
| `git merge-tree --write-tree origin/main HEAD` | **`PASS`** | `MERGE_TREE_RC=0` (`c12ab714c83ffbcb661a24d280d88aff2b892430`) |
| `aletheia audit-check studies/tracks_s121_s124_s127 --strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** | `status: PASS`, `passed: True` |
| `3× -I` `--check-zone-b --json` | **`PASS`** | Bit-identical stdout SHA-256 `cb7403bc0fdec3669d7080a28138684b99814dfed65c8391f47a69e89c624f47` across `-I -B`, `-I -O -B`, `-I -B -W error` |
| `python3 -I -B tests/test_tracks_s121_s124_s127.py` | **`PASS`** | `Ran 6 tests in 38.062s` -> `OK` |
| `aletheia mutate` (`run_w11_live_loopcd_platosphere.py`, `--max-mutants 0 --workers 4`) | **`PASS`** | `killed = 51`, `survived = 0`, `passed = True` |
| Prior `HIGH` finding closure (`verify_w11_zone_b_bundle`) | **`CLOSED`** | `:544-585` & `:603-614` unconditionally enforce `schema`, `prereg_filename`, `prereg_sha256`, `gpu_name`, `clean_hardware_run is True`, `anomalies == []`, `profile_id`, `PINNED_PROFILE_SHA256`, strict `type(exit_code) is int` (`0`), start/end `gpu_name`, and `thermal_throttled is False` |

---

## 3. Confirmed Findings (Cross-Family Review + Live Repro)

1. **[MED] Non-ASCII SHA-256 digest triggers unhandled `TypeError` traceback instead of `RC=2` (`run_w11_live_loopcd_platosphere.py:540,:543,:555,:558`):**
   - Both `payload_sha256` (`:540`) and `receipt_sha256` (`:555`) validate only `type(...) is str and len(...) == 64` before calling `hmac.compare_digest` (`:543`, `:558`).
   - **Live Repro:** Setting `"receipt_sha256": "\u00e9" * 64` in `mlos_zone_b_w11_loopcd_platosphere.json` exits **`RC=1` with a full Python `Traceback`**: `TypeError: comparing strings with non-ASCII characters is not supported`.

2. **[MED] `determinism_pins` (and `host`/`gpu_telemetry_available`) are unchecked in `verify_w11_zone_b_bundle` (`run_w11_live_loopcd_platosphere.py:560-614`):**
   - **Live Repro:** Replacing `"determinism_pins"` with `{}` inside `mlos_zone_b_w11_loopcd_platosphere.json` and recomputing `receipt_sha256` passes `--check-zone-b` **`RC=0`** (`PASS S121_ZONE_B receipt_sha256=eb2c5059...`).

3. **[MED] Unkeyed unpinned self-hashes (`receipt_sha256`/`payload_sha256`), missing checkpoint binding, and unchecked probe/gate contents (`run_w11_live_loopcd_platosphere.py:540-558,:603-614`):**
   - Neither `receipt_sha256` nor the results `payload_sha256` is pinned in verifier/tests (and neither binds the model checkpoint / `eval.bin`), and `verify_w11_zone_b_bundle` checks no probe fields or gate verdicts inside `w11_live_loopcd_platosphere_results.json`.
   - **Live Repro:** Stripping `probe_a_loopcd_strang_holosphere_v3`, `probe_b_platos_key_spheremap_procrustes`, and `wall_seconds` down to `{schema, prereg_filename, prereg_sha256, gpu_name}` and re-hashing the bundle passes `--check-zone-b` **`RC=0`** (`PASS S121_ZONE_B receipt_sha256=69a1fb63...`).

4. **[MED] Runner vs committed results `git_head` schema drift & missing results-vs-receipt `git_head` check (`run_w11_live_loopcd_platosphere.py:587-610,:1655-1660`, `w11_live_loopcd_platosphere_results.json`):**
   - Runner outputs `**git_fields` into results JSON (`:1659`), yet committed `w11_live_loopcd_platosphere_results.json` has `8` top-level keys omitting `git_head` and `git_head_status` (only `mlos_zone_b_w11_loopcd_platosphere.json` includes `'git_head': None, 'git_head_status': 'not_captured_at_run_time'`), and the verifier never cross-checks `results_obj["git_head"]` against `receipt_obj["git_head"]`.

5. **[LOW] Residual I/O, git hardening, and test coverage nits (`run_w11_live_loopcd_platosphere.py:96-105,:373-417,:522,:599,:641-661`):**
   - Ancestor symlink checks (`:96`) suffer check-then-open TOCTOU (and `.resolve()` at `:522` strips ancestor links on default runs), while `is_symlink()` (`:97` on Python 3.11) and `os.fstat` (`:104`) sit outside an `OSError` handler.
   - `git` lookup relies on unpinned `PATH` without `UnicodeDecodeError` handling (`:373-417`); `_verify_git_commit_exists` (`:599`) checks only repo ancestry in `tdir`; `--selftest-stdlib` passes when the receipt is missing (`:644-648`); R5 suite lacks tests for non-ASCII digests, extra top-level keys, `clean_hardware_run=1`/`thermal_throttled=0` (`is` vs `==`), and empty `determinism_pins`.

---

## 4. Required Fixes Before Ready

- Enforce `^[0-9a-f]{64}\Z` before `hmac.compare_digest` (`:540,:555`), verify `determinism_pins` (`CUBLAS_WORKSPACE_CONFIG`, `TORCH_USE_DETERMINISTIC_ALGORITHMS`, etc.) cleanly inside `verify_w11_zone_b_bundle`, pin committed `receipt_sha256` / results `payload_sha256` (or verify/recompute probe gates & schema allowlists), and reconcile/cross-check `git_head` between runner/committed results and receipt.
- *(Note for repository maintainers outside this PR: upstream `PR #126` findings in `aletheia/audit_check.py:1353-1364` and `aletheia/lean_r13b.py:448-456` remain separate follow-up work on `origin/main`.)*
