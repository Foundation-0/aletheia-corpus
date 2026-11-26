# External & Deterministic Delta-3 Audit — `aletheia#124` `S151` Multimodal Interposition (`#4117`)

- **Timestamp (UTC):** `2026-11-26T19:59:00Z`
- **Target Repo & Branch / Commit:** `publish/aletheia-s151-multimodal-interposition` (`feat/study-multimodal-historical-interposition @ 4d116c94e217b425b9ee4ba151d129c44e735871`, parent `8f8deb2fa9e532995a6f5cdd92b8b0fa15dc9628`, branched off `#120 @ d8642c1`, `git merge-tree --write-tree origin/main HEAD -> RC=0`; `HEAD` diff touches only `4` files under `studies/multimodal_historical_interposition/` + `tests/test_study_multimodal_historical_interposition.py`, `0` edits to `aletheia/safety.py`, `tests/test_safety_evasions_r5.py`, `ANALYSIS_PLAN.md`, or `open_room_interposition_results.json`)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator: `grok 1.0.92` (`grok-4.7-build-fast`, read-only archive snapshot, `4,354 B`, `RC=0`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`): `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`, `3× -I` parity (`--check-bundle`, `--selftest`, R5 tests), `tests/run_all.py`, dual `aletheia mutate`, `69`-site whole-file AST `BoolOp` sweep, and direct live overflow/UTF-8 CLI probes
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 1` non-blocking note)

---

## 1. Audited Artifact SHA-256 Manifest (`6` Study & Test Files, Repo == Archive)

| File | SHA-256 |
|---|---|
| `studies/multimodal_historical_interposition/ANALYSIS_PLAN.md` | `b42768b8ddb0fdb3835e35c7eb739e2474a7e3b7d715fabda23b7140b8bd6f81` |
| `studies/multimodal_historical_interposition/REPORT.md` | `1195762976660b74c6a0e8a559f90b9fe629185510968f1c2efd798db72265db` |
| `studies/multimodal_historical_interposition/README.md` | `17501aec0566114796c28e36f61269744e256d42008995c3cd6563f7ec60f5f1` |
| `studies/multimodal_historical_interposition/open_room_interposition_results.json` | `d6da84ff911d063c4559b449dea31c58fd75a6c5cd30fd7032124de88de0b4f0` |
| `studies/multimodal_historical_interposition/verify_multimodal_interposition.py` | `ebd807ed14aa8fc8dab6113b4d45f9c185bea6847c951ef8d57a8411e36a0a48` |
| `tests/test_study_multimodal_historical_interposition.py` | `c847279f4ce580745e2d0313f29d7aa6f36f171f82fa54c7eb4b02770e36b68c` |

---

## 2. Deterministic, Mutation, & Live Probe Matrix

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability vs `origin/main` | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (clean) |
| Study `audit-check` | `aletheia audit-check studies/multimodal_historical_interposition --strict-ancestors --safety-scan --strict-unseeded --scripts verify_multimodal_interposition.py` | **`PASS`** (`passed: True`, `0` CRLF / pycache / leaks / bare asserts / safety findings, `1/1` R4 passed) |
| `3× -I` CLI & R5 Parity | `python3 {-I -B, -I -O -B, -I -B -W error}` (`--check-bundle`, `--selftest`, `test_study_multimodal_historical_interposition.py`) | Bit-identical stdout SHA-256 `302b6e16097de9562043b75f888762ebcc2c460e2534191f326e396e0727ddde` (`--check-bundle`) & `5fd52b2f60c3fd0e437a2eb05b0c93657d08ad3ffec1fba259a67289667573ad` (`--selftest`); **`11/11 OK ×3`** (`8.420s`, `5.716s`, `5.931s`) |
| Full Suite (`tests/run_all.py`) | `python3 -I -B tests/run_all.py` + isolated timing recheck | `272/273` passed; `1` untouched pre-existing wall-clock assertion (`tests/test_safety_evasions_r5.py:534`, `yaml_nested_args_4000`: `377.22 ms` / `500.12 ms` vs `< 300.0 ms` under heavy background multi-worker CPU load); isolated re-run `Ran 1 test in 0.746s -> OK` (`git diff origin/main..HEAD` on `aletheia/safety.py` & `tests/test_safety_evasions_r5.py` = `0` lines) |
| Dual `aletheia mutate` | `mutate studies/multimodal_historical_interposition/verify_multimodal_interposition.py --max-mutants 0 --timeout 30 --workers 4` (`default` & `--guards require_ok`) | **`183/183 = 100.0%` KILLED** (`default`) & **`183/183 = 100.0%` KILLED** (`require_ok`), `0` survived, `null_mutant=passed`, `truncated=False` |
| Whole-File AST `BoolOp` Sweep | Direct `and <-> or` sweep across `verify_multimodal_interposition.py` | **`69/69 = 100.0%` KILLED** (`0` survived) |
| Live Overflow & UTF-8 Probes | `p_raw=10**400` (`RC=2 BAD_PVAL_TYPE`), `bangbang_switches=10**400` (`RC=2 BAD_C2_RATIO`), `opt_lag_s=10**400` (`RC=2 C1_HOLONOMY_MEAN_MISMATCH`), `hard_stop_epoch_s=-10**400` (`RC=2 HARD_STOP_EXCEEDED`), non-UTF-8 `results.json` (`RC=2 RESULTS_FILE_BYTES_MISMATCH`), mocked non-UTF-8 `self_bytes` in `check_study_bundle` (`READ_PLAN_ERR`) | All probes fail closed cleanly without unhandled `OverflowError` or `UnicodeDecodeError` tracebacks |

---

## 3. External Review Summary (`grok-4.7-build-fast`, `Verdict: PASS`)

- **Prior MED Exception Paths Closed (`0` open):** Verified `_require_real` (`float()` `OverflowError` -> `StudyVerifyError`), `_verify_c1_evidence` division `OverflowError`, `_expected_verdicts` `float(Fraction)` `OverflowError`, integer `hard_stop_epoch_s` pre-bound against `ABSOLUTE_HARD_STOP_EPOCH` (`1795693500`), `check_study_bundle` self-read UTF-8 `READ_PLAN_ERR`, `O_NOFOLLOW | O_NONBLOCK` + `fstat(S_ISREG)` + size cap + ancestor symlink walk, and `main()` structured `RC=2` error handling.
- **Science & R5 Corpus Non-Vacuity:** Confirmed scorecard math (`2 CONFIRMED`, `4 PARTIAL`, `1 FALSIFIED`, `A1–C2`), digest pins across `REPORT.md:4-8`, `results.json`, and verifier `:57-59`, and explicit R5 policy vector list lengths (`78` rejected bad literals, `55` accepted good literals).
- **Non-Blocking Note (`1 LOW`):** `_read_regular_file_bytes` (`:1188-1195`) skips `.is_symlink()` on the first directory component directly under `/` (`idx == 0` unless parent-of-leaf), while `O_NOFOLLOW` protects intermediate directory opens from leaf-level traversal; all tested deeper symlinks fail closed as expected.

---

## 4. Verdict

**`PASS`** — All study gates, `3× -I` parity, `11/11 OK ×3` R5 tests, `183/183` dual mutation, `69/69 BoolOp`, `audit-check` (`PASS`), live overflow/UTF-8 probes, and disjoint `grok-4.7-build-fast` external audit passed cleanly with zero regressions (isolated `test_safety_evasions_r5.py` `test_05` wall-clock check `OK`).
