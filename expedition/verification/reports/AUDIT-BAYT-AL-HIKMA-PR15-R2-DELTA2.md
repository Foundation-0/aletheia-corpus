# External & Deterministic Audit — `Foundation-0/bayt-al-hikma#15` (`R2-DELTA2`)

- **Target:** `Foundation-0/bayt-al-hikma#15` (`feat/capture-s89-s90-s92-heritage-and-close-8-9`, `isPrivate == false`)
- **Commit Reviewed:** `c7447dd5bdfa3868213f51d2f050f5e9b34e57c1`
- **Auditor Provenance:** External deterministic suite (`3× -I` parity, `aletheia` audit-check / mutate, cold `Lean 4.36.0` `lake build` + `leanchecker --fresh`) + external reviews (`claude 2.1.332` `sonnet`, `vibe 3.1.4` `deepseek-v4-1-flash-1017`)
- **Verdict:** **`PASS`**

---

## 1. 9-File Delta SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `PREREGISTERED_HYPOTHESES.md` | `8513d403963041c6996818218f4d6f389bd92fd2c048f1fc4b99119c7f2087b7` |
| `README.md` | `c3fbf516f47b7ef727e23c0d2ab46e7f738eef6dfcb16748e635d54dbdccb34c` |
| `heritage-corpus-atlas/ClassicalHeritageAtlas.lean` | `83274dde83f2aa8cc5629b4509e9ff8e755ae724bc6f5d6f00d106bec3212cab` |
| `heritage-corpus-atlas/REPORT.md` | `1acf523a922c88bf3a5b50aabd9aeaa496d82a4fdaee9b13407f6693a5dbcfcb` |
| `heritage-corpus-atlas/s89_heritage_atlas_certificate.json` | `34a9cb772c623ea046d9739c10fdad8111dce10ad6b3c0c866b18263f152d3e4` |
| `heritage-corpus-atlas/s89_heritage_atlas_oracle.py` | `b37f0b5218306edc65e26f3559718b715be6306ec80bc252b2b848890ef4649f` |
| `heritage-exact-operators/REPORT.md` | `4ab46f8315774158a343d37ee613689cb6bb2c400585d1d2e6bc8b2bd46c2fca` |
| `test_verify_all_standalone.py` | `d7dd972b973cde38886261ae2ffa3a397b5010543d667568e2cd12c8a6ddc83b` |
| `verify_all_standalone.py` | `fb5262affd98fc17c523807817f3f4e5472f3dd2e18518b4f7d551e2ed192718` |

---

## 2. Closure Verification of Prior `NEEDS-FIX` Findings (`100% CLOSED`)

1. **`heritage-exact-operators/REPORT.md:235-245` (§10 Inventory Table Reconciled `7 / 7`):**
   Direct disk inspection (`wc -l`, bytes, mode `0o644`, `sha256sum`) matches all `7 / 7` companion rows cleanly:
   - `HeritageExactOperators.lean`: `950` lines, `56,149` B, `0o644`, `4ac15befb87c774d6fa114e2b864639c68c32f5e170c65e3b6af2ef472cfede3`
   - `lakefile.toml`: `6` lines, `140` B, `0o644`, `70df68cd815c757ccb7461560b9765c2f206313449a0cbe3759ab5a42501dac9`
   - `lean-toolchain`: `1` line, `25` B, `0o644`, `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
   - `s90_heritage_operators_certificate.json`: `0` (`1` logical), `17,451` B, `0o644`, `51430e59d32471e0cbafd3836a8d4438511a41fc89aac5594a9b9b1adcddd2bd`
   - `s90_heritage_operators_oracle.py`: `736` lines, `30,804` B, `0o644`, `222120eabcb2b478ca8210e0b1f1abf6e252aa83989cf3feaf26035fc6500aaf`
   - `test_s90_heritage_operators_r5.py`: `1,232` lines, `86,744` B, `0o644`, `a3f74718261b80a0ce57e017aa527c2a8dc59b50312ab1dadce1387e8d8df571`
   - `verify_s90_heritage_operators.py`: `1,182` lines, `57,897` B, `0o644`, `a1782054c798f252bbf98ddcff82c8a1ff0c674b342d97fae5d2d2fc6ffc1551`
   - Re-pinned SHA-256 of `heritage-exact-operators/REPORT.md` verified via `verify_all_standalone.py`.
2. **`verify_all_standalone.py:700-715` Formatting Symmetry (`PASS`):** Both `claude sonnet` and `deepseek-v4-1-flash-1017` independently confirmed exact formatting symmetry between `live_sha256={...[:16]} live_rc={r.get('live_rc')}` and `sha256={sha16} cert_rc={r.get('cert_rc')}`.

---

## 3. Deterministic Gates (`ALL PASS`)

- **Mergeability:** `2 / 2` live `git merge-tree --write-tree RC=0` against `origin/main` and `origin/pr-10`.
- **Isolated `3× -I` Parity:** `verify_all_standalone.py --json` produces bit-identical output (`SHA-256 = 72719ba8a18d6d2ff7595d80762b6f8c4da1eb5ccf346464deb4f0ae17ab757e`) across `-I -B`, `-I -O -B`, and `-I -B -W error`, plus `--live --json` (`77f4bc42...`); `test_verify_all_standalone.py` exits `0` (`0 B`) across all `3` isolated modes.
- **`aletheia audit-check`:** `PASS` (`passed: True`, `leak_count: 0`, `bare_assert_count: 0`, `lean_findings_count: 0`, `ancestor_permission_findings_count: 0`, `safety_findings_count: 0`, `path_findings_count: 0`).
- **Mutation Gate:** `48 / 48 = 100.0%` `aletheia mutate --guards require_ok --max-mutants 0 --timeout 25 --workers 4` (`0` survived, `truncated: False`). *(Non-blocking test-coverage note: standalone `BoolOp` `and`/`or` flips on `verify_all_standalone.py` `main()`/`:539,623,637,639,705` killed `5 / 10` under `test_verify_all_standalone.py`, as `main()` CLI failure branches on mocked `root_check`/`--live` are tested directly at `verify_root_files_and_fetch_manifest`/`verify_study` unit level rather than through `main()`.)*
