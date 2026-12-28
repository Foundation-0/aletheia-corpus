# NANO_SHIP_LOCAL15_RECEIPT

## PR #404 shipped to Foundation-0/math0

- **PR**: https://github.com/Foundation-0/math0/pull/404
- **Branch**: `study/ramsey-c4-c4-c4-k4-36` -> `main`
- **Title**: Add R(C4, C4, C4, K4) >= 36 lower bound with Lean 4.37.1 proof
- **Commit**: `ad2ac22` (author: shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By)

## Verification chain

1. Source `sha256sum -c SHA256SUMS`: 13/13 OK, zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`)
2. Target dir `studies/ramsey-and-covering-records/` absent on `main` (confirmed before copy)
3. Post-copy target `sha256sum -c SHA256SUMS`: 13/13 OK
4. `git add -f` staged exactly 14 files (13 checksummed + `SHA256SUMS`), zero missing/extra
5. `git archive HEAD:studies/ramsey-and-covering-records` extracted to `/tmp/pr66_tree_check`: 13/13 OK
6. PR body apros gate (local + live readback): 0 failures, 0 warnings (both `--dupes --strict`)
7. CI checks: CodeQL pass, Analyze (actions) pass, Analyze (python) pass
8. Source re-verified after cleanup: 13/13 OK

## Cleanup

- Isolated clone `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr66_math0_ramsey_36/`: deleted
- `/tmp/pr66_ramsey36_body.md`, `/tmp/pr66_ramsey36_live.md`, `/tmp/pr66_tree_check/`: deleted
- Source deliverable untouched (read-only throughout)

## Result

R(C_4, C_4, C_4, K_4) >= 36 (raised from 34). Interval narrowed from [34,48] to [36,48]
per DS1 rev. 18. 35-vertex 4-coloring, 52,360 four-sets checked, 11 Lean 4.37.1
`Init`-only theorems. Optimality open.
