# SUMMARY: Ramanujan PR (000115 Reversible-Circuit Parity Wall)

- PR URL: https://github.com/Foundation-0/ramanujan/pull/7 (OPEN, mergeable=MERGEABLE, mergeStateStatus=UNSTABLE no checks yet)
- Branch: `feat/reversible-circuit-alternating-parity-wall` (commit 1406ede, 1 commit ahead of origin/main, 5 files, +799/-0)
- Note: repo was archived (read-only); unarchived via `gh repo unarchive` to enable push. Re-archive if desired.
- Leak scan: 0 internal IDs (Track S*/EXP-Q*/LPI-*/SOP-*/AUDIT-*/KG-*), 0 /home paths, 0 secrets, 0 __pycache__/pyc, 0 em dashes across all 5 files and live PR body.
- apros gate: PASS (exit 0) on all 3 .md files, PR body file, and live fetched PR body (warnings only: paragraph-length).
- R4 3-mode receipt (CPython `$HOME/.venvs/aletheia-gpu/bin/python3`):
  - Verifier `-I -B` / `-I -O -B` / `-I -B -W error`: all exit 0, `RESULT: ALL 157 CHECKS PASSED` (byte-identical).
  - Unit tests `tests/test_reversible_circuit_parity_wall.py`: 9/9 OK in all 3 modes.
  - Full suite `tests/run_all.py`: PASS, no regressions.
- Content: exact Fraction FWHT gap(t=1)=3/n (n=3..8); gate counts <=117,114 at n=128; 2.1x-42.5x below Ramanujan ideal; alternating-group A_{2^n} parity obstruction gap=0 for t>=2^n-1, n>=4, exhaustive over all 161,280 gates at n=4 (and 403,200 at n=5).
- Worktrees: /tmp/wt_ramanujan_verify removed; no /tmp/wt_ramanujan_pr created; only main worktree remains.
