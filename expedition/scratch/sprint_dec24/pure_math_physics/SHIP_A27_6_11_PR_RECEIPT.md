# Ship Receipt: A(27,6,11) <= 65719 exact record

- PR: https://github.com/Foundation-0/math0/pull/539 (number 539, open)
- Branch: feat/a27-6-11-exact-record (pushed to origin)
- Commit SHA: f6175aa14ad133c81065eabbfdb01f17d1ffc1d2
- Repo directory: studies/a27_6_11_exact_record/ (11 files, mode 0644)
- 3-mode R4 stdout SHA256: 520b0a4929f30915ff18507a8fc9a95d32e51224b50abef1833071a90bd3379e
  (byte-identical stdout, empty stderr, exit 0 in standard, optimized, warnings-as-errors modes;
  R4 PASS modes=3 scripts=3 probes=12)
- SHA256SUMS.txt: 10/10 OK (source and worktree copies)
- PYCACHE=0 (no __pycache__, no .pyc, source and worktree)
- apros gate --dupes --strict: staged README.md + MANUSCRIPT.md 0 failures / 0 warnings;
  staged PR body 0/0; live PR body (fetched via gh) 0/0
- Secret scan: zero internal IDs, zero /home/ paths, zero secrets in staged diff
  (only hit was the hygiene scanner's own positive test fixture in run_r4.py)
- Isolation: worktree on /dev/shm removed after push; main working dir of publish/math0 untouched
