# Venturi operating envelope · 11 December 2026

Local branch `feat/venturi-envelope-cert` in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3l-venturi-collars`
Commit `b15589b6d1a4b7f273c9fc6c20b2150194526324` directly on main `34fa64f86a3ede503a47e4b56de95010783c42f2`. Clean tree, nine additions.
Reviewed all remote heads, open issues #1, #2, #4 and PR #7. The cascade/cycle audit (e161369) is merged. PR #7 (04c319c) covers isolated physical operators.
The new study solves the shared fan equilibrium and last-turbine interval. Existing verifier, tests and results are unchanged.

## Findings
- With a 6 ACH target, a half-area throat admits α in [1/96, 125/864). At α = 1/9 the first collar passes.
- Adding a second gives (Q/q)² = 810/1103. Even zero second-turbine load cannot restore the target. The ACH cutoff is −197/864.
- Continuous maxima at fixed stage count include unequal competitors. One collar at (2/3, 16/27) gives √(32768/10125) W. On the second plant two at (8/9, 16/27) give 512/125 W at 6 m/s.
- These are hydraulic model results. The speed ceiling is an acoustic proxy and 16/27 a chosen cap. No NC-30, code, fan-stability, bench or electrical-output claim.

## Evidence
- Run `python3 -I -B studies/operating-envelope/check.py` and `sha256sum -c SHA256SUMS` from the clone.
- 15 root tests, 9 prior study tests, 11 new tests and 8 root controls passed. Both readers verified 22 shipped cases.
- Python and independent checked C11 each rejected 55/55 mutations. GCC -O3 -Wall -Wextra -Werror passed with and without ASan/UBSan.
- Three isolated modes produced byte-identical stdout, SHA256 `152c913c951622ddf605d937abd311d4d6aee183a660f9a1ae416803f3023e58`.
- Final full run peaked at 78,500 KiB by internal and external measurement. A 347,936 KiB launcher high-water mark was reproduced before tests and isolated from the run.
- All 20 manifest entries verified. Tracked hygiene and added Python AST scans passed.
- CPU only with CUDA hidden. No remote changes, Lean/Lake builds or paid APIs.
