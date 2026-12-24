# Blueprint Quote Engine verification · 12 December 2026

[Private PR #2](https://github.com/aska-physical/[REDACTED_SECRET:private_org_ref]/pull/2) is open against main.
Commit `6dca147fb48dc3b5509f3af87a9a4776adb50708`. GitHub confirmed private visibility before push.

- The synthetic gate passed with 0/1,000 false releases, 450/450 invariant releases (100%), 450/450 verified ambiguity witnesses and 100 incomplete-scope holds.
- Manual touches fell from 1,000 to 550 (45% reduction). Reviewer time was not measured.
- Across 1,000 loaded Warren trusses, CPU median and p95 were 0.597909 ms and 0.755599 ms in normal mode.
- Optimized median and p95 were 0.6034365 ms and 0.762619 ms. Warnings-as-errors gave 0.6096365 ms and 0.767910 ms.
- At 1/48 scale, 144+144, 145+143 and 144¼+143¾ inches close at 288. The latter two change six posts to seven and 3,000 cents to 3,100. Both pairs trigger HOLD_AMBIGUOUS.
- Kantorovich’s two stocks yield 161 kits at zero kerf and exactly 160 for every positive kerf through 50 mm per gap.
- The two-cell F₃ trial (12,13) gives −1784/15 at stiffness 39/4 despite positive mechanism stress. Equilibrium alone cannot certify stability.
- All 70 tests and the benchmark passed under `-I -B`, `-I -O -B` and `-I -B -W error`. A negative control caught one injected false release.
- C11 and Lean passed with warnings as errors. The clean-source `aletheia audit-check --safety-scan` passed with zero findings.
- CPU only, peak child RSS 482,860 KiB, WEIGHTS=0, synthetic inputs only, zero client bytes.
