# NANO SHIP RECEIPT: Dujella BSD Mellin stress-test study

- PR: https://github.com/Foundation-0/math0/pull/370 (branch study/dujella-torsion-bsd-mellin-stress-test)
- Commit: 8c13a5e8e7754abd86209e0e79f61fd9bad4e85c
- Files: 18 added under studies/dujella-torsion-bsd-mellin-stress-test/ (incl. data/ with 9 bundled inputs)
- SHA256SUMS: 17 entries, sha256sum -c exits 0
- Scripts: verify_dujella_bsd.py + independent_crosscheck.py pass under -I -B, -I -O -B, -I -B -W error; 6/6 runs byte-identical to VERIFICATION_RECEIPT.json, empty stderr, 13/13 controls rejected
- SquareGate.lean: lean + leanchecker --fresh pass; axioms propext, Classical.choice, Quot.sound only
- Hygiene: sweep clean except 4 tex URL/math false positives (DOI V12.N2.A2, M2 math, EM22 and ~ctm/home URL dirs); zero /home/ local paths
- apros gate (--dupes --strict): README.md, FINDINGS.md, DUJELLA_BSD_STRESS_TEST.md, PR body all 0 failures / 0 warnings; live PR body read-back also 0/0
- CI: Analyze (actions) pass, Analyze (python) pass, CodeQL pass
- Cleanup: /tmp/ship_dujella_bsd_math0 and temp files deleted
