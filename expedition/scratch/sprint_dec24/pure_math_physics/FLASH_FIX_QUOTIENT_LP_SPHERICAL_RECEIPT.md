# Flash fix receipt: quotient_lp_spherical_tightenings

Re-sealed and fully verified after the R1 audit fixes. The prior run's edits were inspected against every finding and were complete; no further source edits were needed. All checks below were executed in this session.

- P1-1: all 4 entrypoints now os.lstat every component of the unresolved absolute root path; live negative control runs all 4 scripts against a symlinked parent component and a final-component symlink, 8/8 rejected.
- P2-1: AST scanner resolves import aliases, forbids eval/exec/compile/__import__/getattr/pow/vars/__builtins__, dunder attributes, true division, non-constant exponents, assert, and json.loads without parse_float; 32 controls cover every bypass route.
- P2-2: crash_as_kill is now a measured misclassification count, not a constant; 12 crash controls, 0 misclassified.
- P2-3: the 3 non-mathematical mutant pairs removed; 13 semantic pairs, all live algebra obligations, 26 mutants killed in both engines.
- P2-4: contact style removed; both engines require style "bv" and the manuscript describes no style.
- P2-5: internal REPORT document references removed from independent_oracle.py.
- P2-6: Python 3.10+ and POSIX enforced in all 4 entrypoints and stated in README.md and MANUSCRIPT.md.
- P2-7: previous cutoff 23/50 now sourced to the companion certificate data (cap previous_cutoff) cited in section 5.
- P2-8: citation completed and verified against AMS: "Universal bounds for spherical codes: the Levenshtein framework lifted", Math. Comp. 90 (2021), 1323-1356 (the auditor's remembered end page 1360 was incorrect).

Counts: 26 source mutants, 12 certificate mutants (24 rejections), 12 crash controls (0 counted as rejections), 4 exactness scans, 32 scanner controls, 8 symlink controls, 11 proofs plus cap 15.
3-mode check (plain, -O, -W error): all exit 0, empty stderr, byte-identical stdout SHA-256 8723932b3e213b353342eda3cf19386ce6fd13e5f45e77a2b5adc672f5fc5b60.
Manifest sha256sum -c: 8/8 OK. Read-only replay (0444 files, 0555 directory): exit 0, identical stdout digest, empty stderr.
Hygiene: apros gate 0 failures / 0 warnings; PYCACHE=0; zero float literals in the 4 scripts (AST-enforced) and CERTIFICATES.json; zero /home/ paths, internal tracking IDs, em/en dashes or spaced --; exactly 9 public files.
