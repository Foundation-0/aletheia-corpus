# Ship receipt: stellarator coil tradeoff study

- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/42 (open)
- Branch: study/stellarator-coil-tradeoffs
- Commit: 93c37fafa6a3a874a78c5bbc243dc4507765a18b
- Path: studies/stellarator-coil-tradeoffs/ (64 files) + .github/workflows/stellarator-coil-tradeoffs.yml
- Renames: R2_*.md -> AUDIT_FINDINGS.md / METHODS.md / THEORY.md; r2_* -> prefix dropped
  (compare_tables.py, independent_audit.py, transport.py, search_continuations.py,
  symbolic_verify.py, margin.py, public_cases.py, quasr_screen.py, refinement.py,
  orbits.cpp; JSON/CSV outputs likewise). QUASR_LICENSE.txt intact.
- Local verification (venv python 3.13, numpy 2.5.5 / scipy 1.18.1 / sympy 1.14.0):
  py_compile clean (plain, -O, -W error); run_all.py PASS 161 s; run_all.py -O PASS 155 s.
- Checksums: SHA256SUMS 62 files, sha256sum -c 62/62 OK (regenerated after renames).
- Hygiene: rg '/home/|V3b|SOP-|LPI-|EXP-|Track S' clean; zero em-dashes; zero round tags.
- apros gate (verify_apros_gate.py --dupes --strict): 0 failures / 0 warnings on
  README.md, FINDINGS.md, AUDIT_FINDINGS.md, METHODS.md, THEORY.md,
  THEOREM_AND_LEAN_BLUEPRINT.md, staged PR body, and live PR body read-back.
- CI: all 4 matrix jobs pass on both runs (checksum, run-all, run-all-optimized,
  warnings-as-errors); gh pr checks --watch exit 0.
- Cleanup: /tmp/ship_stellarator_def and all temp files removed.
