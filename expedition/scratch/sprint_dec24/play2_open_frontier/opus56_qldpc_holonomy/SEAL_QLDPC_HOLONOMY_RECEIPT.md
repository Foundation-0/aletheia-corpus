# QldpcHolonomy seal receipt (2026-12-28)

Scope: `deliverable/` sealed with no Lean proof changes. Only `search/*.py` hygiene changed (explicit checks in place of bare asserts, local-import bootstrap for isolated mode).
- `lake build --wfail`: RC=0, Build completed successfully (35 jobs).
- `lake env lean AxiomAudit.lean`: RC=0. 496 constants (313 theorems), 16 modules; axioms used: [Quot.sound, propext]. 41 printed theorems: 40 on [propext, Quot.sound], first_round_odd on [propext]. Zero Classical.choice, Lean.ofReduceBool, Lean.trustCompiler, sorryAx.
- `leanchecker --fresh QldpcHolonomy`: RC=0.
- Scan: 0 sorry, 0 admit, 0 axiom declarations in Lean sources.
- Counts: 17 Lean files, 3378 lines; 204 theorem, 73 def, 4 instance, 2 structure, 1 inductive declarations.
- Python compile: all 8 search scripts RC=0. circuit.py RC=0 under -I -B, -I -O -B, -I -B -W error; identical 11-example output each time. 0 __pycache__ or .pyc files remain.
- SAT scripts compile only here; python-sat is not installed in this environment, so they were not run.
- Prose gate on deliverable/README.md (--dupes --strict): 0 failure(s), 0 warning(s). README had no receipts placeholder and was unchanged.
- Leak scan over 29 tracked files (excluding .lake/): 0 hits.
- SHA256SUMS: 29 entries, sha256sum -c 29/29 OK (RC=0), no strays. Digest of SHA256SUMS: b0cb9e5f5b75af3ad2ed16016f41fcb7dadfedfd5930e88b6358d4ab560e2041
- Report receipts filled in OPUS56_QLDPC_HOLONOMY_REPORT.md. No git push, PR, or GPU use.
Ready for blinded 7-gate cross-family audit.
