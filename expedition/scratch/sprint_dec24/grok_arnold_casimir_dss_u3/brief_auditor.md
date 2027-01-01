# Swarm AP Brief — `ap-auditor-r4` (Independent R4 & Lean Auditor for Swarm AP)

## Mission
Independently audit ALL deliverables of Swarm AP (`@arnold-casimir-alg`, `@casimir-dissipation-test`, `@lean-arnold-casimir`) with zero shared code and strict scientific honesty!

## Concrete Assignment
- NEVER run `leanchecker --help` or `leanchecker -h`; wrap `lean`/`leanchecker` in `host_resource_guard.py --pool lean --timeout-seconds 300 --exec ...`.
- Write independent zero-shared-code R4 verifier `lean_casimir/verify_arnold_casimir_r4.py` (0 bare `assert`s, exact `Fraction`/`int`, deterministic across `-I -B`, `-I -O -B`, `-I -B -W error`, canonical SHA256 receipt).
- Verify `lean_casimir/ArnoldCasimirDss.lean` (`lean -DwarningAsError=true`, `leanchecker --fresh`, `0` sorry/axiom/`native_decide`, `import Init` only, universal binder-quantified theorems).
- Write `ARNOLD_CASIMIR_U3_AUDIT_REPORT.md` (`READY_FOR_PR` or `HOLD` with exact SHA256 hashes, theorem counts, R4 3/3 hashes, and honest dissipation-breaking boundary report). Flush early!
