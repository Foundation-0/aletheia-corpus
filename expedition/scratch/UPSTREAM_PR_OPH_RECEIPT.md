# UPSTREAM PR OPH — RECEIPT

- **PR:** https://github.com/FloatingPragma/observer-patch-holography/pull/1376
- **#1078 comment:** https://github.com/FloatingPragma/observer-patch-holography/issues/1078#issuecomment-7849936407
- **Commit SHA:** `7416b4db17fa2536d9bc9d86e3a0b6d8a059f8d9`
- **Branch:** `feat/exact-jacobson-h4-z6-audit` (ahrazzle/observer-patch-holography)
- **Files added:** `Lean/Screen/FiniteScreenAudit.lean`, `code/finite_screen_audit/verify_finite_screen_audit.py`, `code/finite_screen_audit/README.md`
- **Python 3x R4 parity:** SHA-256 `b809bae626b9cae957e2faf48907f199af45b4b7d328dcc648f1f29492cbd73f` (identical across `-I -B`, `-I -O -B`, `-I -B -W error`); 106/106 gates PASS, RC=0; 0 bare asserts; 0 `__pycache__`
- **Lean:** `lake build Screen.FiniteScreenAudit` clean; `leanchecker --fresh Screen.FiniteScreenAudit` RC=0; `#print axioms` → standard only (`propext`)
- **Leak scan:** 0 hits (`/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia|swarm|kaizen`)
- **Git status:** only 3 added files; 0 `.lake/`; 0 `__pycache__/`
- **Cleanup:** YES (`upstream_pr_oph/`, `lean_draft/` removed)
