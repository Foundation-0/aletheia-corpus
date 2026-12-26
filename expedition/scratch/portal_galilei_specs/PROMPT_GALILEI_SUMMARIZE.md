# Summarize `STAGE1_GALILEI_VERDICT.json` & Diagnose `critical=1` (Fast <=45s)

Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/STAGE1_GALILEI_VERDICT.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/STAGE1_GALILEI_STATIC.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/STAGE1_GALILEI_STATIC_O.json`

Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/SUMMARY_GALILEI_STAGE1.md` (**strictly `<=30 lines`**) with:
1. Exact verdict (`PASS`/`FAIL`), `critical` count, `review` count, and the **EXACT description of the `critical=1` finding** in BOTH `STAGE1_GALILEI_VERDICT.json` (full live run) AND `STAGE1_GALILEI_STATIC_O.json` (is it a real Lean spec/axiom/mutation finding, or a bug in `spec_audit_stage1.py` itself?).
2. Leg 1 — Transitive upstream `lsernau/abc-lean` scan results (`axiom`/`sorry`/`opaque`/`partial`/`unsafe`/`implemented_by`/`csimp` counts + `#print axioms` parity across all 5 `math0#191` Lean files).
3. Leg 2 — Docstring/spec-alignment results across all 5 files + synthetic planted-defect recall (exact fraction).
4. Leg 3 — Lean mutation-oracle results (exact theorem names, mutation applied, exit code, and rejection reason).
5. Exact SHA-256 of `STAGE1_GALILEI_VERDICT.json` and whether `spec_audit_stage1.py` passes `python3 -I -B -W error --no-live` (run it once in 1s if not yet run!).
