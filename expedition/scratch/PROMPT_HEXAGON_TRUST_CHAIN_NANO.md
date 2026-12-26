# Task: 60-Second Adversarial Trust-Chain Check on `ec-dlog-lean-v1` Export (`vibe/mistral-5-0-nano`)

In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/`, Nanoda + con-leche + leanchecker ALL accepted the 678 MB `solve.ndjson` (81,097 decls, 3 axioms, **57 `opaque`**).

## Two Surgical Forensic Checks (Python script reading the unpacked `.ndjson` files — NO Lean rebuild needed!)
1. **Inspect ALL 57 `opaque` declarations in `solve.ndjson` (and `statement.ndjson`):**
   - Print every single `opaque` declaration name!
   - Separate standard Lean/Init/Std/Mathlib `opaque` decls from ANY `opaque` inside `ECSolve.*`, `DLog.*`, `Expected.*`, `Links.*`, or project namespaces!
   - If ANY project-namespace `opaque` exists, inspect its exact type and whether it affects `Specification` / `Expected` / `Verification`.
2. **Verify `statement.ndjson` ↔ `checks/Expected.lean` Statement Fidelity:**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/ec_dlog_lean/checks/Expected.lean` and `checks/Links.lean`.
   - Extract the EXACT exported declaration types for `Links.search`, `Links.single`, and the top `Expected.*` / `ECSolve.Specification.*` definitions directly from `statement.ndjson` (and `solve.ndjson`)!
   - Verify whether the exported types in `statement.ndjson` match `checks/Expected.lean` + `ECSolve/Specification.lean` with ZERO hidden trivialization, vacuous premise, or `opaque` specification trick!
   - Also check the exact constant $c$ proved in `Links.search` / `elliptic_discrete_logarithm` inside `statement.ndjson` (is it an existential `∃ c, ...` or a concrete constant like `√12` or `20`?).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/TRUST_CHAIN_AUDIT.md` (**STRICTLY `<=30` lines**):
   - Full list/breakdown of the 57 `opaque` decls (`N` Mathlib/Std/Init vs `M` project-local!).
   - Exact exported type verification of `Links.search` and `Links.single` vs `checks/Expected.lean` + exact constant `c` proved!
   - Final airtight forensic status (`AIRTIGHT_EXPORT_TRUST_CHAIN` vs `STATEMENT_OR_OPAQUE_ANOMALY`).
