# Pure Mathematics & Init-Only Lean 4.37.1 Finish Pass: `QldpcKunneth`

You are resuming and finishing an existing `Init`-only Lean 4.37.1 formalization (zero Mathlib, zero external packages) in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/`

First read your previous handoff report:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/OPUS56_QLDPC_KUNNETH_LEAN_REPORT.md`

All 11 Lean modules (`4,339` lines), the root module, `AxiomAudit.lean`, `README.md`, and helper scripts in `work/` are already written. Only the final compilation, verification, export cross-check, cleanup, and final report remain.

## Strict Mathematical & Lean Hygiene Constraints
1. **Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `Classical.choice`, zero Mathlib imports (`Init` only).** Every theorem and definition across the entire package must depend ONLY on `[propext, Quot.sound]` (or empty `[]`), verified by `AxiomAudit.lean` (`Lean.collectAxioms` across all declarations in the package) and by `lake env "$HOME/.local/bin/leanchecker" --fresh`.
2. Watch for hidden `Classical.choice` triggers in Lean 4.37.1 core (`List.getD` -> use structural recursion `lget`; `BEq Int` / `!=` on `Int` -> use `!decide (a = b)`).
3. **Lean Pool Discipline:** Wrap every `lake build`, `lake env lean`, and `leanchecker --fresh` invocation with:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --pool lean --wait-seconds 600 -- <cmd>`
   Run `lake build --wfail`, `AxiomAudit.lean`, and `leanchecker --fresh` as separate synchronous commands (no background polling loops).
4. **Honesty & Scope:** Only claim theorems unconditionally proved and verified by `leanchecker --fresh`. Keep the exact refutation of general `k_LP = 2K` (counterexamples at `L = 7` and `L = 3`) and the exact proved general SNF/diagonal Künneth formula `k = 2 * sum_{i,j} deg gcd(d_i, e_j, t^L - 1)`, 1x1 law for all `L >= 1` (odd and even), layered `2K` law, hypergraph product law `dim ker A * dim ker B^T + dim ker A^T * dim ker B`, and concrete `P = 127` / Panteleev-Kalachev `[[254,28]]` / `[[126,28]]` / `L = 12` / study factor instances.

## Exact Finish Checklist
1. Inspect `work/mono.out` and run `work/mono.sh` (using the Lean pool guard) to verify all modules compile cleanly with zero errors and zero warnings (`lake build --wfail` RC=0). Fix any remaining proof or lint issues cleanly.
2. Remember `deliverable/.../Instances.lean` is generated from `work/Instances.template` via `work/gen_instances.py` run from `deliverable/` (keep template and generated file in sync if edited).
3. Run `work/verify_full.sh` inside the Lean pool on `deliverable/` AND on an isolated clean copy (e.g., `work/isolated_check/`, NOT `/tmp`), confirming:
   - `lake build --wfail` RC=0
   - `lake env lean AxiomAudit.lean` RC=0 showing `[propext, Quot.sound]` ONLY across every exported constant/theorem
   - `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>` RC=0
4. From `deliverable/`, run `lake env lean ../work/Export.lean` (in Lean pool) and `python3 -I -B ../work/crosscheck.py` to independently cross-check every exported parameter/dimension/rank against the companion study's exact data.
5. Update `deliverable/README.md` so every single claim, line/module/theorem count, build command, and axiom audit statement matches the exact verified artifacts. Run:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md`
   and require `0/0` (zero internal IDs, zero host paths like `[REDACTED_SECRET:unix_home_path]`, zero em dashes).
6. Clean up: delete `work/isolated_check/` and delete `deliverable/.lake/` so `deliverable/` contains clean source files only (no `.lake/` cache).
7. Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS` itself) and verify `(cd deliverable && sha256sum -c SHA256SUMS)` passes 100%.
8. Replace `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_kunneth_lean/OPUS56_QLDPC_KUNNETH_LEAN_REPORT.md` with a concise final report (`STATUS: COMPLETE` if and only if every gate above passed 100% with RC=0, otherwise `STATUS: INCOMPLETE` with exact blocker) containing:
   - Exact file list, module/line/constant/theorem counts
   - Exact `lake build --wfail`, `AxiomAudit.lean`, and `leanchecker --fresh` (both `deliverable/` and isolated copy) RCs, runtimes, and axioms set
   - Exact `Export.lean` + `crosscheck.py` result
   - Exact `verify_apros_gate.py --dupes --strict` result
   - Exact `sha256sum -c SHA256SUMS` file count and result
   - Summary of every unconditionally proved theorem and the exact counterexamples refuting general `k_LP = 2K`.
