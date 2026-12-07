All rows are now self-validating: each selected gate catches a plain `sorry` and flags nothing on a clean source, so the FAIL rows are real gaps rather than harness artifacts.

## Audit result

`publish/aletheia-fix-lean-gates-v2/aletheia/lean_audit.py` **does not exist**. The canonical static Lean 4 scanner in that package is `aletheia/audit_check.py::audit_lean4_source`. Executed against the fixture set, that reference itself **misses 3: `dbg_trace`, `#guard_msgs`, `opaque`** — worth noting before using it as the bar.

| Track | Verifier | R11 Status | Missing R11 Patterns | Hygiene Issues |
|---|---|---|---|---|
| s85-mesh-transformations-unlock | verify_s85_mesh_transformations.py | PASS 18/18 | none | none |
| s86-sovereign-8gb-fourth-order-stack | verify_s86_sovereign_stack.py | FAIL 10/18 | dbgTrace, dbgTraceVal, dbgTraceIfShared, dbgSleep, dbgStackTrace, @[export], @[init], @[builtin_init] | none |
| s87-universal-higher-order-atlas | verify_s87_higher_order_atlas.py | FAIL 7/18 | dbg_trace, dbgTrace, dbgTraceVal, dbgTraceIfShared, dbgSleep, dbgStackTrace, @[export], @[init], @[builtin_init], #guard_msgs, opaque | none |
| s88-aletheia-mesh-cli | verify_aletheia_mesh.py | PASS 18/18 | none | test_s88_aletheia_mesh_r5.py:73 — literal `4-mode` inside a deny-list regex (guard, not a violation) |
| s89-islamic-heritage-corpus-atlas | verify_s89_heritage_atlas.py | FAIL 7/18 | dbg_trace, dbgTrace, dbgTraceVal, dbgTraceIfShared, dbgSleep, dbgStackTrace, @[export], @[init], @[builtin_init], #guard_msgs, opaque | none |
| s90-heritage-exact-operators-lean4 | verify_s90_heritage_operators.py | PASS 18/18 | none | none |
| s91-transhistorical-k26-convergence | verify_s91_transhistorical_k26.py | PASS 18/18 | none | test_s91_transhistorical_k26_r5.py:88 — literal `4-mode` inside a deny-list regex (guard, not a violation) |
| s92-raw-arabic-scientific-mesh | verify_s92_raw_arabic_mesh.py | FAIL 13/18 | dbgTrace, dbgTraceVal, dbgTraceIfShared, @[init], @[builtin_init] | none |
| s93-openai-omega94-vs-vpvnp-forensics | verify_s93_omega94_vpvnp.py | PASS 18/18 | none | none |
| s94-neuron-basis-bonsai-sleep-convergence | verify_s94_wave6_convergence.py | FAIL 11/18 | dbgTrace, dbgTraceVal, dbgTraceIfShared, dbgSleep, dbgStackTrace, @[init], @[builtin_init] | none |
| s95-aletheia-specialist-foundry | none | N/A | all 18 (no verifier in track) | none |
| s96-beyond-lora-and-inkling2-loop | verify_s96_beyond_lora_inkling.py | FAIL 7/18 | dbg_trace, dbgTrace, dbgTraceVal, dbgTraceIfShared, dbgSleep, dbgStackTrace, @[export], @[init], @[builtin_init], #guard_msgs, opaque | none |
| s97-recursive-weight-space-hill-climb | verify_s97_wse_hc.py | FAIL 10/18 | dbgTrace, dbgTraceVal, dbgTraceIfShared, dbgSleep, dbgStackTrace, @[init], @[builtin_init], #guard_msgs | test_s97_wse_hc_r5.py:4 — `/dev/null` inside a docstring stating the ban |
| s98-5org-trust-boundary-unification | verify_s98_trust_boundary.py | N/A 0/18 | all 18 — no static scanner, only live `verify_lean4_file_live` | none |
| s99-optifab-5org-convergence | verify_s99_optifab_convergence.py | PASS 18/18 | none | none |
| s100-tokenpage-abios-scry-and-m1max-handoff | verify_s100_tokenpage_handoff.py | PASS 18/18 | none | none |
| s101-bend2-ptx-loom-compiler-tomography | verify_s101_compiler_loom.py | PASS 18/18 | none | none |
| s102-drosophila-malecns-connectome | verify_s102_malecns_connectome.py | PASS 18/18 | none | none |
| s103-exoplanets-frontier-audit | verify_s103_exoplanets.py | PASS 18/18 | none | none |

Method: imported each verifier read-only (cwd `/tmp`, stdout captured), auto-selected the one Lean function that discriminates clean vs violating input, then called it on 18 Lean fixtures plus a `sorry` sanity probe. Every reported row catches `sorry` and passes a clean source, so the missing-token lists are scanner gaps, not harness noise.

Two things to flag:
- You listed 18 named escape tokens but described them as 16. I audited all 18; the counts above are out of 18.
- `audit_lean4_source_r10` exists in three revisions. s101's copy catches everything; the copies vendored into s87, s89 and s96 are older and miss the dbg/attr/guard/opaque rules — fixing those three is a copy-forward, not new work.
- Hygiene is otherwise clean: zero real `assert` statements anywhere in s85–s103 (every earlier hit was inside a docstring, an `assertFalse` message, or a deny-list regex).
