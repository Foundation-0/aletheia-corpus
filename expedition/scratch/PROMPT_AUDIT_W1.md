# Adversarial Audit: Mission W1 (Isolated Copy)
You are auditing an isolated copy of Mission W1 in CWD (`w1_ws_compiler.py`, `test_w1_ws_compiler.py`, `WSCompilerCert.lean`, `VerifyAxioms.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `w1_results.json`).
DO NOT touch any files outside CWD. Write your concise audit report to `AUDIT_W1.md` in CWD (`<=50` lines) and finish promptly.

Check thoroughly:
1. **Oracle Independence (Law 2/3):** Inspect `exact_reference_oracle` vs `Machine.run` / `compile_weights` / `decode` in `w1_ws_compiler.py`. Confirm ZERO shared weight matrices or matrix ops between oracle and compiled model. Check `kg_w1_1` (`1,281` cases, `1,830,400` MLA scores, `0` noise error), `kg_w1_2` (random null, rotated-PTQ null, `0/63` CSR vs `42/63` dense collateral), and `kg_w1_3` (`8` R5 negative controls).
2. **Lean `4.36.0` Soundness & Non-Vacuity:** Inspect `WSCompilerCert.lean` and `VerifyAxioms.lean`. Verify every domain theorem (`mla`, `hbri`, `round4`, `round2`, `dyadic_dequant_round4`, `dyadic_dequant_round2`, `saturated_unit_depth`, `python_compiled_expert_bit_exact`, `compiled_parity_step`, `compiled_parity_universal`, `cow_update_neq`, `quantized_rotation_drift_witness`, `packed_low_bit_flip_output`) for non-vacuous hypotheses, zero banned tokens (`sorry`, `axiom`, `native_decide`, `unsafe`, `set_option`, `partial`, `import Lean`), and exact 1-to-1 coverage with `VerifyAxioms.lean`.
3. **Engineering Hygiene:** Check for bare `assert`s, host-path literals, silent fallbacks, or misleading claims.
4. Classify findings strictly as `P0` / `P1` / `P2` with `file:line`, and give an honest Law-4 verdict (`PROMOTED` / `PARTIAL` / `FALSIFIED`) + novelty (`N0` / `N1`).
