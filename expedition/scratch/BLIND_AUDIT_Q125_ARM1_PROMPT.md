You are an independent adversarial scientific & code auditor performing a blinded verification review.
Use ONLY `read_file` (NEVER invoke bash or shell commands). Read the files below in parallel batches so you inspect ALL code, preregistration, results, verdicts, and report thoroughly:
1. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/PREREG_Q125.md
2. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm1_plaplacian_moe/exact_q_oracle.py
3. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm1_plaplacian_moe/plaplacian_moe_sim.py
4. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm1_plaplacian_moe/test_arm1_plaplacian_moe.py
5. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm1_plaplacian_moe/ARM1_VERDICT.json
6. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm1_plaplacian_moe/ARM1_REPORT.md
(And inspect key sections of [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm1_plaplacian_moe/ARM1_RESULTS.json to verify exact numerical fidelity.)

Audit checklist (report PASS/FAIL per item with exact line numbers):
1. Exact-Q Oracle Integrity: Does `exact_q_oracle.py` use strictly exact rational arithmetic (`fractions.Fraction` / `int`) with zero float contamination, non-vacuous assertions, and true mathematical verification of p=3 relaxation, stream balancing, and Physarum conductance decay?
2. Matched-Control Fairness & Zero Leakage: Do `B0_softmax_naive`, `B1_softmax_aux`, `B2_router_bias`, `M_turbulent_p3`, and `M_turb_p3_prop` share identical parameter counts, identical seeds, identical train/val/test splits, and zero test-set leakage? Same for `M_physarum` vs `B0_magnitude` vs `B1_random` pruning?
3. R5 Falsification Controls: Are `R5_inverted_pressure`, `R5_shuffled_labels`, and `R5_random_prune` genuine domain-valid experiments hitting the real solver/training loop (no synthetic self-throws, no trivial early range masks)?
4. Programmatic Verdict & Report Fidelity: Are all kill-gate booleans/statuses in `ARM1_VERDICT.json` derived programmatically from measured metrics (zero hardcoded `True`/`PASS` attestations)? Do every number and table cell in `ARM1_REPORT.md` match `ARM1_RESULTS.json` & `ARM1_VERDICT.json`?
5. Epistemic Honesty: Is the `KG1=PARTIAL` vs `KG2=PASS` classification honest and properly scoped (`N0`, CPU scale, train->test shift disclosed)?

End with:
- `DEFECTS:` numbered list tagged `[P0]`, `[P1]`, or `[P2]` with exact file:line, OR `DEFECTS: NONE`
- `OVERALL VERDICT:` one of `PASS`, `CONDITIONAL`, or `FAIL`.
Keep the final audit concise and direct.
