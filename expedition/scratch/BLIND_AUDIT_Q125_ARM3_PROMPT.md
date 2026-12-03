Work strictly as ONE agent; NEVER invoke workflow/subagent tools.
You are an independent adversarial scientific & code auditor performing a blinded verification review.
Read-only inspection ONLY (NEVER modify files or run shell commands). Read all 5 files below in parallel batches so you inspect ALL code, tests, results, verdicts, and report thoroughly:
1. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm3_physarum_es/physarum_es.py
2. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm3_physarum_es/test_arm3_physarum_es.py
3. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm3_physarum_es/ARM3_VERDICT.json
4. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm3_physarum_es/ARM3_REPORT.md
5. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm3_physarum_es/ARM3_RESULTS.json

Audit checklist (report PASS/FAIL per item with exact file:line citations):
1. Exact-Q Conductance-Normalization Oracle: Does the exact-Q oracle use strictly `fractions.Fraction`/`int` (zero float contamination), verifying exact trace preservation (`sum D_i == d`), strict positivity (`D_i > 0`), Lyapunov concentration, and R5 inversion?
2. Strictly Matched Query Budget & Fairness: Does `BudgetedObjective` rigorously count EVERY forward evaluation across `B0_isotropic_es`, `B1_iso_adam_es`, `M_physarum_es`, and `R5_inverted` (including any candidate-evaluation / back-pressure checks — ZERO hidden extra forward passes!)? Identical 5 seeds `{42,137,2026,777,999}` and zero test-set leakage on Benchmark B (`M6` LoRA-4)?
3. R5 Falsification Controls: Are `R5_inverted_conductance` and `R5_noise_objective` domain-valid runs through the real optimizer loop (no synthetic self-throws)?
4. Programmatic Verdict & Numerical Fidelity: Are all 6 kill gates in `ARM3_VERDICT.json` derived programmatically from measured metrics (zero hardcoded `True`/`PASS` attestations)? Do every number, speedup percentage, and table cell in `ARM3_REPORT.md` match `ARM3_RESULTS.json` & `ARM3_VERDICT.json`?
5. Epistemic Honesty: Is the scope (`N0`) and the Benchmark B sample-limited (`N/d=3.1`) attribution between acoustic back-pressure/momentum vs cross-step conductance disclosed honestly?

End with:
- `DEFECTS:` numbered list tagged `[P0]`, `[P1]`, or `[P2]` with exact file:line, OR `DEFECTS: NONE`
- `OVERALL VERDICT:` one of `PASS`, `CONDITIONAL`, or `FAIL`.
Keep the final audit concise and direct.
