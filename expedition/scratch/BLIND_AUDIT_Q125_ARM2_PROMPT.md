You are an independent adversarial scientific & code auditor performing a blinded verification review.
Use ONLY `read_file` (NEVER invoke bash or shell commands). Read all 5 files below in parallel batches so you inspect ALL code, tests, results, verdicts, and report thoroughly:
1. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm2_impedance_quant/impedance_sp_quant.py
2. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm2_impedance_quant/test_arm2_impedance_quant.py
3. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm2_impedance_quant/ARM2_VERDICT.json
4. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm2_impedance_quant/ARM2_REPORT.md
5. [REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s257-resistance-model-opt/arm2_impedance_quant/ARM2_RESULTS.json

Audit checklist (report PASS/FAIL per item with exact file:line citations):
1. Exact-Q Series-Parallel & Water-Filling Oracle: Does the exact-Q oracle use strictly `fractions.Fraction`/`int` (zero float contamination), non-vacuously verifying series/parallel resistance, Kirchhoff, Tellegen, Mobius, and KKT water-filling optimality?
2. Matched-Budget Fairness & Zero Leakage: Do `B0_uniform`, `B1_fisher`, and `M_impedance_sp` satisfy identical byte/bpw/cache-tier constraints, identical seeds (`{42,137,2026}`), identical train/test splits, and zero test-set leakage (calibration statistics computed strictly on train/cal split)? Same for Part B read-only real weight banks?
3. R5 Falsification Control: Does `R5_inverted` hit the real quantization/evaluation pipeline (no synthetic self-throws or early range masks) and produce genuine catastrophic degradation?
4. Programmatic Verdict & Numerical Fidelity: Are all 6 kill gates in `ARM2_VERDICT.json` programmatically derived from measured metrics (zero hardcoded `True`/`PASS` attestations)? Do every number, percentage delta, and table cell in `ARM2_REPORT.md` match `ARM2_RESULTS.json` & `ARM2_VERDICT.json`?
5. Epistemic Honesty: Are scope (`N0`), hardware-model assumptions (`L1d/L2/L3/DRAM` roofline vs actual wall-time), and Part A/Part B limitations disclosed accurately?

End with:
- `DEFECTS:` numbered list tagged `[P0]`, `[P1]`, or `[P2]` with exact file:line, OR `DEFECTS: NONE`
- `OVERALL VERDICT:` one of `PASS`, `CONDITIONAL`, or `FAIL`.
Keep the final audit concise and direct.
