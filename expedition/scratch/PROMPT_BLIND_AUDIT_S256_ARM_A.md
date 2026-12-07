# Independent Blinded Formal-Verification Audit (Read-Only)

You are an independent adversarial auditor. Use ONLY parallel `read_file` calls (NO shell commands).
Read ALL five files in `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/`:
1. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/S256Resistance.lean`
2. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/VerifyAxioms.lean`
3. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/test_arm_a_lean.py`
4. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/ARM_A_VERDICT.json`
5. `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_a_lean/ARM_A_REPORT.md`

## Adversarial Checklist (Check Every Line!)
1. **Formal Soundness & Anti-Vacuity (`S256Resistance.lean`):**
   - Are `PosRat`, `PosRat.le`, `PosRat.lt`, `PosRat.eq`, `series`, `parallel`, `RTree`, `effRes`, `treeLe`, and strict-drop / back-pressure relations mathematically faithful and non-vacuous?
   - Check for ANY hidden `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `Float`, `Mathlib`, comment-hiding tricks, or tautological theorem statements (`x = x`, impossible hypotheses, uninhabited types).
   - Verify whether `effRes_mono`, `parallel_lt_left/right`, `series_gt_left/right`, `parallel_assoc`, and strict back-pressure / erosion descent theorems genuinely prove the stated mathematical properties on arbitrary finite AND-OR trees.
2. **Axiom Audit Integrity (`VerifyAxioms.lean`):**
   - Does `VerifyAxioms.lean` print axioms for ALL major theorems in `S256Resistance.lean` without skipping any, and without extra imports or `set_option` bypasses?
3. **Test Suite & R5 Negative Control (`test_arm_a_lean.py`):**
   - Are there ANY bare `assert`s, tautological checks, or weak/bypassable R5 negative controls?
   - Does the Python `fractions.Fraction` oracle genuinely check `effRes` independently against Lean `#eval` on non-trivial random trees?
   - Does the R5 negative control genuinely test that a broken theorem (`series a b <= a`) fails typechecking for the right mathematical reason (not a syntax error or missing import)?
4. **Consistency & Law-4 Attribution (`ARM_A_VERDICT.json` & `ARM_A_REPORT.md`):**
   - Do theorem counts, axiom claims, file hashes/names, and scope claims match the code verbatim?
   - Are there any raw user home paths, secrets, or overstated novelty claims?

## Required Output Format (Concise)
- `AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- 1-line status for each of the 4 checklist areas
- `DEFECTS:` numbered list with exact `file:line` and severity (`P0` blocking / `P1` material / `P2` minor), or `DEFECTS: NONE`.
