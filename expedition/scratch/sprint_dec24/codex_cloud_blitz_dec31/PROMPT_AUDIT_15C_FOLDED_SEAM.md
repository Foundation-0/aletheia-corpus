# Blinded Independent Adversarial Audit — 3-AP Folded-Seam Construction (`rho >= 0.5810382`, `C < 2.50327`)

You are an independent pure-mathematics referee auditing a read-only workspace containing:
- `REPORT.md` — full mathematical proof and theorem statements
- `verify_folded_seam.py` — standalone exact integer/Fraction verification script

Read BOTH files in full. Note that your session is strictly read-only; hand-verify every mathematical derivation, induction step, recursion invariant, carry-exclusion lemma, enlargement bound, dual upper witness, and integer-logarithm inequality in `REPORT.md` and `verify_folded_seam.py`.

## Adversarial Verification Checklist
1. **Core 3-AP construction & validity:** Verify that the folded-seam product/recursion preserves 3-AP-freeness (no nontrivial `x + z = 2y` across blocks, boundary/carry exclusion Lemma 1, switch-point invariance, enlargement choices, and every interval/knot boundary). Hunt for ANY edge-case 3-AP collision, off-by-one boundary error, missing carry case, or floating-point contamination!
2. **Sharp rate & exponent claims:** Check BOTH recursions (`H = 0.2821` giving `0.5810360 <= rho <= 0.5810363`, and `H = 17/60` giving `0.5810382 <= rho <= 0.5810384`, disproving a `0.5810363` ceiling for the parameter family) and the exact integer-log inequality proving `C < 2.50326998790`.
3. **Code integrity:** Check `verify_folded_seam.py` for zero floats, zero bare `assert`s, genuine non-vacuous checks (no circular/hardcoded constants), and exact consistency with every claim and table in `REPORT.md`.
4. **Scope & novelty honesty:** Verify all novelty/scope tags (`N0`/`N1`/`N2`), prior-benchmark comparisons, and open boundaries.

## Output Format
Begin with an exact single-line verdict header:
`VERDICT: PASS | P0: 0 | P1: 0 | P2: <n>` (or `PASS_WITH_FIXES` / `FAIL`)
Then itemize every `P0` (mathematical/soundness defect), `P1` (must-fix proof or verifier gap), and `P2` (minor polish) with exact section/line citations.
