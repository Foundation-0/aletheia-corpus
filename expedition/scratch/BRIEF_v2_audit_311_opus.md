ALETHEIA-SCOPE: pure-math

# Blinded V2 Pure-Mathematics Referee Audit: Erdős Problem #311 (`liminf < 0.81272439812448`)

## Role & Mandate
You are an adversarial, strictly blinded pure-mathematics referee auditing a proposed record improvement and structural converse on **Erdős Problem #311**:
1. $\liminf_{N\to\infty} \frac{-\log \delta(N)}{N} < 0.81272439812448$ (via a degree-376 product on 15 records, claimed to improve the Dec 2026 fifteen-factor bound in `isitsolved.com/journal/2612.01445`),
2. $-\log \delta(N) \ge (1 - o(1)) N / b(N)$, where $b(N)$ is the first height with at least $N$ distinct reciprocal subset sums,
3. Companion exact-integer oracles and 23 Lean 4 theorems (`0 sorry`, `leanchecker --fresh` RC=0).

## Target Files to Inspect
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_311_astra/REPORT.md`, `PRIOR.md`, and all verification scripts and Lean files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_311_astra/`.

## Adversarial Referee Checklist
1. **Exact Problem Statement Match:** Does the definition of $\delta(N)$ in `REPORT.md` and the Lean files match `erdosproblems.com/311` verbatim (strictly nonzero $|1 - \sum_{n\in A} 1/n| > 0$, subsets $A \subseteq \{1,\dots,N\}$, natural logarithm $\log$ vs $\log_2$)?
2. **Soundness of the Upper Bound `< 0.81272439812448`:**
   - Verify the asymptotic reduction from the finite degree-376 product on 15 records to $\liminf_{N\to\infty} (-\log\delta(N))/N < 0.81272439812448$ step by step!
   - Check prime-number-theorem / $\mathrm{lcm}$ scaling, disjointness of denominator blocks, non-vanishing ($1 - \sum 1/n \ne 0$), and whether the numerical constant `0.81272439812448` is rigorously upper-bounded without floating-point rounding drift!
   - Check the comparison against `isitsolved.com/journal/2612.01445` (is the prior bound really strictly larger under the exact same definition and log base?).
3. **Soundness of the Converse $-\log\delta(N) \ge (1 - o(1)) N / b(N)$:** Check every step for hidden assumptions or off-by-one / pigeonhole errors.
4. **Lean 4 & Oracle Audit:** Check that the 23 Lean theorems have `0 sorry`, standard axioms only, and non-vacuous hypotheses matching the finite record certificates.

## Deliverable
Write a structured referee report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_311_report.md` and a compact <=20-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_311_receipt.txt` with exact fields:
`TARGET=#311`, `VERDICT` (`PASS` / `CONDITIONAL_PASS` / `FAIL`), `RECORD_BOUND_STATUS`, `PRIOR_COMPARISON_VERIFIED`, `CONVERSE_BOUND_STATUS`, `ORACLE_LEAN_STATUS`, `CRITICAL_GAPS_COUNT`, `MINOR_GAPS_COUNT`, `KEY_FINDINGS`.
