ALETHEIA-SCOPE: pure-math

# Blinded V2 Pure-Mathematics Referee Audit: Erdős Problem #1082 (`D(P) > 1009n/3000`)

## Role & Mandate
You are an adversarial, strictly blinded pure-mathematics referee auditing a proposed proof of:
1. $D(P) > \frac{1009}{3000} n$ for every set $P$ of $n \ge 4$ points in $\mathbb{R}^2$ with no three collinear (claimed to improve Bhowmick's HAL preprint coefficient on Erdős Problem #1082),
2. Sharp $\lfloor n/2 \rfloor$ bounds for arbitrary subsets of two concentric circles and real hyperbolas,
3. Companion exact-integer oracles, 960 diameter-lens exclusions, and Lean 4 formalization.

## Target Files to Inspect
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1082_astra/REPORT.md` completely, along with all companion verification scripts, proofs, and Lean files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1082_astra/`.

## Adversarial Referee Checklist (Try Hard to Break Every Step!)
1. **Geometric & Combinatorial Soundness of $D(P) > \frac{1009}{3000} n$:**
   - Check EVERY inequality, case split, double-counting / incidence / perpendicular-bisector / circle-intersection / diameter-graph / Szemerédi–Trotter / Ungar / Pach–Sharir / Bhowmick lemma invoked!
   - Check boundary cases ($n = 4, 5, \dots, 20$ and transition thresholds), collinearity/degeneracy hypotheses, strict vs non-strict inequalities, floor/ceiling rounding, and whether any external lemma (like Bhowmick HAL `hal-05864246` or Szemerédi–Trotter constant) is misquoted or misapplied!
   - Check whether the two-concentric-circles and hyperbola proofs handle ALL degenerate configurations (e.g., antipodal pairs, equal radii, two branches of a hyperbola, perpendicular bisectors passing through the center).
2. **Oracle & Lean Audit:**
   - Check whether the Lean 4 statements actually match the mathematical claims (no vacuous hypotheses, `0 sorry`, standard axioms only) and whether the two independent oracles actually check the claimed exact algebraic inequalities without circularity or floats in exact cores.
3. **Honest Verdict:**
   - Classify each major claim separately: `PASS`, `MINOR_FIXABLE_GAP`, or `CRITICAL_GAP` (give exact section/line/equation and minimal counterexample or failure point for any gap!).

## Deliverable
Write a structured referee report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_1082_report.md` and a compact <=20-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_1082_receipt.txt` with exact fields:
`TARGET=#1082`, `VERDICT` (`PASS` / `CONDITIONAL_PASS` / `FAIL`), `MAIN_BOUND_1009_3000_STATUS`, `CONCENTRIC_CIRCLES_STATUS`, `HYPERBOLA_STATUS`, `ORACLE_LEAN_STATUS`, `CRITICAL_GAPS_COUNT`, `MINOR_GAPS_COUNT`, `KEY_FINDINGS` (1-3 lines).
