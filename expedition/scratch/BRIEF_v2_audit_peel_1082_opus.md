ALETHEIA-SCOPE: pure-math

# Blinded V2 Pure-Mathematics Referee Audit: Erdős #1082 Unconditional Bound `D(P) > 79n/234`

## Role & Mandate
You are an adversarial, strictly blinded pure-mathematics referee auditing a proposed **unconditional, self-contained** proof of:
$$D(P) > \frac{79}{234}\, n \approx 0.3376068\, n$$
for every set $P$ of $n \ge 4$ points in $\mathbb{R}^2$ with no three collinear (Erdős Problem #1082), along with:
- Exact scalar-architecture ceiling $36/107$ (dual witness $n=107, k=36$) and affine-inequality bound $> 106/315$,
- Fixes to 4 prior minor referee gaps (`G1` hyperbola $n=8$, `G2` Bhowmick HAL & `arXiv:2611.25148` comparison, `G3` two-circle Section 5 torsion descent, `G4` portable relative Lean paths),
- Companion exact-rational/integer oracles and Lean 4.36.0 (`Init`-only) certificates.

## Target Files to Inspect
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_1082_astra/REPORT.md` completely, plus every companion proof file, oracle (`rational.py`, `integer.py`), and Lean file in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_1082_astra/`.

## Adversarial Referee Checklist (Try Hard to Break Every Step!)
1. **Unconditional Successive-Deletion Proof of $D(P) > \frac{79}{234} n$:**
   - Check EVERY single geometric, combinatorial, and algebraic step by hand!
   - Does it truly require ZERO unrefereed preprints (purely elementary hull, rounding, and successive-deletion arguments)?
   - Watch ruthlessly for hidden pitfalls in successive deletion:
     * When deleting a point (or convex-hull / radial / high-degree vertex), does "no three collinear" stay preserved, does the base case ($n = 4, 5, \dots$ and transition thresholds) hold strictly without off-by-one errors, and does the count of **new** distances lost/preserved avoid double-counting or sign errors?
     * Check every case split, floor/ceiling rounding step, and finite verification table independently with your own exact-fraction script!
2. **Exact Ceiling $36/107$ & Affine Inequality $> 106/315$:**
   - Verify the dual witness $(n=107, k=36)$ satisfies all scalar inequalities `(1)-(7)` with ratio $36/107$, and verify the additional geometric/affine inequality for `106/315` has no hidden degeneracy bug!
3. **Closure of Minor Gaps `G1`–`G4`:**
   - Check the explicit $n = 8$ hyperbola proof (`G1`), the expanded two-circle Section 5 torsion descent (`G3`), the prior-art comparison (`G2`), and portable Lean paths (`G4`).
4. **Oracles & Lean 4 Audit (on a temp copy in `/tmp/audit_peel1082`, clean up after!):**
   - Run `3/3` R4 parity on `rational.py`/`integer.py` (`0` floats in exact cores, `0` bare `assert`s) and rebuild/check Lean (`0 sorry`, standard axioms only, `leanchecker --fresh` RC=0).

## Deliverable
Write a structured referee report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_peel_1082_report.md` and a compact <=20-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_peel_1082_receipt.txt` with exact fields:
`TARGET=#1082_PEEL`, `VERDICT` (`PASS` / `CONDITIONAL_PASS` / `FAIL`), `UNCONDITIONAL_79_234_STATUS`, `CEILING_36_107_STATUS`, `AFFINE_106_315_STATUS`, `G1_G4_FIXES_STATUS`, `ORACLE_LEAN_STATUS`, `CRITICAL_GAPS_COUNT`, `MINOR_GAPS_COUNT`, `KEY_FINDINGS`.
