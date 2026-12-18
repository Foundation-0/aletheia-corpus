ALETHEIA-SCOPE: pure-math

# Blinded V2 Pure-Mathematics Referee Audit: Erdős #311 Record Upgrade (`< 0.81272134509199892`), 6-Form Dual Barrier & #317 Neighbor Unlock

## Role & Mandate
You are an adversarial, strictly blinded pure-mathematics referee auditing a follow-up upgrade to a previously audited Erdős #311 study (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/`).

## Target Files to Inspect
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/REPORT.md` completely, along with its scripts (`oracle_a.py`, `oracle_b.py`), certificates, and 49 new Lean 4.33.1 theorems (`Transfer`, `Peel`, `Dual311`, `Frequent`).

## Adversarial Referee Checklist
1. **Upgraded Record `< 0.81272134509199892` (655-record product):**
   - Check that the 655-record product obeys every constraint of the exact #311 definition (nonzero $|1-\sum 1/n|$, disjoint blocks, valid prime/denominator scaling, natural $\log$, no rounding drift in exact rational arithmetic).
   - Independently check the final rational upper bound vs `0.81272134509199892` (and verify strict decrease over `0.81272439812448` and `2612.01445` v2 `0.812742981`).
2. **Six-Form Architectural Dual Barrier (`0.8127213450919989`):**
   - Check the LP/dual proof that the six-form product method cannot drop below `0.8127213450919989`: is the dual certificate exact, feasible, and free of hidden assumptions?
3. **Neighbor Unlocks (`#317` upper density $\le 6\alpha$ for $0\le\alpha<1/8$, and `#311` lower density $\ge 3/5$ at $\delta > \exp(-0.9n)$):**
   - Check EVERY step of both proofs against the exact live statements of Erdős #317 (`erdosproblems.com/317`) and #311 (`erdosproblems.com/311`)! Watch carefully for off-by-one, sign, log-base, or edge-case errors!
4. **Lean 4 & Oracle Audit:**
   - Verify on a temp copy in `/tmp/audit_peel311` (clean up after!) that `oracle_a.py` / `oracle_b.py` pass `3/3` R4 parity (`0` floats, `0` bare `assert`s), and the 49 Lean theorems compile with `0 sorry`, standard axioms only, `leanchecker --fresh` RC=0, and non-vacuous statements.

## Deliverable
Write a structured referee report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_peel_311_report.md` and a compact <=20-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v2_audit_peel_311_receipt.txt` with exact fields:
`TARGET=#311_PEEL`, `VERDICT` (`PASS` / `CONDITIONAL_PASS` / `FAIL`), `NEW_RECORD_STATUS`, `SIX_FORM_BARRIER_STATUS`, `ERDOS_317_UNLOCK_STATUS`, `FREQUENT_3_5_STATUS`, `ORACLE_LEAN_STATUS`, `CRITICAL_GAPS_COUNT`, `MINOR_GAPS_COUNT`, `KEY_FINDINGS`.
