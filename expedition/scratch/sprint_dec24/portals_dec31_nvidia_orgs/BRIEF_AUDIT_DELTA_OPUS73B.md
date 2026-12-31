# Blinded Focused Delta Audit: Spin(3) Irreps, Chirality Invariants, and F2 Homology

You are an independent, adversarial mathematical and verification auditor conducting a **blinded focused delta audit** on a repaired exact-arithmetic pure-mathematics study located in the current working directory (a read-only snapshot).

## Audit Scope & Blindness Discipline
- Treat every file in the current working directory as an untrusted submission. Do not assume any claim holds without re-verifying it independently.
- Do NOT write any files inside the current working directory (it is read-only). Write your complete verdict report strictly to `../spin3_homology_delta_audit_verdict.md`.
- Keep all computations CPU-only with `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` (zero `__pycache__` or `.pyc` files anywhere).

## Focused Delta Verification Checklist (7 Prior Findings to Verify Closed + Regression Sweep)
A prior full audit confirmed all 15 theorems mathematically, returning zero P0 blockers, 2 P1 findings, and 5 P2 findings. Verify whether EVERY ONE of the 7 items is genuinely closed with zero regressions:

1. **P1-1 (Private/internal lexical allowlists & receipt scan):**
   - Inspect `run_r4.py` and all other `.py` files (including AST string-constant folding / concatenated strings) to verify zero private/project/vendor word lists remain, only generic format checks remain, and `R4_RECEIPT.json` is included in the cleanliness scan.
2. **P1-2 (Prose-to-computation binding & genuine search integrity):**
   - Inspect `verify_spin3_homology.py`, `mutate_spin3_homology.py`, `run_r4.py`, `MANUSCRIPT.md`, and `STUDY_REPORT.md`.
   - Confirm that Theorems 1–15 statements, the full theorem summary table, and key formula lines in both documents are cryptographically/templatedly bound to computed values (bounds `7` and `9`, `4` points, `4l(2l+1)`, cycle weight `1`, cocycle weights `2,3,4`, `12` points, `U - 3P` vs `U - 4P`, `2F+1`), and remaining prose is digest-pinned.
   - Verify the odd-degree search inspects every odd degree (storing empty degrees `1,3,5` and `1,3,5,7` in the certificate) and cannot be fooled by a pre-filter or self-comparison.
   - Independently replay `python3 -I -B run_r4.py --check --jobs 2` and `sha256sum -c SHA256SUMS.txt` and verify:
     - exact pinned counts (`41` checks, `52,968` cases, `160` facts),
     - `190/190` perturbations rejected (`0` survivors/bad_anchor/exception/misattributed),
     - `13/13` on-disk fresh writes of false bundles refused (inspect what those 13 false-bundle tests actually do — confirm they genuinely execute fresh `--write` refusal and are not tautological!).
3. **P2-1 (General combinatorial proof of Theorem 13 `T = 2F + 1` & disc topology test):**
   - Read the general proof of Theorem 13 in `MANUSCRIPT.md` for every properly 3-colored triangulated disc with triangular boundary. Check for any hidden edge case, boundary-orientation gap, or invalid induction/dual-graph step!
   - Inspect the direct disc topology test for `d = 3, 5, 7` and its negative controls (including the disc + disconnected torus decoy).
4. **P2-2 (Exact theorem statement precision):**
   - Verify Theorem 6 (homogeneous of odd degree), Theorem 7 (triple contractions), Theorem 10 (fixed origin in (a), free-algebra dimensions, existence vs detection with verified achiral 3-point example), and Theorem 12 (unique type of certificate, possibly several witnesses).
5. **P2-3 (Prior-art attribution & exact `U - 3P` vs `U - 4P` literature correction):**
   - Check attribution to Harris–Kamien–Lubensky (`cond-mat/9901174` eqs. 8, 10–18, 25) and novelty tags (`N0` for known mechanisms vs `N1_prov` for the ladder, normalizations, and corrected factor).
   - Independently compute (zero shared code with the study!) the exact `p = 2` quartic invariant on the `(1,2,3)` and `(1,2,4)` clouds to confirm `U - 3P` gives `-49` and `21` whereas `U - 4P` gives `-98` and `-63` and no nonzero constant rescales `U - 4P` to match both clouds!
6. **P2-4 (R4 failure hygiene & atomic seal staging):**
   - Inspect `mutate_spin3_homology.py` (`BASELINE_FAIL` before tracing) and `run_r4.py` (mode diagnostics, parsed comparison, atomic staging of seals only after full pass, `R4_FAILURE.json` without touching seals on failure).
7. **P2-5 (Elementary proof & convention fixes):**
   - Verify the polynomial-identity proof of the signed derivative of the angle (slopes `2` and `-2`), Pade denominator monotonicity on `[0, 3/4]` (least values `2/5` and `3/14`), canonical vs raw-byte attribution, "seven rational rotations" denominators `1,25,25,49,81,81,25`, and `X` convention + finite scope of `(d+1)/2`.

## Required Output Format (`../spin3_homology_delta_audit_verdict.md`)
Start line 1 strictly with ONE of:
- `VERDICT: PASS | P0:0 | P1:0 | P2:<N>`
- `VERDICT: PASS_WITH_FIXES | P0:0 | P1:<M> | P2:<N>`
- `VERDICT: BLOCK | P0:<K> | P1:<M> | P2:<N>`

Then include:
1. Item-by-item closure table (`P1-1`, `P1-2`, `P2-1`..`P2-5`: `CLOSED` / `PARTIAL` / `OPEN` + exact file:line evidence).
2. Independent replay receipt (`sha256sum -c`, `run_r4.py --check --jobs 2`, exact counts, `U - 3P` vs `U - 4P` independent zero-shared-code recomputation).
3. Any new regressions or residual P0/P1/P2 findings (if zero, explicitly state `None`).
