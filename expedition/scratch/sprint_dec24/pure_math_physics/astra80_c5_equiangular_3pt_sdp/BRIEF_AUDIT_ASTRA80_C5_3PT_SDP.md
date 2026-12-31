# Blinded Independent Mathematical & Verification Audit: Equiangular Lines at Cosine 1/7 (Three-Point SDP Optimum and Local Parity Bound)

You are performing a **blinded, read-only, adversarial mathematical and code audit** of the snapshot directory you are invoked in (`REPORT.md`, `verify_c5_3pt_sdp.py`, `mutate_c5_3pt_sdp.py`, `run_r4.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`).

## Rules & Constraints
1. **Strict Read-Only Snapshot:** Do NOT edit any file inside the snapshot directory (it is `chmod a-w`). Do NOT create `__pycache__` (`PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`). Use `/tmp` only if you need ephemeral scratch scripts, and delete them before exit.
2. **Exact Deliverable Path:** Write your complete verdict report to the exact file path specified as `--expect`:
   `$HOME/.cache/aletheia-snaps/equiangular_c5_3pt_sdp_audit_verdict.md`
   (Expand `$HOME` to the actual home directory in the environment, or write directly to the exact `--expect` path.)
3. **Top-Line Verdict Format (Mandatory):** Line 1 of your verdict file MUST be:
   `VERDICT: PASS | P0:0 | P1:0 | P2:<n>`
   or `VERDICT: PASS_WITH_FIXES | P0:<n> | P1:<n> | P2:<n>`
   or `VERDICT: FAIL | P0:<n> | P1:<n> | P2:<n>`
   followed immediately by a concise summary table of findings (severity `P0`/`P1`/`P2`, location `file:line`, mathematical or code defect, and concrete repair).

## Audit Scope (Adversarial Tomography)
Verify EVERY mathematical theorem, proof step, algebraic identity, rational witness, edge case, novelty claim, and code invariant independently from first principles — do NOT rubber-stamp the report or trust the bundled verifier blindly:

1. **Theorem 1 (All-Degree Two-Point & Three-Point SDP Optimum):**
   - Check the spherical 3-point Bachoc-Vallentin SDP formulation (`H_k`, `A_j`, cardinality block, indicator matrices, antipodal vs free vs representative variants) and the finite one-anchor switching reduction (`U_+`, `U_-`, projected inner products `r_+ = 1/(a+1)`, `r_- = -1/(a-1)`).
   - Independently verify the primal feasibility of the explicit simultaneous rational witness at optimum `R = (a^2 - 1) d / (a^2 - d)` (and at integer floor `floor(R)`) for ALL harmonic degrees `k >= 0`, all real `a >= 5`, and integer `a <= d <= a^2 - 2` (in particular `a = 7`, `14 <= d <= 40`).
   - Check for ANY hidden division by zero, negative mass, violated PSD block, radial truncation loophole, or unproved boundary case (`d = a`, `d = a^2 - 2`, `k = 0, 1, 2`, etc.).
   - Check the dual optimality proof (two-point LP / relative bound matching primal value) and the claim that all 16 separated dimensions in `14 <= d <= 40` have integer floor strictly exceeding the proved discrete upper bounds.

2. **Theorem 2 & Infinite Separation Family:**
   - Check the finite sign-graph / two-graph witnesses and the infinite parity separation claim: for every odd integer `a >= 5`, with `h_2 = 2^{v_2(a^2 - 1)}` and `d = a^2 - h_2`, does parity strictly beat the all-degree 3-point SDP optimum? Verify the 2-adic arithmetic and every edge case (especially small `a = 5, 7, 9, 11, ...` and whether `a <= d <= a^2 - 2` always holds!).

3. **Theorem 3 (Main Provisional Novelty Claim: `N_{1/7}(30) <= 74`):**
   - Perform a **line-by-line, zero-mercy proof check** of the exclusion of `n = 75` equiangular lines at cosine `1/7` in `R^30`!
   - Verify EVERY step:
     (a) Completeness of the Seidel eigenvalue / characteristic polynomial enumeration (are the 32 candidate spectra genuinely exhaustive for `n = 75`, `d = 30`, `alpha = 1/7`, `S + 7 I >= 0`, `rank(S + 7 I) <= 30`, `tr(S) = 0`, `tr(S^2) = 75 * 74 = 5550`, integrality / algebraic conjugate pairing / parity constraints)? Could ANY non-integral or higher-degree algebraic eigenvalue spectrum escape the enumeration?
     (b) Exact validity of the vertex-subset cubic-diagonal Seidel matrix argument (`S^3` diagonal mod congruence, partitioning vertices into `W` and complement, Rayleigh / trace / PSD inequalities, exact rational arithmetic on every case including `k = 0` and `k = 1`, minimum values `630` and `318/5`, and every inequality direction and sign!).
     (c) Verify the comparison-manuscript bounds (`d = 29, 31, 32, 36, 38, 40`, and specifically whether the source correction on `d = 32` (`89` certified, `88` open, feasible moments at `90`) is accurate).

4. **Independent Code, R4 & Mutation Audit:**
   - Run from the snapshot directory with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`:
     - `sha256sum -c SHA256SUMS.txt`
     - `python3 -I -B run_r4.py --check` (or direct 3-mode verification of `verify_c5_3pt_sdp.py` and `mutate_c5_3pt_sdp.py` across `-I -B`, `-I -O -B`, `-I -B -W error`)
   - Inspect `verify_c5_3pt_sdp.py` and `mutate_c5_3pt_sdp.py` for:
     - Zero bare `assert` statements (must survive `-O` identically).
     - Exact rational arithmetic (`Fraction` / `int` only, zero float smuggling in proofs).
     - Zero tautological checks, vacuous loops, hardcoded magic skips, or weak/cosmetic mutants.
   - Write an independent small scratch script (in `/tmp`, delete before exit) to spot-check Theorem 1 (e.g., `a = 5, 7, 9`), Theorem 2 (2-adic infinite separation), and Theorem 3 (`n = 75, d = 30` spectrum enumeration + cubic-diagonal PSD bounds) from scratch without importing `verify_c5_3pt_sdp.py`.

5. **Novelty & Scope Honesty Audit (`N0`/`N1`/`N2_provisional`):**
   - Verify whether `REPORT.md` honestly restricts claims to fixed angle `N_{1/7}(d)` (not unrestricted `N(d)`), properly credits prior work (`N0`), separates exact certificates (`N1`), and accurately scopes `N_{1/7}(30) <= 74` as `N2_provisional` without overclaiming optimality at `74`.
   - Flag any prose/citation/formatting/hygiene issues as `P2` (or `P1`/`P0` if mathematically wrong).
