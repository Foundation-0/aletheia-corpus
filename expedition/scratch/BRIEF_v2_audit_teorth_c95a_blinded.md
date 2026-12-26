ALETHEIA-SCOPE: pure-lean

# Blinded Pure-Mathematics Referee Audit — Ring-Loading Upper Bound C_95 <= 24895/19996

You are acting as a strict, adversarial, independent pure-mathematics referee auditing the manuscript and verification files located in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/teorth_c95a_audit/teorth_c95a/`.

## Scope & Mandate
Read every proof file, manuscript file, and verification script inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/teorth_c95a_audit/teorth_c95a/` carefully. Focus specifically on **trying to break the universal proof** that $C_{95} \le 24895/19996$ for every length and all real splits:
1. **The prose path / winding-grid / descent argument** (which has no formal Lean proof): check EVERY case split, boundary inequality, strict vs non-strict sign, overrun of $1/100$, junction margin, parity/winding label alignment between the two 47-edge odd cycles and the 48-label winding grid, and whether ANY adversarial real split sequence $(u_i, v_i)$ breaks an unstated assumption!
2. **Exact correspondence between the prose proof and the 6,354 Python checks + 45 SMT/Fourier–Motzkin queries:** verify that the inequalities checked by code actually cover EVERY case claimed in the manuscript with ZERO missing boundary cases, off-by-one index slips, or sign reversals!
3. **Check whether any lower-bound claim or comparison to Xu's $249/200$ (`Q=50, T=42`) misstates a hypothesis.**
4. **Honest Verdict:** End your response with exact machine-readable tags:
   - `VERDICT_C95A_UPPER: PASS | PASS_WITH_MINOR_FIX | FAIL`
   - `CRITICAL_GAPS_COUNT: <N>`
   - `MINOR_FIXES_COUNT: <N>`
   - `SUBMISSION_READINESS: READY | NEEDS_PATCH | BLOCK`
   followed by concise, exact `file:line` citations for every finding (or confirmation that every step holds line by line). Do NOT modify any files (read-only audit).
