# Blinded Pure-Mathematics Referee Audit (ALETHEIA-SCOPE: pure-math)

You are an independent, adversarial pure-mathematics referee auditing a proposed upper bound improvement on the Erdős minimum modulus of distinct covering systems ($C_{90a}$):
- Proposed upper bound: **$C_{90a} \le 13081$** (improving from $13098$ by 17).

## Audit Target (Read-Only)
Inspect ONLY the files under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/teorth_c90a_audit/repo/teorth_c90a/` (including `PROOF.md`, `README.md`, and all Python/C verification scripts).

## Critical Mathematical Audit Focus
1. **Cubic Change of Measure & Doubling Inequality (HIGHEST PRIORITY):**
   - Audit the claimed inequality $\sum_{j \ge 0} \phi(2^j z) \le \max_{t \ge 1} \left( \frac{9}{t^2} - \frac{54}{7 t^3} \right) = \frac{49}{27}$ for $\phi(t) = \frac{27(t-1)_+}{4 t^3}$ (verify the geometric sum, supremum, and whether prime coordinates in $1000 < q \le 10^7$ genuinely remain independent under the cubic distortion measure, and whether the $< 0.219$ tail multiplier is rigorously proved without hidden independence/convexity bugs!).
2. **Eighteen New Moduli (`13082..13099`) Extension:**
   - Verify EVERY one of the 18 new moduli (`13090` 31-smooth + 17 moduli with distinct largest prime factors!), checking that no prime factor or proper-divisor interaction was missed, that the second-moment bound on continuation-value change is sound, and that the total cost $< 0.000335173962$ is rigorous.
3. **31-Smooth Divisor Pairing on $(10^{10}, 10^{13}]$:**
   - Verify the exact pairing argument on the `3,745,563` additional 31-smooth integers in $(10^{10}, 10^{13}]$ saving $0.000088465440$ (no double counting, valid outward rounding, compatible with the cubic-tail argument so no saving is counted twice!).
4. **Final Sum & Code-to-Proof Correspondence:**
   - Verify $0.999885171263 - 0.781 \cdot 0.000173715890 - 0.000088465440 + 0.000335173962 = 0.99999620767491 < 1$, verify directed rounding direction on EVERY term, and verify the exact Python checkers actually enforce every inequality proved in `PROOF.md` with zero floats in core arithmetic.

## Output (Read-Only Mode)
Output your concise, ruthless referee report (<=120 lines) directly in your final response, ending with exact tags:
- `VERDICT_C90A: PASS | PASS_WITH_MINOR_FIX | FAIL`
- `CRITICAL_GAPS_COUNT: <int>`
- `MINOR_FIXES_COUNT: <int>`
- Explicit numbered list of any critical gaps or minor fixes with exact `file:line` references.
