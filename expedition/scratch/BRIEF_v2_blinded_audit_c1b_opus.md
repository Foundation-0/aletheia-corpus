# Blinded Pure-Mathematics Referee Audit (ALETHEIA-SCOPE: pure-math)

You are an independent, adversarial pure-mathematics referee auditing a proposed improvement to **both bounds** on the Erdős minimum overlap constant $C_{1b}$ (Erdős Problem #36):
- Proposed lower bound: $C_{1b} > 0.380683413$
- Proposed upper bound: $C_{1b} < 0.380854886788634912$

## Audit Target (Read-Only)
Inspect ONLY the files under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/teorth_c1b_audit/repo/teorth_c1b/` (especially `lower/` and `upper/` proof documents, READMEs, and verifier source code).

## Critical Mathematical Audit Focus
1. **Lower-Bound Analytic Lemma (HIGHEST PRIORITY):**
   - Audit the new **cubic interpolation + Bernstein basis** quadrature bound for $\int (h(x))_+ \, dx$ on each cell.
   - Verify EVERY constant in the 4th-order cubic interpolation error bound (Peano kernel / divided-difference / $f^{(4)}$ bound on a 4-point stencil, boundary cells vs interior cells, grid spacing $h$, trigonometric derivative bounds for Fourier modes $k \in \{2,3,4,5,6\}$, and whether taking positive parts of Bernstein coefficients truly gives a valid upper bound on $\int_0^1 (P_3(t))_+ \, dt$ plus the uniform remainder!).
   - Verify the **sign conventions**, **Fourier reduction continuity/compactness**, **charged cellwise odd-part lift at $0.380685$**, **common budget $77/10^6$**, **rational Taylor/rotation error accumulation**, and **box-cover soundness** (no boundary/closure gaps between the 62,882 leaves and the full feasible domain).
2. **Upper-Bound Exact Construction & Continuous Extension:**
   - Verify that $0 \le H_i \le D = 2^{53}$, exact unit mass $2\sum_i H_i = ND$ on $N = 7{,}012{,}352$ cells, piecewise-affine overlap between consecutive grid shifts $x = 2k/N$, and whether the shift-index convention $H_i(D - H_{i+k})$ vs $H_i(D - H_{i-k})$ and boundary padding outside $[-1,1]$ are 100% consistent with the continuous definition of $C_{1b}$.
3. **Code vs Proof Correspondence:**
   - Check whether the exact verifier code actually enforces every mathematical hypothesis stated in the proof (check for off-by-one indexing, boundary stencil overhang, missing factor of $1/2$ or $1/4$, or float leakage).

## Output (Read-Only Mode)
Output your concise, ruthless referee report (<=120 lines) directly in your final response, ending with exact tags:
- `VERDICT_C1B_LOWER: PASS | PASS_WITH_MINOR_FIX | FAIL`
- `VERDICT_C1B_UPPER: PASS | PASS_WITH_MINOR_FIX | FAIL`
- `CRITICAL_GAPS_COUNT: <int>`
- `MINOR_FIXES_COUNT: <int>`
- Explicit numbered list of any critical gaps or minor fixes with exact `file:line` references.
