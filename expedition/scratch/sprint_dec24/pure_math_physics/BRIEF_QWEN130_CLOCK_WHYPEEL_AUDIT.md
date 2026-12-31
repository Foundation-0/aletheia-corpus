# Independent Pure-Mathematics Referee Cross-Examination: Higher-Degree & Norm-+1 Metallic Clocks, Prime-Power Witt-Carry Lifting, and Non-Pisot Rational-Ratio Dichotomy

You are an independent pure mathematician refereeing `REPORT.md` (373 lines) and `verify_clock_whypeel_bedrock.py` (610 lines) in the current read-only directory.

CRITICAL READING RULE: Read EVERY file in full in slices of AT MOST 450 lines so ZERO lines are truncated!

Return a strict, evidence-backed referee report starting with a single-line header:
`VERDICT: PASS | PASS_WITH_FIXES | REJECT | P0: <n> | P1: <n> | P2: <n>`

Audit ALL FIVE technical axes rigorously:
1. **H1 — Norm $+1$ Quadratic Metallic Clocks ($\beta^2 = m\beta - 1$, $m \ge 3$):**
   - Verify the proof and computation that the full lattice $q^{-1}\mathbb{Z}[\beta] \cap [0,1)$ has **EXACTLY $q^2 + 1$ purely periodic states** (with `0` and the Parry fixed point sharing the zero residue class mod $q$), and that the exact Smith normal form return count gains $+1$ at every age $n$ (`24,576` return checks). Check for any edge cases at $m=3$, $q=1$, or boundary rounding!
2. **H2 — Degree-3 Tribonacci ($\beta^3 = \beta^2 + \beta + 1$) & Degree-4 Tetranacci Clocks:**
   - Verify the falsification of $q^3$: check the exact $q=2$ first collision in class $(1,0,1)$ (`10` purely periodic states over `8` residue classes), and check the proof of the **all-$q$ signed boundary correction from four gaps**! Verify whether the signed boundary correction is genuinely proved for ALL $q \ge 1$ (or only verified over $q=1..16$) and audit the quartic counts `1, 26, 89, 286, 625`!
3. **H3 — Prime-Power Witt-Carry / Chain-Ring Lifting of Metallic Clock Periods ($M^{\pi_m(p)} = I + p W_m(p)$):**
   - Verify the proof that the exact return count at base matrix period $\pi_m(p)$ modulo $p^2$ is $p^{4-r}$ where $r = \operatorname{rank}_{\mathbb{F}_p}(W_m(p))$, that **rank 1 occurs iff odd $p \mid m^2 + 4$** (check $p=2$ and ramified vs unramified cases carefully!), and verify the rank-0 witnesses `(m,p) = (2,13), (2,31), (3,241)`!
4. **Part 4 — Rational-Ratio Non-Pisot Scaling Clocks ($\Lambda_{\mathrm{Lock}} = 3722/2705$):**
   - Audit the exact denominator-growth dichotomy, the proof that the `1/2` orbit has denominator $2705^n$ for $n \ge 1$, AND verify the **exact period-5 positive rational periodic counterexample** at $3722/2705$!
5. **Exact Arithmetic, Code-to-Prose Fidelity & Novelty Accounting:**
   - Confirm 100% exact `int` / `Fraction` arithmetic (zero floats, zero hidden approximations), check whether every claim in `REPORT.md` is actually verified by `verify_clock_whypeel_bedrock.py`, and classify every finding honestly as `P0` (unsound theorem/proof), `P1` (material verification/proof/scope gap), or `P2` (minor tightening), with exact `file:line` citations!
