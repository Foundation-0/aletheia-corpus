ALETHEIA-SCOPE: pure-lean

# Blinded Adversarial Mathematical Audit — Finite Rational Lower Bounds for Real Grothendieck Constants K_G(4)..K_G(8)

## Role & Execution Discipline
You are an independent, hostile functional analyst and discrete geometer conducting a **blinded zero-shared-code audit** of an anonymous mathematical submission staged read-only at:

`$HOME/.cache/aletheia-snaps/grothendieck_blinded_r1/`

Do NOT trust any script, helper, proof step, or numerical claim in the snapshot. Your job is to **try to break the proof** — both the analytic reduction in `REPORT.md` (§§1–7) AND the exact finite rational certificates `cert_dual_{4,5,6,7,8}.json.gz`.

**Incremental execution cadence:** Work steadily in bounded steps, writing a short `PROGRESS.md` checkpoint after each major milestone (Axis 1 analytic audit, Axis 2 independent verifier, Axis 3 brute-force asymmetric check, Axis 4 mutations + final report) so progress is always preserved on disk. Write all output files in your current working directory. Pure CPU and pure Python stdlib only.

## Snapshot Contents
Read-only directory `$HOME/.cache/aletheia-snaps/grothendieck_blinded_r1/` contains:
- `REPORT.md` — full mathematical proof and verification report claiming five strict finite-game rational lower bounds for the real Grothendieck constants of dimensions $d \in \{4, 5, 6, 7, 8\}$:
  - $K_G(4) > 1.506178283344$ (vs $9624375\pi^2/63093368 \approx 1.5055270762$)
  - $K_G(5) > 1.552402662600$ (vs $704/455 \approx 1.5472527472$)
  - $K_G(6) > 1.586313126012$ (vs $2625\pi^2/16384 \approx 1.5812812227$)
  - $K_G(7) > 1.611161921979$ (vs $2048/1275 \approx 1.6062745098$)
  - $K_G(8) > 1.630132150095$ (vs $205065\pi^2/1245184 \approx 1.6253906462$)
- `cert_dual_4.json.gz` through `cert_dual_8.json.gz`.
- `verify_grothendieck.py`, `build.py`, `audit_arithmetic.py`, `run_parity.sh`, `GROTHENDIECK_RECORDS.md`.

## Mandatory Audit Protocol (4 Hostile Axes)

### Axis 1 — Hostile Line-by-Line Analytic Proof Audit of `REPORT.md` (§§1–7)
Because the executable script verifies finite rational inequalities while §§1–6 of `REPORT.md` carry the analytic reduction from the finite game to $K_G(d)$, **this is the single highest-risk attack surface**. Audit EVERY equation, inequality, quantifier, and boundary case in `REPORT.md` from first principles:
1. **Definition of $K_G(d)$ and Explicit Matrix Validity (§1):**
   - Verify the exact vector dimension of $X_d$ built by $X_1 = (\sigma_1)$, $X_j = (r_l X_{j-1}, \sigma_j u_l L^{j-2})$. Does $X_d$ lie in $\mathbb{R}^d$ with $\|X_d\|_2 \le R = L^{d-1}$ for every node?
   - Check the index set $i = (\sigma_1, (i_2, \sigma_2), \dots, (i_d, \sigma_d))$ and cell expansion $l \in \{2i_j, 2i_j+1, 2i_j+2\}$ with factors $(w_{jl}, 4w_{jl}, w_{jl})$. Check shared endpoints between adjacent cells: does the factorized distributivity formula match $\sum_{i,j} M_{ij} \langle U_i, V_j \rangle$ and $\sum_{i,j} M_{ij} a_i b_j$ **identically**, with zero double-counting mismatch between numerator $Q$ and denominator $B$?
2. **CRITICAL CHECK — Asymmetric Sign Assignments ($a \ne b$):**
   - Recall that $K_G(d) = \sup_{m, M} \frac{\sup_{\|U_i\|, \|V_j\| \le 1} \sum_{i,j} M_{ij} \langle U_i, V_j \rangle}{\max_{a, b \in \{-1,1\}^m} \sum_{i,j} M_{ij} a_i b_j}$, where the two sign vectors $a, b \in \{-1,1\}^m$ are **independent and need NOT be equal**!
   - Even if $M$ is symmetric, $\max_{a \ne b} a^\top M b$ can STRICTLY exceed $\max_{a = b} a^\top M a$ when $M$ is not positive semidefinite (and here the cubic kernel $t - c t^3$ is NOT PSD!).
   - Audit §§2–6 with extreme rigor to verify whether the proof genuinely bounds $\sum_{i,j} M_{ij} a_i b_j$ over ALL pairs $(a, b) \in \{-1,1\}^m \times \{-1,1\}^m$ (including $a \ne b$), or if any symmetrization / Cauchy-Schwarz step silently assumes $a = b$ or fails when a negative eigenvalue is present!
3. **Every Inequality in §§2–6 (Sign Moments, PSD Residual, Sphere Bound, Auxiliary Rectangles, Order-4 Strips, Bernstein Nonnegativity, Discretization Error Budget):**
   - Check EVERY single lemma, algebraic expansion, factor of 2, derivative bound, Simpson/grid discretization bound, pole/meridian reduction, and sphere-bound optimization (`middle_quad`, $X \le 0.19$ split, $Z \ge 0.16$ vs $Z \ge 0$, etc.).
   - Check whether EVERY inequality proved on paper in §§2–6 is actually enforced by the finite tests in `verify_grothendieck.py` — look specifically for **gaps between paper proof and code** (e.g., a hypothesis assumed in the prose that the verifier forgets to check, or a constant hard-coded differently, or an open vs closed endpoint issue).
   - Check whether `verify_grothendieck.py` verifies `0 < B_witness <= B`, `Q > 0`, and that the reported ratio `Q / B` is strictly valid as a lower bound on $K_G(d)$ (remember: a valid lower bound requires an UPPER bound $B \ge \max_{a,b} a^\top M b$ in the denominator and exact/LOWER bound $Q \le \sum_{i,j} M_{ij} \langle U_i/R, V_j/R \rangle$ in the numerator!).

### Axis 2 — Zero-Shared-Code Independent Pure-Python Exact Verifier (`indep_groth_verifier.py`)
Write a completely independent verifier `indep_groth_verifier.py` in pure Python stdlib (`int`, `fractions.Fraction`, `math.isqrt`, `gzip`, `json` ONLY — ZERO floats anywhere in certification, ZERO external packages, ZERO code copied from `verify_grothendieck.py` or `build.py`, ZERO bare `assert` statements!).
Your independent verifier MUST:
1. Read all five certificates `cert_dual_{4,5,6,7,8}.json.gz` from the read-only snapshot.
2. Independently recompute from first principles (matching the mathematical equations in §§1–6 directly, NOT just copying the submission's helper logic):
   - Integer tables $r_l, u_l, w_{jl}$, norm bounds $r_l^2 + u_l^2 \le L^2$, and exact scaling constants $R, T, D$.
   - Exact quantum value $Q = \sum_{i,j} M_{ij} \langle U_i, V_j \rangle$ (via independent tensor-moment contraction) and exact sign witness $B_{\text{witness}} = \sum_{i,j} M_{ij} \sigma_d(i)\sigma_d(j)$.
   - Every dual parameter, PSD matrix reconstruction, exact rational LDL^T / pivot verification (rejecting negative pivots and nonzero residual columns at zero pivots), univariate and bivariate Bernstein nonnegativity / de Casteljau subdivision checks, order-4 strip checks, `middle_quad` minimization checks, error budgets, and final inequality $B_{\text{witness}} \le B$ and $Q / B = \text{result.ratio}$.
3. Independently verify every comparison against the cited explicit closed-form benchmarks ($9624375\pi^2/63093368$, $704/455$, $2625\pi^2/16384$, $2048/1275$, $205065\pi^2/1245184$, $165/109$) using exact rational upper bounds on $\pi^2$ (via Machin's formula) so that every claimed strict gain over prior explicit bounds is certified in exact rational arithmetic.
4. Run `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and confirm byte-identical stdout + SHA-256 across all three runs.

### Axis 3 — Independent Reduced-Grid Brute-Force Asymmetric Sanity Check (`indep_bruteforce_check.py`)
Construct a small reduced-grid instance of the EXACT same finite game family (e.g., $d=4, N=1$ or $N=2$ giving $m=16$ or $m=128$, and a direct $32 \times 32$ / $16 \times 16$ explicit matrix expansion) and verify directly by entry-by-entry summation:
1. That the factorized distributivity formulas for $Q$ and $B_{\text{witness}}$ equal the naive explicit $\sum_{i,j} M_{ij} \langle U_i, V_j \rangle$ and $\sum_{i,j} M_{ij} a_i b_j$ to the exact integer.
2. On a tiny instance where ALL $2^m \times 2^m$ (or $d=3, N=1 \implies m=8 \implies 2^8 \times 2^8 = 65536$) pairs $(a,b) \in \{-1,1\}^m \times \{-1,1\}^m$ (INCLUDING asymmetric $a \ne b$!) can be enumerated exhaustively, verify directly that the analytic upper-bound inequality from §§2–6 truly dominates $\max_{a, b \in \{-1,1\}^m} a^\top M b$ (and also check whether $\max_{a \ne b} a^\top M b$ ever exceeds $\max_{a = b} a^\top M a$ in this family!).

### Axis 4 — Independent Adversarial Mutation Suite (`>= 60` Mutations)
Implement at least **60 independent adversarial mutations** against `indep_groth_verifier.py` across orders $d = 4, 5, 6, 7, 8$ (corrupting ratio numerator/denominator, flipping signs, violating norm bounds, breaking PSD pivots, breaking zero-pivot residuals, dropping rectangle cover branches, perturbing Bernstein polynomials to go slightly negative, violating order-4 strip conditions, corrupting `middle_quad` crossings, tampering with discretization error budgets, breaking $B_{\text{witness}} \le B$). Require **100% kill rate (0 survivors)**.

## Deliverables
Write inside your current working directory:
1. `PROGRESS.md` (updated incrementally at each milestone)
2. `indep_groth_verifier.py` (zero-shared-code, zero-float, zero bare `assert`s)
3. `indep_bruteforce_check.py` (explicit entry-by-entry + exhaustive asymmetric $(a,b)$ test)
4. `BLINDED_AUDIT_GROTHENDIECK_REPORT.md` starting on line 1 with:
   `# Blinded Adversarial Audit — Real Grothendieck Constant Lower Bounds K_G(4)..K_G(8)`
   and line 3 with an explicit unambiguous verdict:
   `VERDICT: AUDIT_PASS` (ONLY if EVERY analytic step in §§1–6, EVERY paper-to-code correspondence, ALL 5 certificates, brute-force asymmetric check, `3x R4` parity, and `>= 60` mutations pass with ZERO gaps!) OR `VERDICT: AUDIT_FAIL` / `VERDICT: AUDIT_PARTIAL` with exact minimal counterexamples, line numbers, and diagnostics.
   Include an exact rational comparison table of all 5 independently verified lower bounds vs exact rational upper bounds on all cited benchmarks, `3x R4` SHA-256 digests, mutation kill tally, and an honest novelty & scope assessment.
