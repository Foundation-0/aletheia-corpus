# Task: Stage-1 Exact-$\mathbb{Z}/\mathbb{Q}$ Verification of 3-Term Vandermonde Curvature Cancellation (`H4` Harrison -> `PC-WSC` Post-Norm Quantization Transfer)

Working directory: `$HOME/Projects/expedition/scratch/lpi01_kgho5_pcwsc_transfer` (create if absent).
Read-only reference: `$HOME/Projects/expedition/studies/horology-operators-v1/horology_oracle.py` (inspect the Harrison gridiron `MTE = 51/8000000000` and 3-material rescue formulas first).

## Goal
Build a clean, pure-stdlib, exact-$\mathbb{Z}/\mathbb{Q}$ (`fractions.Fraction` only, ZERO floats in any certificate check, ZERO bare `assert`s, ZERO personal/home paths, ZERO internal IDs in code/comments) Python verification script `verify_vandermonde_curvature_transfer.py` that proves and stress-tests the exact bare-form operator transfer (Law 5 Stage A -> B) from 3-term Harrison gridiron thermal compensation (`MTE = 51/8000000000 -> 0/1`) to 3-basis post-norm curvature-compensated quantization (`PC-WSC` damped Hessian $H_a = H + aI$):
1. **Exact Harrison Gridiron Witness:** reproduce the exact rational 2-material linear compensation leaving nonzero quadratic Middle-Temperature Error $\mathrm{MTE} = 51/8{,}000{,}000{,}000 > 0$, AND the exact 3-material Vandermonde rescue yielding `0/1` linear + quadratic drift simultaneously.
2. **Exact Bare-Form Operator Equivalence (Vandermonde Moment-Elimination Law):** prove algebraically over $\mathbb{Q}$ that for any $m$-term linear combination $\sum_{i=1}^m c_i (1 + \alpha_i \delta + \beta_i \delta^2)$ (or polynomial error expansion of a quantized residual / post-norm gain under perturbation $\delta$):
   - $m = 2$ with distinct $(\alpha_i, \beta_i)$ can enforce exact target sum $= 1$ and linear cancellation $= 0$, leaving an unavoidable exact quadratic residual proportional to the $2 \times 2$ determinant $\alpha_1 \beta_2 - \alpha_2 \beta_1 \ne 0$ (honest obstruction!);
   - $m = 3$ achieves exact simultaneous zero linear AND zero quadratic drift (`0/1`) if and only if the $3 \times 3$ moment matrix $M = \begin{pmatrix} 1 & 1 & 1 \\ \alpha_1 & \alpha_2 & \alpha_3 \\ \beta_1 & \beta_2 & \beta_3 \end{pmatrix}$ is nonsingular ($\det M \ne 0$, exact Cramer rational weights $c_i \in \mathbb{Q}$!).
3. **Concrete Exact-$\mathbb{Q}$ Transfer to `PC-WSC` ($H_a = H + aI$, $a = 3/20 = 0.15$) Post-Norm Quantization:**
   - Construct exact rational damped Hessians $H_a = H + \frac{3}{20} I$ and low-bit quantization perturbation channels across at least 12 exact rational test regimes (including near-singular Hessian directions where $a = 0$ blows up, vs $a = 3/20$):
   - Compare (i) uncompensated 1-scale quantization, (ii) 2-basis linear-only compensation (cancels first-order bias $= 0$, leaves exact quadratic curvature error $> 0$), and (iii) 3-basis Vandermonde curvature-compensated quantization (cancels BOTH 1st- and 2nd-order drift to exact `0/1`, leaving only $O(\delta^3)$ cubic remainder strictly smaller on every interior step!).
4. **Honest Boundaries & Matched Nulls:**
   - Prove the exact collinearity obstruction ($\det M = 0 \implies$ unsolvable / rank-drop boundary, e.g. proportional $(\alpha_i, \beta_i)$ or duplicate channel scales);
   - Prove the exact cubic-dominance breakdown radius $\delta^*$ where 3-term cancellation loses to a lower-norm 2-term compensator when $|\delta| > \delta^*$ (explicit rational witness where $|c_i|$ amplification at ill-conditioned $\det M$ causes cubic overshoot — honest non-universal boundary!);
   - Verify matched-null perturbations (scrambled/rank-deficient basis weights fail to cancel quadratic drift in 100% of null draws).

## Exact Verification Gates
1. Run `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_vandermonde_curvature_transfer.py` -> `FAILURES=0`, emit deterministic JSON `VANDERMONDE_CURVATURE_CERT.json` with `CERT_SHA256`.
2. Run `"$HOME/.local/bin/aletheia" audit-check "$HOME/Projects/expedition/scratch/lpi01_kgho5_pcwsc_transfer"` -> `0` failures (`0` host paths, `0` bare asserts, `0` leaks).
3. Write concise receipt (`<=12` lines) to `$HOME/Projects/expedition/scratch/lpi01_kgho5_transfer_receipt.txt`:
   ```
   TOTAL_CHECKS=...
   FAILURES=0
   CERT_SHA256=...
   HARRISON_MTE_EXACT=51/8000000000
   RESCUE_3TERM_DRIFT=0/1
   PCWSC_2TERM_QUAD_NONZERO=PASS
   PCWSC_3TERM_QUAD_ZERO=PASS
   COLLINEAR_OBSTRUCTION=PASS
   CUBIC_BREAKDOWN_WITNESS=PASS
   NULL_DOMINANCE=...
   PY_3X_PARITY=PASS
   AUDIT_CHECK=PASS
   ```
   Keep stdout concise.
