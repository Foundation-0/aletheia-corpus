# Task: Exact-Q (Zero-Float) Caratheodory-Schur & Laguerre-Taylor Algebraic Envelope of the Krzyz Coefficient Bound (n = 1..6)

## Critical Pacing Rule
On your **VERY FIRST tool turn**, create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p676_krzyz_schur_laguerre/verify_p676_krzyz_schur_laguerre.py` and run it! Do NOT spend turns lecturing before running exact code. Keep total runtime under 200 seconds.

## Exact Mathematical Setup (ZERO FLOATS — `int` / `fractions.Fraction` ONLY! ZERO bare `assert`s!)
Let $f(z) = \exp(-p(z)) = \sum_{n=0}^\infty a_n z^n$ be a nonvanishing holomorphic function $f : \mathbb{D} \to \overline{\mathbb{D}}$ with $f(0) = e^{-t} \in (0, 1)$ ($t > 0$), where $p(z) = t\left(1 + 2\sum_{k=1}^\infty \gamma_k z^k\right)$ is a Carathéodory function ($\operatorname{Re} p(z) > 0$ on $\mathbb{D}$). By the Carathéodory–Toeplitz theorem, the sequence $(1, \gamma_1, \gamma_2, \dots)$ lies in the Toeplitz PSD cone, parameterized by **Schur parameters** $|\alpha_k| \le 1$:
- $\gamma_1 = \alpha_1$ ($|\alpha_1| \le 1$),
- $\gamma_2 = \alpha_1^2 + (1 - \alpha_1^2)\alpha_2$ ($|\alpha_2| \le 1$; for real $\gamma_k$, $\alpha_1, \alpha_2 \in [-1, 1]$),
- $\gamma_3 = \alpha_1^3 + 2\alpha_1(1-\alpha_1^2)\alpha_2 - \bar{\alpha}_1(1-\alpha_1^2)\alpha_2^2 + (1-\alpha_1^2)(1-\alpha_2^2)\alpha_3$ (for real $\alpha_k \in [-1, 1]$, check the exact $3\times 3$ Hermitian Toeplitz minor $\det T_3 \ge 0$!).

The normalized Taylor coefficients $A_n(t, \gamma) := e^t a_n$ are **EXACT POLYNOMIALS OVER $\mathbb{Q}$**:
- $A_1 = -2t \gamma_1$,
- $A_2 = 2t(t \gamma_1^2 - \gamma_2)$,
- $A_3 = -2t(\gamma_3 - 2t \gamma_1 \gamma_2 + \frac{2}{3} t^2 \gamma_1^3)$,
- And for the **1-atom Herglotz boundary** $\gamma_k \equiv 1$ ($p(z) = t\frac{1+z}{1-z}$),
  $$A_n^{\text{1-atom}}(t) = \sum_{k=1}^n \frac{(-2t)^k}{k!} \binom{n-1}{k-1} = (-1)^n \frac{2t}{n} L_{n-1}^{(1)}(2t) \in \mathbb{Q}[t]$$
  satisfies the exact recurrence $n A_n(t) = (2n - 2 - 2t) A_{n-1}(t) - (n - 2) A_{n-2}(t)$ (verify this exact recurrence for $n = 2..8$!).

### Exact Transcendental-Free Polynomial Certification Trick (`Pure-Init` Lean Compatible!)
Because $e^t = \sum_{m=0}^\infty \frac{t^m}{m!} > T_M(t) := \sum_{m=0}^M \frac{t^m}{m!}$ for ALL $t > 0$ and any $M \ge 1$, AND $e$ satisfies the exact rational enclosure $e_{\text{lo}} = \sum_{k=0}^{10} \frac{1}{k!} = \frac{9864101}{3628800} < e < \frac{9864101}{3628800} + \frac{1}{10 \cdot 10!} = \frac{98641011}{36288000} =: e_{\text{hi}}$:
1. Any upper bound $|A_n(t)| e^{-t} < \frac{2}{e}$ for ALL $t > 0$ is **100% IMPLIED** by the purely algebraic polynomial inequality:
   $$e_{\text{hi}} |A_n(t)| < 2 T_M(t) \qquad \forall t > 0!$$
   (i.e. BOTH $P_+(t) := 2 T_M(t) - e_{\text{hi}} A_n(t) > 0$ AND $P_-(t) := 2 T_M(t) + e_{\text{hi}} A_n(t) > 0$ for all $t > 0$, certifiable with **EXACT STURM CHAINS** over $\mathbb{Q}[t]$ — ZERO roots in $(0, \infty)$ and positive at $t = 0$ and $t \to \infty$!)

## Hypotheses to Prove & Certify Exactly (Exact `int`/`Fraction` ONLY!)
1. **Theorem 1 — Exact $n = 2$ Real Carathéodory–Schur Krzyż Theorem & Golden-Ratio 1-Atom Gap:**
   - Express $A_2(t, \alpha_1, \alpha_2) = 2t \big((t - 1)\alpha_1^2 - (1 - \alpha_1^2)\alpha_2\big)$ symbolically in $\mathbb{Q}[t, \alpha_1, \alpha_2]$ and verify it equals $2t(t\gamma_1^2 - \gamma_2)$ identically!
   - Prove the exact envelope over $\alpha_1, \alpha_2 \in [-1, 1]$:
     $$\max_{\alpha_1, \alpha_2 \in [-1, 1]} |A_2(t, \alpha_1, \alpha_2)| = \begin{cases} 2t & \text{for } 0 < t \le 2 \quad (\text{unique max at } \alpha_1 = 0, |\alpha_2| = 1), \\ 2t(t - 1) & \text{for } t \ge 2 \quad (\text{attained at } |\alpha_1| = 1). \end{cases}$$
   - Certify the **2-fold symmetric branch ($0 < t \le 2$):** $2t e^{-t} \le 2/e$ with exact unique equality at $t = 1$, proved algebraically via $t - 1 = 0$ from $e^{t-1} \ge 1 + (t-1) = t$!
   - Certify the **1-atom Golden-Ratio branch ($t \ge 2$):**
     - Exact critical equation $\frac{d}{dt}[2t(t-1)e^{-t}] = 0 \iff t^2 - 3t + 1 = 0 \iff t_* = \frac{3 + \sqrt{5}}{2} = \phi^2 \in (\frac{2618}{1000}, \frac{2619}{1000})$!
     - Certify via **EXACT STURM CHAIN** over $\mathbb{Q}[t]$ (with minimal sufficient Taylor degree $M$!) that $2 T_M(t) - e_{\text{hi}} \cdot 2t(t-1) > 0$ AND $2 T_M(t) + e_{\text{hi}} \cdot 2t(t-1) > 0$ for ALL $t > 0$ — giving a **100% ALGEBRAIC PROOF** that $\sup_{t > 0} |a_2^{\text{1-atom}}(t)| < \frac{2}{e}$! Compute the exact rational bracket for $\sup_{t>0} |a_2^{\text{1-atom}}(t)| / (2/e)$ (should be $\approx 0.8404$, strictly $< 0.85$!).
2. **Theorem 2 — Exact 1-Atom Herglotz–Laguerre Envelope Strictly Below $2/e$ for ALL $n \in \{2, 3, 4, 5, 6\}$:**
   - Verify the exact recurrence $n A_n(t) = (2n - 2 - 2t) A_{n-1}(t) - (n - 2) A_{n-2}(t)$ for $n = 2..6$ against the explicit binomial-Laguerre formula.
   - For EVERY $n \in \{2, 3, 4, 5, 6\}$:
     - Find the **minimal Taylor degree $M_n$** such that BOTH $P_{n,+}(t) = 2 T_{M_n}(t) - e_{\text{hi}} A_n(t)$ and $P_{n,-}(t) = 2 T_{M_n}(t) + e_{\text{hi}} A_n(t)$ have **EXACTLY ZERO REAL ROOTS IN $(0, \infty)$** certified by an **EXACT RATIONAL STURM CHAIN** (and positive value at $t = 0$ and positive leading coefficient)!
     - ALSO check whether an even stronger **strictly positive coefficient / shifted-Taylor decomposition** exists OR compute the exact peak location $t_n^*$ (via exact Sturm bisection of $A_n'(t) - A_n(t) = 0$) and exact rational bracket for the ratio $\rho_n := \max_{t>0} |a_n^{\text{1-atom}}(t)| / (2/e) < 1$ for each $n = 2, 3, 4, 5, 6$!
     - Check whether $\rho_n$ is monotonically decreasing or oscillating in $n$ — record exact rational brackets (`10^-6` precision via exact bisection)!
3. **Theorem 3 — Exact $n = 3$ Real Carathéodory–Schur Toeplitz Boundary Certificate:**
   - Verify the exact $3\times 3$ Hermitian Toeplitz determinant identity in real Schur parameters $(\alpha_1, \alpha_2, \alpha_3) \in [-1, 1]^3$:
     $$\det T_3 = (1 - \alpha_1^2)^2 (1 - \alpha_2^2)(1 - \alpha_3^2) \ge 0.$$
   - Express $A_3(t, \alpha_1, \alpha_2, \alpha_3)$ explicitly in Schur parameters $(\alpha_1, \alpha_2, \alpha_3)$ and verify that:
     - Setting $\alpha_1 = \alpha_2 = 0, |\alpha_3| = 1$ recovers the **3-fold symmetric Krzyż extremizer** $A_3 = \mp 2t$ (attaining $2/e$ at $t=1$!).
     - At the **exact boundary slice $t = 1$**, check whether $|A_3(1, \alpha_1, \alpha_2, \alpha_3)| \le 2$ across all corners/critical slices of $[-1,1]^3$, AND compute the exact maximum over the real 2-parameter boundary $|\alpha_3| = 1$ at $t = 1$ (checking if the real slice stays $\le 2$ with unique equality at $\alpha_1 = \alpha_2 = 0, |\alpha_3| = 1$ — or if a real critical point approaches $2$!).

## Outputs Required
Write inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p676_krzyz_schur_laguerre/`:
1. `verify_p676_krzyz_schur_laguerre.py`: standalone, zero floats, zero bare `assert`s, relative path via `Path(__file__).resolve().parent` (ZERO `/home/` paths!), sorted deterministic JSON `P676_KRZYZ_SCHUR_LAGUERRE_CERT.json` with `"all_checks_passed": true`.
2. Verify `3x -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) produces bit-identical SHA-256 of `P676_KRZYZ_SCHUR_LAGUERRE_CERT.json`.
3. `FINDINGS.md` (`<=30L`): exact $n=2$ Schur envelope & golden-ratio $t_* = \phi^2$, minimal Taylor degrees $M_2..M_6$ with zero-root Sturm certs, exact peak ratios $\rho_2..\rho_6 < 1$, $n=3$ Toeplitz-Schur $\det T_3$ & $t=1$ boundary findings, SHA-256 receipt, and Pure-Init Lean 4.36.0 formalization scope.
4. Receipt file `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p676_krzyz_schur_laguerre_receipt.txt`.
