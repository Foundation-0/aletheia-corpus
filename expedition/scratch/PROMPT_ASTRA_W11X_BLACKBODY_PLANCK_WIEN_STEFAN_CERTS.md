# Build & Self-Publish `aska-physical/blackbody-planck-wien-stefan-certs` (Exact Planck-Rayleigh-Jeans-Wien Inequalities, Stefan-Boltzmann T^4 & Zeta(4)=pi^4/90, Wien Peak Brackets, Ultraviolet Catastrophe Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/blackbody-planck-wien-stefan-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/blackbody-planck-wien-stefan-certs`.

## Mathematical & Radiation-Physics Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` algebraic-analytic certificates and physical obstructions for **Blackbody Cavity Radiation, Planck's Law, Rayleigh–Jeans / Wien Regimes, Stefan–Boltzmann $T^4$ Scaling, and Cavity Radiation Thermodynamics**:
1. **Exact Universal Planck–Rayleigh–Jeans–Wien Strict Inequality Sandwich & Exact Asymptotic Series:**
   - Work in dimensionless frequency variable $x = h\nu / (k_B T) \in \mathbb{Q}_{>0}$ with dimensionless spectral radiance $f_P(x) = \frac{x^3}{e^x - 1}$, Rayleigh–Jeans classical limit $f_{\mathrm{RJ}}(x) = x^2$, and Wien high-frequency limit $f_W(x) = x^3 e^{-x}$!
   - Using exact rational exponential brackets $e^x = \sum_{k=0}^N \frac{x^k}{k!} + R_N(x)$ (strict Taylor lower bounds for all $x > 0$ and exact Lagrange upper bounds via $e^x \le \sum_{k=0}^N \frac{x^k}{k!} + \frac{x^{N+1}}{(N+1)!} \frac{1}{1 - x/(N+2)}$ for $x < N+2$), certify the **exact universal strict inequality sandwich** for ALL rational $x > 0$:
     $$0 < f_W(x) = x^3 e^{-x} < f_P(x) = \frac{x^3}{e^x - 1} < f_{\mathrm{RJ}}(x) = x^2!$$
     (proved algebraically from $e^x - 1 > x > 0$ for upper bound and $e^x > e^x - 1 > 0$ for lower bound — **`0` counterexamples** across all $x > 0$!).
   - Certify the exact **Bernoulli-number low-$x$ Laurent expansion** of Planck's spectral kernel:
     $$\frac{x}{e^x - 1} = 1 - \frac{1}{2} x + \frac{1}{12} x^2 - \frac{1}{720} x^4 + \frac{1}{30240} x^6 - \frac{1}{1209600} x^8 + \dots$$
     verifying exact polynomial Cauchy product $\left(\sum_{k=0}^M \frac{B_k}{k!} x^k\right)\left(\sum_{j=1}^{M+1} \frac{x^{j-1}}{j!}\right) \equiv 1 \pmod{x^{M+1}}$ through $M = 16$ (`0` rational residual!) and proving exact leading classical correction $f_P(x) / f_{\mathrm{RJ}}(x) = 1 - \frac{1}{2}x + \frac{1}{12}x^2 + O(x^4)$!
2. **Exact Stefan–Boltzmann $\int_0^\infty \frac{x^3 dx}{e^x - 1} = 6 \zeta(4) = \frac{\pi^4}{15}$ & Radiation Thermodynamics ($P = \frac{1}{3} u$, $S = \frac{4}{3} \frac{U}{T}$, Adiabatic $V T^3 = \text{const}$):**
   - Certify the exact **Bose–Planck moment theorem**: for every integer $m \ge 2$, $\int_0^\infty \frac{x^m dx}{e^x - 1} = m!\,\zeta(m+1)$, and for even $2k = m+1$ prove via exact Bernoulli-number Euler identity $\zeta(2k) = \frac{(-1)^{k+1} B_{2k} (2\pi)^{2k}}{2 (2k)!}$:
     - $m = 3$ (energy density, 3D Stefan–Boltzmann): $3!\,\zeta(4) = 6 \cdot \frac{\pi^4}{90} = \frac{\pi^4}{15}$!
     - $m = 5$: $5!\,\zeta(6) = 120 \cdot \frac{\pi^6}{945} = \frac{8 \pi^6}{63}$!
     - $m = 1$ (1D cavity): $1!\,\zeta(2) = \frac{\pi^2}{6}$!
     Verify exact rational partial sums + exact tail bounds $\sum_{n=1}^N \frac{1}{n^4} < \frac{\pi^4}{90} < \sum_{n=1}^N \frac{1}{n^4} + \frac{1}{3 N^3}$ against exact rational Machin-formula $\pi$ intervals (`0` contradiction, interval width $< 10^{-20}$!).
   - Certify **exact photon-gas thermodynamic identities** in exact rational algebra for $U(V, T) = a V T^4$, $P = \frac{1}{3} a T^4$, $S = \frac{4}{3} a V T^3$, $F = U - T S = -\frac{1}{3} a V T^4$, $G = U + P V - T S = 0$:
     - Exact Gibbs–Duhem / zero chemical potential $\mu = G / N = 0$!
     - Exact Maxwell relation $\left(\frac{\partial S}{\partial V}\right)_T = \left(\frac{\partial P}{\partial T}\right)_V = \frac{4}{3} a T^3$!
     - Exact adiabatic invariance $V T^3 = \text{const} \iff P V^{4/3} = \text{const}$ ($\gamma = 4/3$, $C_V = 4 a V T^3$, exact $C_P = \infty$ divergence at fixed $P = \frac{1}{3} a T^4$ because $T$ is uniquely fixed by $P$!!).
   - Certify **exact Wien Displacement Peak Brackets** for BOTH frequency peak ($f_P'(x_\nu) = 0 \iff (3 - x_\nu) e^{x_\nu} = 3$, certifying strict bracket $x_\nu \in \left[\frac{28214393}{10^7}, \frac{28214394}{10^7}\right]$ via exact sign change of $(3 - x) e^x - 3$!) AND wavelength peak ($g'(\lambda) = 0 \iff (5 - x_\lambda) e^{x_\lambda} = 5$, certifying strict bracket $x_\lambda \in \left[\frac{49651142}{10^7}, \frac{49651143}{10^7}\right]$!), proving constructively the **exact non-reciprocity theorem** $x_\lambda / x_\nu > 1.759$ ($\lambda_{\mathrm{peak}} \cdot \nu_{\mathrm{peak}} = \frac{x_\nu}{x_\lambda} c \neq c$ — the wavelength peak and frequency peak are NOT at the same photon energy!!).
3. **Exact Ultraviolet Catastrophe Divergence Obstruction, Wien Low-Frequency Failure & Binary32/Binary64 Extreme-$x$ Catastrophic Cancellation Witnesses:**
   - **Rayleigh–Jeans Ultraviolet Catastrophe Obstruction:** Prove constructively that $\int_0^X f_{\mathrm{RJ}}(x)\,dx = \frac{1}{3} X^3 \to +\infty$ as $X \to \infty$ (for every finite cutoff $E_{\mathrm{budget}} > 0$, choosing $X = \lceil (3 E_{\mathrm{budget}})^{1/3} \rceil + 1$ strictly exceeds $E_{\mathrm{budget}}$!), whereas $\int_0^X f_P(x)\,dx < \frac{\pi^4}{15} < 6.5$ unconditionally for ALL $X > 0$!
   - **Wien vs Planck Integrated-Flux Deficit Obstruction:** Prove that Wien's approximation integrates to $\int_0^\infty x^3 e^{-x} dx = 3! = 6$, missing $\frac{\pi^4}{15} - 6 = 6(\zeta(4) - 1) > \frac{6}{16} = \frac{3}{8}$ (`>7.6%` exact global flux deficit, dominated by $n \ge 2$ Bose-stimulated multiphoton terms $\sum_{n=2}^\infty 6/n^4$!).
   - **Floating-Point Small-$x$ & Large-$x$ Instability Witnesses:** Exhibit explicit `binary64` catastrophic cancellation in `x**3 / (exp(x) - 1)` at $x = 10^{-8}$ (vs `expm1(x)` and exact Bernoulli series) AND `binary32` overflow to `0/inf` vs `inf` at $x = 90$ (vs exact `x**3 * exp(-x) / (1 - exp(-x))` and exact rational brackets)!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact integer/cross-multiplied batched Planck–Rayleigh–Jeans–Wien inequality sandwich $f_W < f_P < f_{\mathrm{RJ}}$ (using exact rational Taylor-bracket bounds on $e^x$!) and Wien sign-change brackets $(3-x)e^x - 3$ / $(5-x)e^x - 5$ (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched photon-gas thermodynamic identities ($3 P = u$, $3 T S = 4 U$, $U + P V - T S = 0$, $V_1 T_1^3 = V_2 T_2^3$) across packed state arrays (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/blackbody-planck-wien-stefan-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/blackbody-planck-wien-stefan-certs` (`gh repo create aska-physical/blackbody-planck-wien-stefan-certs --public --description "Exact rational Planck-Rayleigh-Jeans-Wien sandwich inequalities, Stefan-Boltzmann zeta(4)=pi^4/90, Wien peak non-reciprocity, UV catastrophe obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W11X_BLACKBODY_PLANCK_WIEN_STEFAN_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
