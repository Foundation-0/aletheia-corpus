# Build & Self-Publish `aska-physical/elastoplastic-yield-vonmises-certs` (Exact $J_2$/Tresca Yield Envelopes, Drucker Convexity, Prandtl–Reuss Radial Return & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/elastoplastic-yield-vonmises-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/elastoplastic-yield-vonmises-certs`.

## Mathematical & Continuum Mechanics Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and floating-point obstructions for **3D continuum elastoplasticity**:
1. **Exact Hydrostatic–Deviatoric Orthogonal Decomposition & $J_2$/$J_3$ Invariants:**
   - For symmetric $3\times 3$ Cauchy stress tensors $\sigma \in \mathbb{Q}^{3\times 3}_{\mathrm{sym}}$, decompose $\sigma = p I + s$ with $p = \frac{1}{3}\operatorname{tr}(\sigma)$ and $\operatorname{tr}(s) = 0$, certifying exact Frobenius orthogonality $\|\sigma\|_F^2 = 3 p^2 + \|s\|_F^2$, exact pressure-invariance of $J_2 = \frac{1}{2}\operatorname{tr}(s^2)$ and $J_3 = \det(s)$ under arbitrary hydrostatic shifts $\sigma \mapsto \sigma + \alpha I$, and exact **Lode-angle discriminant bound** $27 J_3^2 \le 4 J_2^3$ (exact cleared-denominator algebraic inequality!).
   - Certify exact **$SO(3)$ frame-indifference** ($Q \sigma Q^\top$ for exact rational Pythagorean/Cayley rotation matrices $Q \in SO(3, \mathbb{Q})$ leaves $I_1, J_2, J_3$ identically invariant with `0` residual!).
2. **Exact Von Mises vs Tresca Yield Envelope & Tightness Ratio Certificates:**
   - For principal stresses $(\sigma_1, \sigma_2, \sigma_3)$ with $\sigma_1 \ge \sigma_2 \ge \sigma_3$, define exact squared von Mises equivalent stress $\sigma_{\mathrm{vM}}^2 = 3 J_2 = \frac{1}{2}[(\sigma_1-\sigma_2)^2 + (\sigma_2-\sigma_3)^2 + (\sigma_3-\sigma_1)^2]$ and exact squared Tresca stress $\sigma_{\mathrm{Tr}}^2 = (\sigma_1 - \sigma_3)^2$.
   - Certify the exact **cleared-denominator Tresca–von Mises bracket**:
     $$3\, \sigma_{\mathrm{Tr}}^2 \le 4\, \sigma_{\mathrm{vM}}^2 \le 4\, \sigma_{\mathrm{Tr}}^2$$
     with **exact upper-bound tightness** ($\sigma_{\mathrm{vM}}^2 = \sigma_{\mathrm{Tr}}^2$) at uniaxial tension $(\sigma_Y, 0, 0)$ and biaxial states, and **exact pure-shear maximum discrepancy** ($4 \sigma_{\mathrm{vM}}^2 = 3 \sigma_{\mathrm{Tr}}^2$, i.e. $\sigma_{\mathrm{Tr}} / \sigma_{\mathrm{vM}} = 2/\sqrt{3}$!) at pure shear $(\tau, 0, -\tau)$ — proving constructively that pure-shear stress states strictly inside the von Mises cylinder already violate Tresca!
3. **Exact Drucker Stability, Convexity & Prandtl–Reuss Radial-Return Certificates:**
   - Certify exact convexity of the $J_2$ yield set $\{s : 3 J_2(s) \le \sigma_Y^2\}$ via exact cleared-denominator Cauchy–Schwarz: for any admissible $s^{(1)}, s^{(2)}$ and $\theta \in [0, 1] \cap \mathbb{Q}$, $3 J_2(\theta s^{(1)} + (1-\theta) s^{(2)}) \le \sigma_Y^2$!
   - Certify exact rational **radial-return mapping** for Pythagorean/rational-norm trial deviatoric states $s^{\mathrm{tr}}$: updated deviatoric stress $s^+ = \frac{\sigma_Y}{\sigma_{\mathrm{vM}}^{\mathrm{tr}}} s^{\mathrm{tr}}$, exact yield-surface consistency $3 J_2(s^+) = \sigma_Y^2$, exact **maximum plastic dissipation / normality** $(s^+ - s^*) : \Delta \varepsilon^p \ge 0$ for all admissible $s^*$, and exact **second-law nonnegative dissipation** $\sigma^+ : \Delta \varepsilon^p > 0$!
   - Construct explicit **non-associative / explicit forward-Euler drift obstruction** witnesses where tangent-stiffness stepping without return-mapping drifts strictly outside the yield cylinder ($3 J_2 > \sigma_Y^2$) AND **binary32 catastrophic cancellation** witnesses when hydrostatic pressure $p = 10^5$ masks small deviatoric stress $s = O(10^{-2})$ (`tr(s)` nonzero drift & false yield violation!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched 3D symmetric stress-tensor $3 I_1$, $6 J_2$, $27 J_3$ invariant evaluation and Tresca–von Mises admissibility classification (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched deviatoric Frobenius inner product & Drucker plastic-dissipation sign verification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/elastoplastic-yield-vonmises-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/elastoplastic-yield-vonmises-certs` (`gh repo create aska-physical/elastoplastic-yield-vonmises-certs --public --description "Exact rational, J2/Tresca yield, Drucker stability, radial-return, and AVX-512F certificates for 3D elastoplasticity"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8H_ELASTOPLASTIC_YIELD_VONMISES_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
