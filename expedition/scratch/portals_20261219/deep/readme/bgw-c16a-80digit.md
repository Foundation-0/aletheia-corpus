# Brezis-Gallouet-Wainger Remainder Constant C_16a: 80-Digit Lower Bound

Pure Python standard-library zero-float certificate establishing the 80-digit
strict lower bound:

```
C_16a > 2.15622552815421295612277864548108101727619762889530564514019907256467624234987862
```

This extends the 50-digit lower bound of `[Du2026-16a]`
(`2.15622552815421295612277864548108101727619762889530*`) by `+5.64514e-51`
(+30 certified decimal digits).

## Mathematical Method

For the untruncated conditional extremal $u(x) = \sum_{k \in \mathbb{Z}^2 \setminus \{0\}} e^{i k \cdot x} / (|k|^2 (1 + \mu |k|^2))$ at the explicit rational parameter $\mu = 122110470513647523753797676359038390935857322 / 10^{45}$ (with $a^2 = 1/\mu$):

1. Exact 1D Poisson row summation reduces the 2D lattice sums $S_0(\mu) = G(\mu)$ and $S_2(\mu) = -G'(\mu)$ to a direct finite sum over $1 \le n < 160$, an exponentially decaying $\coth / \sinh^{-2}$ correction over $1 \le n \le 50$ with explicit tail bound $< 100\,e^{-100\pi}$, and algebraic tails over $n \ge 160$.
2. For $n \ge 160$, $a^2 / n^2 < 0.0004 < 1/3$, so the binomial expansions of $(n^2+a^2)^{-1/2}$ and $(n^2+a^2)^{-3/2}$ are strictly alternating in $j$ and reduce to $\zeta_{160}(2j+1) = \sum_{n=160}^\infty n^{-(2j+1)}$, each enclosed via sign-definite Euler-Maclaurin (`m = 28` exact Bernoulli terms).
3. All arithmetic runs in 360-bit outward-rounded integer intervals (zero floats, zero external dependencies), certifying $S_1 = S_0 - \mu S_2 > 0$, $\delta = S_2/S_1 > 1$, and $L(\mu) = S_0^2/(\pi S_1) - \ln\delta - \ln(1 + \ln\delta)$ to `< 10^-85` interval width.

## Verification

```bash
python3 -W error verify_c16a.py
```

Passes `ast-zero-float-check.py` (0 violations) and rejects all 6/6 planted-error negative controls.
