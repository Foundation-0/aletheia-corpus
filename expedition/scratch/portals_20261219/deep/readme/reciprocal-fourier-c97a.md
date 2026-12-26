# Reciprocal Fourier Extremal Constant at A = 4 (`C_97a >= 10^11 / 117501755021`)

Standalone pure-Python 3 standard-library zero-float certificate and verifier proving the unconditional dual Fourier uncertainty bound

$$\mathcal{C}^{+}(4) \le \frac{117501755021}{10^{11}} = 1.17501755021$$

and hence for the reciprocal constant $C_{97a} = 1/\mathcal{C}^{+}(4)$ (`teorth/optimizationproblems` constant `97a`):

$$C_{97a} \ge \frac{10^{11}}{117501755021} > 0.8510511181907702.$$

This strictly improves the previous lower bound $C_{97a} > 10^{13}/11750175504191 > 0.85105111803932^*$ ([NW2026-97a]) by $+1.5145 \times 10^{-10}$ (lowering the upper bound on $\mathcal{C}^{+}(4)$ by $-2.091 \times 10^{-10}$).

## Mathematical Construction

By the bounded-dual lemma (Gaussian regularization and Plancherel), any even function $\psi \in L^1(\mathbb{R}) + L^2(\mathbb{R})$ satisfying $\psi(t) = 1$ on $(-1, 1)$ and $-3 \le \psi(t) \le 1$ on $|t| > 1$ with $h = \widehat{\psi} \in L^\infty(\mathbb{R})$ obeys $\mathcal{C}^{+}(4) \le \operatorname{ess\,sup}_{x \ge 0} |h(x)|$.

The rational witness `certificate_c97a.json` (SHA-256 `0e7af66132e41a1772967180134dc2700b16e7975a7b5d429f37f96c44ce42e8`) uses:
- Support cutoff $T = 24$ with $2{,}110$ piecewise-linear segments ($2{,}210$ rational endpoint values in $[-3, 1]$) on a graded dyadic grid ($\Delta t = 1/128$ on $[1, 10]$, $\Delta t = 1/64$ on $[10, 24]$) with $99$ exact jump discontinuities aligned to the zeros of $\widehat{G}^{*}$.
- $K = 20$ rational sine-tail terms $\psi(t) = \sum_{k=1}^{20} a_k \sin(2\pi y_k t)/(\pi t)$ for $|t| > 24$, satisfying $\sum_{k=1}^{20} |a_k| \approx 34.5755 < 24\pi \approx 75.3982$ (certified in exact `Fraction` arithmetic using Machin's formula for $\pi$), so $|\psi(t)| \le 1$ on $|t| > 24$.

## Verification

Run the standalone zero-float verifier (pure Python 3 standard library, zero `float`, zero `math`, zero true-division `/`, self-AST checked):

```sh
python3 -O -I verify_c97a.py certificate_c97a.json --all
```

Verified on ARM64 macOS (Python 3.12.13):
- Self-AST zero-float / zero-math / zero-Div check: PASS
- Exact admissibility on $[-1, 1]$, $[1, 24]$, and $(24, \infty)$: PASS
- Exact total-variation and sine-integral tail bound on $[100, \infty)$: $|h(x)| \le 1.070 < 1.17501755021$
- Rigorous 128-bit fixed-point integer FFT ($17 \times N = 8192$) and degree-16 Taylor enclosures with 2nd-order centered-form adaptive bisection across $5{,}737$ subcells covering $[0, 100]$: $\max |h(x)| \le 1.17501755020951 < 1.17501755021$
- Runtime: ~3.3s, Peak RSS: ~39 MB
- Planted-error negative controls: 8/8 rejected (including tightening the bound by $10^{-11}$ to $117501755020/10^{11}$)

## AI Assistance Disclosure

Prepared by Nakul Tiruviluamala with AI assistance (search, dual LP refinement, zero-float verifier implementation, and documentation) under human direction and review.
