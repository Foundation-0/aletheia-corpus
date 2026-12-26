# C_93a (1D Positive Sign Uncertainty Constant) Upper Bound v2

## Certified Upper Bound

- **Radius**: `b = 6884138929 / 12500000000 = 0.55073111432`
- **Upper bound**: `C_93 <= b^2 = 47391368793773267041 / 156250000000000000000 = 0.3033047602801489090624`
- **Gain over live record `[Tir2026-93a]` (`0.3033048105949456`)**: `-5.03147966909376e-8` (exact rational: `-7861686982959/156250000000000000000`)
- **Gain over PR #1045 (`0.303304762130605456`)**: `-1.8504565469376e-9` (exact rational: `-289133835459/156250000000000000000`)

## Method: Exact-Rational Tent-Comb Bochner Bridge + Concavity Reduction

We start from Sonny's unchanged pinned 3,267-pair self-Fourier witness `g(x)` in `cert_93a.json` (SHA-256 `470baf14133a9b2e20428ab8b6d5bbf9dd619fb81d7f9bb0300d320ade434cd2`), certified nonnegative on `[R, inf)` for `R = 86053/156250 = 0.5507392` by Arb and MPFR.

1. **Tent-comb Bochner kernel**: Given 131 nonnegative integers `A = (A_0, ..., A_130)` (`n = 130`), define autocorrelation weights `w_j = sum_{m=0}^{n-j} A_m A_{m+j} >= 0` (`w_{-j} = w_j`) and `S = sum_m A_m`. Set `x_1 = 550739193 / 10^9` (`b < x_1 < R`) and `c = 1 / (x_1 - b)` so that `1/c = x_1 - b < b`. Define the compactly supported continuous even nonnegative function
   `f(x) = sum_{j=-n}^n w_{|j|} max(0, 1 - c |x - j b|)`.
   Its Fourier transform (with kernel `exp(-2 pi i x xi)`) is
   `F(f)(xi) = (1/c) sinc^2(xi / c) |sum_{m=0}^n A_m exp(-2 pi i m b xi)|^2 >= 0`,
   which is continuous, even, nonnegative, and in `L^1(R)`. Thus `H(x) = f(x) + F(f)(x)` is real-valued, even, continuous, integrable, self-Fourier (`F(H) = H`), and nonnegative everywhere on `R`.
2. **Exact origin evaluation**: Because `1/c < b`, every tent `j != 0` vanishes identically at `0`, so `H(0) = w_0 + (x_1 - b) S^2` is exact rational. Setting `G(x) = g(x) + lambda H(x)` with exact rational `lambda > 0`, exact dyadic-`2^100` evaluation certifies `G(0) <= -7.690896e-10 < 0`.
3. **Strict concavity bridge on `[b, R]`**: Exact dyadic-`2^100` interval enclosures over 12 subintervals of `[b, R]` certify `g''(x) <= -1.004594e+04 < 0` on all of `[b, R]`.
   - On `[b, x_1]`, `f(x) >= w_1 (1 - c (x - b))` is affine and `F(f)(x) >= 0`, so `G_core(x) = g(x) + lambda w_1 (1 - c (x - b))` is strictly concave on `[b, x_1]`. Its minimum is attained at the endpoints: `G_core(b) >= +6.702686e-10 > 0` and `G_core(x_1) = g(x_1) >= +2.088959e-08 > 0`.
   - On `[x_1, R]`, `g` is strictly concave with `g(x_1) >= +2.088959e-08 > 0` and `g(R) >= +3.279550e-07 > 0`, so `G(x) >= g(x) > 0`.
   - On `[R, inf)`, `g(x) >= 0` (pinned Sonny witness) and `lambda H(x) >= 0`, so `G(x) >= 0`.

## Files

- `verify_c93a_v2.py`: Standalone pure Python 3 stdlib verifier (exact dyadic-`2^100` integer + `Fraction` arithmetic, 0 AST float/assert violations, 8/8 negative controls rejected).
- `c93a_v2_bridge.json`: Exact rational bridge certificate (SHA-256 `c2885bdbcb49093e486ae7b1d251fd91dae2653c5d9a1f7aba30124b5bda61b2`).
- `cert_93a.json`: Unchanged pinned Sonny 3,267-pair witness (SHA-256 `470baf14133a9b2e20428ab8b6d5bbf9dd619fb81d7f9bb0300d320ade434cd2`).

## Verification

```bash
python3 -W error verify_c93a_v2.py
```

Exits `0` with `0` warnings in ~9.2s, `0` floats, and `8/8` negative controls rejected.
