# C_20c (KLS Constant) Upper Bound Reclaim: `< 5.8980219`

## Certified Result

Using a $K = 21$ exact rational spectral-weight certificate (`a = 1/50000`, `w_0 = 2500000117/2500000000`, `U_tail = 1076506`) in the Bakry-Ledoux spectral-weighted Buser transfer framework of [Iqb2026r] and [Tir2026-20c], we certify:

- Spectral integral upper bound: `I(w) <= 2.813010670306`
- Sharp Cheeger-Buser transfer for all log-concave / $\mathrm{RCD}(0,\infty)$ probability measures:
  $$\psi_\mu^2 \le \frac{I(w)^2}{\pi} C_P(\mu) \le 2.5187953704\, C_P(\mu) < 2.5187954\, C_P(\mu)$$
- Immediate KLS constant ($C_{20c} = \sup_{n \ge 1} \psi_n$) upper bounds:
  - With Zhao's Lean-verified `KLS14` ($C_P \le 13810833/10^6$): **`C_20c < 5.8980219`** (`58980219/10^7`, exact upper enclosure `5.898021890473`).
  - With [Du2026-20c] ($C_P \le 29619/2000$): **`C_20c < 6.1076`** (vs `6.1078`).
  - With [BK2026] ($C_P \le 25$): **`C_20c < 7.9354`** (vs `7.9357`).

### Comparison with Prior Bounds

| Reference | Transfer factor $C_{\mathrm{buser}}$ | $C_{20c}$ upper bound (with `KLS14`) | Gain of this record |
| --- | --- | --- | --- |
| [Iqb2026r] ($K=5$) | `< 2.5195` | `< 5.8989` | `-8.781e-4` |
| [Tir2026-20c] ($K=9$, live) | `< 2.5190` | `< 5.8983` | `-2.781e-4` |
| PR #1056 ($K=14$, d3lefts) | `~2.51888` | `< 5.8981209` (`5.898120834899`) | `-9.90e-5` |
| **This record ($K=21$)** | **`< 2.5187954`** | **`< 5.8980219` (`5.898021890473`)** | **baseline** |

## Verification Method

`verify_c20c_v2.py` is a standalone, zero-float, pure-stdlib Python 3 verifier (`fractions.Fraction` and arbitrary-precision `int` only, zero `math`/`numpy`/`scipy` imports, zero floating-point operations anywhere in the script):

1. **Exact square-root and $\pi$ enclosures**: Integer `isqrt_ceil` at $10^{24}$ precision for $\sqrt{a}$ and $1/\sqrt{s_k}$ (each checked by exact rational squaring), combined with the Machin formula for $\pi$.
2. **Exact tail check ($u \ge 1076506$)**: Certifies $w_0(1 - e^{-a U_{\mathrm{tail}}}) \ge 1.0000000463 > 1$ via pure-integer alternating Taylor series at scale $10^{42}$ with outward repeated squaring at scale $10^{36}$.
3. **Complete interval coverage of $[1, 1076506]$**: Adaptive secant-curvature bisection (1,290 leaves, zero gaps) certifies $\Phi_w(u) \ge 1.0000000005 > 1$ everywhere on $[1, 1076506]$.
4. **Negative controls (8/8 refused)**: Overtight $C_{\mathrm{buser}}$ target, overtight `KLS14` target, $w_0 < 1$ tail violation, insufficient $U_{\mathrm{tail}}$, corrupted endpoint atom weight, corrupted interior atom weight, Iqbal's $K=5$ certificate, and prior $K=9$ certificate.

## Replay

```bash
python3 -W error verify_c20c_v2.py
```

Expected exit code: `0` with `"status": "CERTIFIED_PASS"` and `"negative_controls_refused": 8` in ~2.5s.
