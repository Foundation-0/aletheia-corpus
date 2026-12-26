# Metric TSP Subtour-LP Integrality Gap Upper Bound ($C_{75a} \le 3/2 - 4.907837 \times 10^{-18}$)

Self-contained zero-float pure-rational verifier certifying an improved upper bound on the metric TSP subtour-LP integrality gap (Tao's constant $C_{75a}$):

$$C_{75a} \le \frac{3}{2} - 4.907837 \times 10^{-18}.$$

This improves on `[Gu2026]` ($3/2 - 4.90 \times 10^{-18*}$, exact rational saving $392029921791 / 80000000157600000077618000000 \approx 4.900374 \times 10^{-18}$) by $+7.463 \times 10^{-21}$ using the exact same `[Son2026]` row-3 parameters and `[Gu2026]` Sections 1-7 proof structure, by tightening:

- hierarchy error cap $d_0 = 139 / 10^{10}$ (satisfying $7H = 1.387036 \times 10^{-8} < d_0$),
- integration horizon $H = 198148 / 10^{14}$,
- exact rational Section 6 charge coefficient $C_6 < 5.004229$ (replacing the rounded $5.1$),
- unrounded exact rational values for $a$, $b_0$, and $k$.

## Reproduce

```bash
python3 -W error verify_c75a.py
```

Uses 100% exact `fractions.Fraction` arithmetic (zero floats, pure Python stdlib), verifies every algebraic inequality of Sections 3-7, and refuses 6/6 planted-error negative controls in under 0.05 seconds.
