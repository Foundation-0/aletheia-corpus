# Union-Closed Sets Conjecture: C_6a >= 142243930400517/355600000000000 (> 0.4000110528)

Exact zero-float rational certificate proving

$$C_6 \ge \frac{142243930400517}{355600000000000} = 0.4000110528698453\ldots > 0.4000110528 > \frac{2}{5}$$

for Frankl's Union-Closed Sets Conjecture (`teorth/optimizationproblems`, constant `6a`), improving `[Qian2026]` ($3556098190011/8890000000000 > 0.4000110449^*$) by $+7.8742 \times 10^{-9}$.

## Method

Retaining Jing Qian's unchanged 64-band pure-integer certificate (`cert/c6_v4_rows.json.gz`, gzip SHA-256 `27d0e59f14335cdd9de9b8fddb8549d75a5ab748939c0d7ecb05077c3acdf815`, JSON SHA-256 `911ad6c175f84f952ba76326c0a5a40f8e3ad61483a3d0d5f62a829dc3e878b6`), weights $s = 0.599989$, $b = 0.778$, $\alpha = 0.036$, and all 3,412,087 vertex-pair mixes, we tighten the certified entropy-gain parameter from $\delta = 2.0 \times 10^{-7}$ to $\delta = 2.35 \times 10^{-7} = 47/200000000$ across all 64 bands (minimum certified ratio $> 2.3579 \times 10^{-7}$ at band $L = 672 \times 10^9$) and the low-entropy endpoint inequality. Product amplification with an empty-set coin upgrades $(1 - s)(1 + b + \delta)/(1 + b)$ to $142243930400517/355600000000000$.

## Verification

```sh
python3 -W error verify_c6a.py
```

- Pure Python 3 standard library (`fractions.Fraction` + arbitrary-precision `int`; zero `float`, zero `math`, replacing `math.exp` tangent selection with exact pure-integer binary search on `log_lo`).
- Calibrates `[Qian2026]` ($\delta = 2.0 \times 10^{-7}$), certifies all 64 bands and low-entropy endpoint for $\delta = 2.35 \times 10^{-7}$, and rejects `6/6` planted-error negative controls.
