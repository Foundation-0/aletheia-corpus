# Complex Grothendieck Constant Upper Bound: C_10b < 7024489/5000000 = 1.4048978

Standalone AST-zero-float exact rational and dyadic-2^80 certificate establishing

  C_10b = K_G^C <= 1.404897763517925 < 7024489/5000000 = 1.4048978,

improving on the previous 10-branch upper bound 702449/500000 = 1.404898
(unrounded 1.4048979683) of [Du2026-10b] by -2.05e-7.

## Method

We combine the 10 Lean-proved complex Gaussian rounding branches of [Du2026-10b]
(7 RealRho branches and 3 ZeroQuad branches) with 2 new 3-term RealRho branches:

- RealRho7: P_7(z) = 22/25 - (1/25)z - (2/25)z^7, R = 107/100, B = 96/100, K = 200
- RealRho8: P_8(z) = 22/25 - (1/25)z - (2/25)z^10, R = 105/100, B = 97/100, K = 220

These cancel the dominant uncancelled residual coefficients q_7 (+2.33e-7) and
q_10 (+5.64e-8) in the 10-branch mixture while maintaining |P(z)| <= 1 on |z| <= 1
and Re(z P(z)^2) <= B < 1 on |z| = R.

## Verification

```bash
python3 -W error verify_c10b.py
```

- Pure Python stdlib (`int` + `Fraction`), 0 AST float violations.
- Certifies pi_lo < pi < pi_hi from Machin's formula, verifies all 7 [Du2026-10b]
  RealRho dyadic tables from scratch, certifies both new RealRho sphere covers
  (256 intervals each) and dyadic-2^80 power series, checks exact 12-branch
  convex mixture, and rejects 6/6 planted-error negative controls.
- Runtime: ~1.1s, peak RSS ~22 MB.
- `c10b_cert.json` SHA-256: `b40cfb350c724e240bb4173a15d125e65d7a099fedf036af1c9dcec97af5ba89`.
