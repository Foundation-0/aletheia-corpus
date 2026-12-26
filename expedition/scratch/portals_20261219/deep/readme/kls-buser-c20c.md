# Sharp Spectral-Weighted Buser Transfer and KLS Constant Upper Bound ($C_{20c} < 5.8983$)

Self-contained zero-float pure-stdlib verifier certifying a $K = 9$ exact rational spectral-weighted Buser transfer certificate for all log-concave / $\mathrm{RCD}(0,\infty)$ probability measures:

$$\psi_\mu^2 \le \frac{I(w)^2}{\pi} C_P(\mu) < 2.5190\,C_P(\mu)$$

(exact certified transfer factor $< 2.5189885$, improving `[Iqb2026r]`'s $K = 5$ factor $2.51947159 < 2.5195$ by $> 4.83 \times 10^{-4}$).

Immediate KLS constant corollaries ($C_{20c} = \sup_{n \ge 1} \psi_n$):
- With `[BK2026]` ($C_P \le 25$): $C_{20c} < 7.9357^*$ (vs $7.9365^*$)
- With `[Du2026-20c]` ($C_P \le 29619/2000$): $C_{20c} < 6.1078^*$ (vs $6.1085^*$)
- With Zhao's `KLS14` ($C_P \le 13810833/10^6$): $C_{20c} < 5.8983^*$ (vs $5.8989^*$)

## Reproduce

```bash
python3 -W error verify_c20c.py
```

Uses 100% pure-integer outward-rounded interval arithmetic at scale $10^{36}$ (zero floats, zero `math` imports), adaptive secant-curvature bisection on $[1, 23006]$, exact tail certification on $[23006, \infty)$, and refuses $6/6$ planted-error negative controls.
