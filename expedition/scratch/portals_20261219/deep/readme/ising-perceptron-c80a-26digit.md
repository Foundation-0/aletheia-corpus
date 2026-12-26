# Ising Perceptron Capacity Threshold C_80a: 26-Digit Two-Sided Bracket

Pure Python standard-library zero-float certificate establishing the 26-digit
two-sided Gardner root bracket:

```
0.83307859973957923368908689 < alpha* < 0.83307859973957923368908690
```

This tightens the 21-digit two-sided bracket of `[Du2026-80a]`
(`[0.833078599739579233689, 0.833078599739579233690]`) by 5 orders of magnitude
on both sides (`+8.689e-23` on LB, `-9.131e-22` on UB). Identifying `alpha*`
with the Ising perceptron capacity `C_80` relies on `[DS2025]` Prop. 1.3 and
`[Shm2026]` Theorem 1.1.

## Mathematical Method

1. **256-bit outward-rounded integer intervals**: Zero floats, zero external
   libraries (`ast-zero-float-check.py`: 0 violations).
2. **Gaussian tail `Psi(x)`**: Anchored at `x = 20` via exact alternating
   asymptotic series (`m = 48`) and integrated backward on `h = 1/8` panels
   with order-30 Taylor jets of `phi(x)`, self-checking `1/2 in Psi(0)`.
3. **Krauth-Mezard fixed point & Gardner free entropy**: Division-free Riccati
   Taylor jets for `E(x) = phi(x)/Psi(x)` and `tanh(u)` on `[-14, 14]` with
   rigorous interval remainders and explicit analytic tail bounds on `|z| >= 14`.
   Certifies `F(q_lo) > 0`, `F(q_hi) < 0` (IVT fixed point `q in (q_lo, q_hi)`),
   `G(alpha_lo, q, psi) > 0` across the entire fixed-point box, and
   `G(alpha_hi, q, psi) < 0` across the entire fixed-point box.

## Verification

```bash
python3 -W error verify_c80a.py
```

Rejects all 6/6 planted-error negative controls.
