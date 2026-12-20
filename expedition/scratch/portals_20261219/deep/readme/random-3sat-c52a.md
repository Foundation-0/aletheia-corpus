# Random 3-SAT Threshold Lower Bound: C_52a >= 889/250 = 3.556

Exact zero-float certificate proving the random 3-SAT satisfiability threshold satisfies

    C_52a >= 889/250 = 3.556,

improving [Iqb2026p] (711/200 = 3.555) by +0.001 and [HS2003]/[KKL2003] (3.52) by +0.036.

## Method
- One-split two-pool exact free-exterior collapse (Phase-1 D1=124 Poisson-exterior ODE over 190 rounds, Split #1 into conditionally independent uniform pools A and B, Phase-2 D2=349 tau-time ODE over 167 rounds / 370 Perron chunks, pure 2-SAT bicycle endgame, Friedgut sharp-threshold transfer).
- Continuous-time 106-bit directed-rounding interval ODE (`verify_52a_exact.c`, 3,634 Phase-1 steps + 13,668 Phase-2 steps) certifies:
  - Phase-1 max rho_hi = 0.666298 <= 999/1000
  - Split #1 conservation diff in [-3.642e-14, 3.730e-14] (contains 0)
  - Phase-2 max rho_hi = 0.998674 <= 999/1000 (min det(I - M) = 1.8015e-3 >= 1e-6)
  - Endgame pure-2-SAT rho = 0.793704 <= 4/5
- Independent pure-Python stdlib zero-float verifier (`verify_c52a.py`, `int` / `Fraction` only, 0 AST violations, 0.06s, 28.1 MB RSS, 6/6 planted negative controls rejected).

## Verification
```bash
python3 -W error verify_c52a.py
```
- `cert_52a_schedule.json` SHA-256: `a6f515e52e857c7dcc40d3e4b8eac289e1e445876ca8ae42a0cd0c9d6a293df9`
- `cert_52a_perron.json` SHA-256: `0ec898df3cc788dd859575a1fc0265cf519209fdd4fcc7810c38a1a6b3a0a56f`
