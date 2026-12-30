# KrawtchoukZero

`studies/krawtchouk-zero/` adds an `Init`-only Lean 4.37.1 package about the coefficient of `x^k` in `(1-x)^A (1+x)^B`, the coefficient in `Mathoverflow515696.coeff_ne_zero` ([MathOverflow 515696](https://mathoverflow.net/questions/515696/if-2f-1-k-a-ab2-0-for-integers-a-b-k-must-min-a-ab-2k-le8)).

It proves coefficient symmetries, binomial duality, and a polynomial reduction for each offset and parity, with infinite zero families and a finite Thue reduction at offset seven. The full conjecture for `A,m >= 9` remains open; nonvanishing is proved when `choose (A+B) k` is odd.

Write `m = A+B-2*k`. At `m=0` the coefficient vanishes exactly when `A` is odd. At `m=1` there are no zeros. At `m=2` it vanishes exactly when `A=B` is even, with `k=A-1`.

For `A <= k`, Lean proves infinite ordered zero families at `m=3,4,5,6,8` and excludes odd `A` at `m=6`. At `m=7`, Lean reduces ordered zeros to cubic Thue equations with nonzero right sides dividing `23296`.

A Python check verifies `(2,47,21)` and `(3,14,5)`, and an external PARI/GP 2.19.1 replay returns exactly those two ordered triples.

Four standard-library Python scripts replay the bounded searches: an exact oracle box with `9 <= A <= 60`, `A <= B <= 400`, `A <= k`, `m >= 9` (1,673,711 triples), root searches up to `m=3000` and `m=50000`, and curve searches up to `A=10000` and `m=10^7`. All report zero zeros in their stated ranges.

## Verification

| Check | Result |
| --- | --- |
| `lake build --wfail` (Lean 4.37.1) | RC=0 |
| `lake env leanchecker --fresh KrawtchoukZero` | RC=0 |
| `KRAWTCHOUK_AUDIT_ALLOW_CHOICE=1 lake env lean AxiomAudit.lean` | RC=0, 101 source theorems, 344 theorem constants, 412 package constants, axioms `[propext, Quot.sound, Classical.choice]` only |
| `sha256sum -c --strict SHA256SUMS` | 21/21 OK, 0 strays |
| Python oracles in `-I -B`, `-I -O -B`, `-I -B -W error` | 0 failures in all 3 modes |
| Prose gate on `README.md` | 0 failures, 0 warnings |

The Python scripts need only the standard library, except the curve checker which uses SymPy, and share no code with the Lean proofs.

