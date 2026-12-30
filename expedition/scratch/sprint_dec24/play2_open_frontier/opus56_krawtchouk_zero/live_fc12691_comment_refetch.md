I opened a Lean 4 study, `KrawtchoukZero`, of the coefficient in `Mathoverflow515696.coeff_ne_zero` at `studies/krawtchouk-zero`: [Foundation-0/math0#451](https://github.com/Foundation-0/math0/pull/451).
The package is Init-only Lean 4.37.1 with no outside library.

Write $m=A+B-2k$. Lean proves the coefficient symmetries, binomial duality and a polynomial reduction for each offset and parity.
At $m=0$ the coefficient vanishes exactly when $A$ is odd. At $m=1$ there are no zeros.
At $m=2$ the coefficient vanishes exactly when $A=B$ is even. This case has $k=A-1$.

In the range $A\le k$, Lean proves infinite zero families at $m=3,4,5,6,8$ and excludes odd $A$ at $m=6$.
The family proofs use the linear and conic factors of the corresponding offset polynomials.
The two offset-eight recurrences start at $(19,113,62)$ and $(31,183,103)$.

At $m=7$ Lean reduces ordered zeros to cubic Thue equations with nonzero right sides dividing $23296$.
A pure-Python check verifies $(2,47,21)$ and $(3,14,5)$ in the original coefficient sum.
The external completeness replay uses PARI/GP 2.19.1 and returns exactly those two ordered triples.

The external searches found no zeros in these inclusive ranges.

- Exact oracle box with $9\le A\le60$, $A\le B\le400$, $A\le k$ and $m\ge9$ (1,673,711 triples).
- Root searches with $9\le A\le40$, $9\le m\le3000$, and with $A=8$, $9\le m\le50000$, both for every $k\ge A$.
- Curve searches with $9\le A\le10000$, $9\le m\le20$, and with $A=8$, $9\le m\le10^7$, both for every $k\ge A$.

The full statement for $A,m\ge9$ remains open. Lean proves nonvanishing when $\binom{A+B}{k}$ is odd.

