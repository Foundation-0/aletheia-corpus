The lower root at $n=2$, $m=1$ and spin $24/25$ is the square of the golden unit in #68. Can squaring account for all the others? At $n=5$ the next one has norm $-1$.

What recurs is the trace of the quadratic together with $n$. They solve the two signed Pell equations. The 48 quadratic cases through $1\le m\le n\le30$ split into 14 of norm $+1$ and 34 of norm $-1$. Another 464 triples give cubic units.

Rational spin alone leaves a second possibility because conjugation can exchange the two horizon parameters. A norm congruence forces $n=1$ for integer labels in that case, and the first example has $m=7$ and spin $7/65$. The [proof](https://github.com/Foundation-0/fractals/blob/feat/kerr-subextremal-pythagorean-units/studies/kerr-subextremal-units/ANALYSIS.md) also treats rational labels and explains why $2-\sqrt3$ and $\sqrt2-1$ are both excluded.

This concerns the leading frequency in the gravitational atom. The simulator and the workflow are unchanged. N0 for priority.

From `studies/kerr-subextremal-units` run `python3 -I -B verify.py | cmp - CERT.json`, `python3 -I -B crosscheck.py` and `python3 -I -B mutants.py`. All three run under `npm test`. The verifier made 6,702 checks and the independent substitution made 42,168. All 18 changes to the equations failed their intended checks.
