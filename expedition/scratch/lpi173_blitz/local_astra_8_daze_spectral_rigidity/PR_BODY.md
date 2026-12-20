## When does a change of pitch move a zero off the circle?

A seven-site Jacobi loop keeps determinant one and the rectified helicoid keeps the same area element. At both ends of the deformation the trace is $1/4$. Halfway through, the roots are $4$ and $1/4$.

The trace is $1/4+16s(1-s)$ with $s=a^2/(16+a^2)$. Both zeros leave the circle precisely when $16<7a^2$ and $a^2<112$. Rescaling the two arcs gives the same excursion at any nonzero rational tilt.

## The test

For arbitrary unimodular arcs, clear the two gaps $2\pm\operatorname{tr}M_s$ as quadratic forms in $R^2,a^2$. A form with coefficients $\alpha,\beta,\gamma$ passes exactly when both endpoints are nonnegative and either $\beta\ge0$ or $\beta^2\le4\alpha\gamma$. Both forms must pass. The proof recovers the limiting endpoint from finite pitches alone.

For two Cayley rotations labelled by $p,q$, this reduces to $pq\,s^2\le(pq-1)^2$. At a common shear the smallest product decides the whole list. Each failing block contributes exactly two off-circle zeros, counted with multiplicity.

The same shear gives an exact quadratic-order defect for the Pascal–Fibonacci norm. For a finite prime translation, the Euler denominator attains its minimum modulus precisely at a simultaneous phase return. The results concern finite transfers and finite products. Identifying an arithmetic zero divisor would require a separate argument.

## Verification

The [study](studies/spectral-online-conservation/README.md) contains nine pure `Init` modules for Lean 4.36.0. All 100 theorems passed individual dependency checks and both kernel replays. A separate exact calculation counts roots by Sturm division and checks the geometry and the prime products. All three isolated runs produced identical output for 47,035 checks, including 19 negative controls.

Run `./check.sh` in `studies/spectral-online-conservation/` to reproduce the checks.
