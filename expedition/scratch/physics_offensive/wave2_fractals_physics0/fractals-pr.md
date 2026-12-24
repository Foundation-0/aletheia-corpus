At extremal spin with $n=m=1$, both $1$ and $(\sqrt5-1)/2$ solve the leading-order threshold. Only the latter is on the increasing part of the frequency curve. What happens when the two roots come together, and can both ever be rational?

The study gives the discriminant and admissible spin cut, parametrises every rational factorisation and excludes a second rational root modulo 9. It treats irrational horizon coefficients separately. The fold lies outside $m\le n$, so the result concerns the extended cubic. The simulator is unchanged.

There is also a short obstruction for #46. Two five-point sets have identical adjacency polynomials and equal total counts, while their squared counts sum to 20 and 16. This leaves the survey estimator open.

N0. The study cites the physical approximation and uses classical cubic theory. The proofs and exact Python checks are in [the study](https://github.com/Foundation-0/fractals/tree/feat/kerr-superradiance-cubic-caustic/studies/kerr-superradiance-caustic). From that directory run `python3 -I -B verify.py` and `sha256sum -c SHA256SUMS`. All 2,497 checks replayed identically with optimisation and with warnings treated as errors.
