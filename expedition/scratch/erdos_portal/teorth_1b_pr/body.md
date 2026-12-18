Both ends of the interval for Erdős minimum overlap improve to

$$0.380683413 < C_{1b} < 0.380854886788634912.$$

The [lower bound](https://github.com/Foundation-0/math0/tree/4b53d42b35128ee8666859c6c12f44403a685fad/teorth_c1b/lower) increases by $0.00000024699988$ over [NW2026L2]. The same 149 Fourier guards suffice. Four consecutive samples give a cubic on each cell. Its Bernstein basis is nonnegative and each basis function integrates to one quarter on the unit interval, so averaging the positive parts of its coefficients bounds the integral of the positive part. The interpolation error scales with the fourth power of the cell width. The comparison still pays for the cellwise lift at $0.380685$.

Of the 59,041 starting boxes, 144 needed just a change of row and 19 needed subdivision. Two implementations checked the full cover and positive margins on all 62,882 leaves. The second also checked all 844 pivots by integer elimination.

The [upper witness](https://github.com/Foundation-0/math0/tree/4b53d42b35128ee8666859c6c12f44403a685fad/teorth_c1b/upper) changes 157,649 heights of Devin Wright’s [NW2026H3] at fixed mass. On the same $N=7{,}012{,}352$ cells with $D=2^{53}$, its exact overlap is

$$\frac{108335997260102918662185122852675529149}{284454791097971996801414710899993739264}.$$

This is about $3.18948\times10^{-16}$ below Wright’s exact quotient. Integer multiplication and a separate five-prime transform checked all 14,024,703 interior shifts. Both found the unique maximum at $k=-726642$ for $g(t+2k/N)$. Linear interpolation gives the continuous maximum.

No other open PR modifies the 1b page. AI assisted with the search, proofs, verification and submission text. The computational checks were automated.
