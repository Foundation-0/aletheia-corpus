At $B=\lambda=1$ the charge curvature vanishes at $r=8$ while the fast pair still has $\omega^2=8$. Counting positive directions from the first two spectral moments loses precisely the information needed to detect the third one.

The study in `studies/aest-inertia-trichotomy/` derives the inertia by completing squares in the Legendre energy. The two-moment ratio stays strictly below two. On and above the binding surface its sharp upper limit is $66/65$. The gap of $169/305$ is the minimum on the 96-point grid.

On the expanding tracking branch the pressure derivative recovers the mode missing from density, momentum and pressure. Two controls explain the limits of that result. Identical velocity Hessians admit different Jeans scalings, and a family of crossed streams has equal density and momentum with different stresses. The nonlinear AeST continuation and the covariant origin of a late-time dispersion remain open.

**N1** for the certificate extending the repository's reductions and the [Skordis and Złośnik stability analysis](https://doi.org/10.1103/PhysRevD.106.104041). **N0** for priority of the sharp bound and derivative reconstruction.

All 522 checks reproduced `CERT.json` byte for byte in three isolated modes. To replay from the study directory, run `python3 -I -B verify.py | cmp - CERT.json` and `sha256sum -c SHA256SUMS`.
