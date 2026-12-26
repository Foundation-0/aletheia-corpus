# AeST inertia and the information needed for closure

At $B=\lambda=1$ the reduced energy loses a direction at $r=8$ while
the fast oscillator still has $\omega^2=8$. What changes sign is the
curvature left after minimising over the fast pair at fixed charge.

For $r>0$, $0<B<2$ and $\lambda\ge-1/2$, put
$S=(2-B)r\lambda-4(1+\lambda)$. In **positive, negative, zero** order,
the inertia is $(2,1,0)$ below $S=0$, $(2,0,1)$ at equality and
$(3,0,0)$ above. In the repository's canonical coordinates the ratio
$(\mathrm{tr}\,H)^2/\mathrm{tr}(H^2)$ stays below two. Its sharp upper
limit on $S\ge0$ is only $66/65$. Even rounding up therefore misses
the third positive direction throughout $S>0$.

[The proof](ANALYSIS.md) also gives the inverse from density, momentum,
pressure and its derivative on the specified linear expanding branch.
A separate three-stream example shows why density and momentum cannot
determine the stress of arbitrary crossed streams. Deriving a nonlinear
AeST continuation and a covariant late-time dispersion remains open.
[Further tests](FUTURE_BACK_UNLOCKS.md) specify what would distinguish
candidate mechanisms.

## Reproduce the certificate

Run from this directory with Python 3.10 or later. The verifier uses
only the standard library. It checks Laurent polynomial identities
coefficient by coefficient and replays rational witnesses. The sign
arguments and limiting proofs are in the analysis.

```sh
python3 -I -B verify.py | cmp - CERT.json
python3 -I -O -B verify.py | cmp - CERT.json
python3 -I -B -W error verify.py | cmp - CERT.json
sha256sum -c SHA256SUMS
```

The 522 checks include 96 rational triples, 12 crossings sampled on
both sides and at equality, an asymmetric input, a changed energy
sign and two distinct spatial pencils with identical velocity blocks.

## Scope and prior work

**N1** denotes an exact certificate extending the existing
[reduced equations](../../research/robust-spectral-stability-202612/THEORY.md)
and [preparation analysis](../../research/aest-response-gate-20261112/derivation.md).
**N0** applies to priority for the sharp constant and the derivative
reconstruction. No independent novelty claim is made.

[Skordis and Złośnik (2021)](https://arxiv.org/abs/2007.00082)
give the relativistic model. Their [Minkowski stability analysis](https://doi.org/10.1103/PhysRevD.106.104041)
distinguishes the propagating and nonpropagating modes.
[Bataki, Skordis and Złośnik (2024)](https://doi.org/10.1103/PhysRevD.110.044015)
develop the nonlinear Hamiltonian formalism.
