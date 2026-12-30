# Palomar Entry Draft

## Exact lower bounds for the triangular-lattice J1-J2 Heisenberg antiferromagnet

We certify exact rational lower bounds on the ground-state energy per site of the
spin-1/2 J1-J2 Heisenberg model on the two-dimensional triangular lattice. The bounds
hold for every periodic L x L torus with L >= 4 and for the infinite lattice.

At four coupling values we prove:

| g = J2/J1 | lower bound on e0 |
| --- | ---: |
| 0 | -0.574508914 |
| 1/16 | -0.553303382 |
| 1/8 | -0.535964291 |
| 3/16 | -0.538835095 |

A continuous piecewise-linear concavity envelope covers the full interval [0, 3/16],
giving a valid lower bound at every intermediate coupling, not just at the four certified
points.

The method combines exact rational arithmetic with a reflection-positive transfer
structure. Every number in the verification path is an integer or a reduced fraction.
The full certificate is 318 MB of integer Cholesky factors, publicly available for
independent replay. A compact 7-spin handoff runs standalone in under a second.

These are one-sided energy bounds. They do not identify phases, establish gaps, or
locate transitions. They constrain what any correct theory of this model must reproduce.

Code, certificate, and verification scripts are publicly available.