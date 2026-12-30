# Self reflection: exact cuprate t-t'-U Hubbard bounds

First-person technical reflection on the four-point certificate sweep and its
kernel certification. All figures are the verified values from the source
report and ship receipt.

## What worked

Using one shared operator basis for all four values of t' worked well. The 125
orbits were chosen by a single joint pruning of a 150-orbit family solved at
t' = +1/5 and t' = -1/5, so the four certificates are directly comparable and
any difference between them comes from the physics rather than from a
different basis.

The symmetry reduction (translations, the point group of the square, SU(2)
spin, U(1) charge) kept the largest block at 186, which made both the
independent verifier and the kernel proofs tractable.

Building the positivity proof as integer L L^T with positive integer pivots
meant the final certificates contain no floating-point content at all. The
independent verifier could then re-derive 126000 + 51840 operator products and
every Ward identity from the anticommutation relations alone, and three
interpreter modes produced byte-identical output.

## Where exact rounding caused friction

The friction was in the rounding step rather than in the solving. The
semidefinite solution is found in floating point and then rounded to an exact
rational certificate, and getting every LDL^T pivot to be a positive integer
while keeping the bound as high as possible took several passes.

The scale had to be chosen per point (5 * 2^78 for t' = +1/5 and t' = -1/5,
2^80 otherwise) so that the Hamiltonian is integral, and the claimed numerator
is the smallest integer that still passes.

I also had to repair a small number of proof steps in the new diagonal-bond
module when the kernel rejected the first version. The checker functions
themselves were unchanged; the diagonal term entered through one extra call of
the existing step, which limited the blast radius of the repair.

## How the four-point sweep separated physics from basis artifacts

Because all four points share one basis and one method, the ordering of the
bounds across t' reflects the model rather than the numerics. The bounds move
from -0.849445950315 at t' = -1/5 to -0.890289419702 at t' = +1/5, a spread of
about 0.041 per site, while the new t' = 0 bound sits at -0.855754265185.

Concavity of e(t') then turns the four points into a bound on the whole
interval [-1/4, 0].

What the sweep does not do is prove that the true energies differ. Two
different lower bounds do not imply two different energies, and the exact
particle-hole asymmetry I can state is the finite-cluster one on the open 2x2
cluster with 3 electrons: E0(+1/5) < -2.447309654447 < -2.225462227993 <
E0(-1/5).

## Open directions

- Half filling, n = 1. The Mott regime at U = 8 is the natural next target,
  and the particle-hole map puts electron-doped bounds at n = 9/8 within reach
  (for example e(-1/5, 9/8) >= 0.109710580298).

- Larger patches. 3x3 and 4x2 clusters would sharpen the sandwich upper bounds,
  which are currently weak: at t' = -1/5 the 4x2 upper bound is -0.546446
  against a lower bound of -0.849446.

- More operator orbits. The current basis stops at five fermion operators and
  distance 5 from the origin, so better bounds exist within the same framework.

- Tightness. At t' = -1/5 the bound is about 0.104 per site below the best
  numerical estimate, and closing that gap is the main scientific open problem.
