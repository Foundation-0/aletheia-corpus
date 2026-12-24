# Erdős–Purdy conjecture

**Lean status:** partial. A point-transitive abelian action gives a block size of multiplicity at least the number of points. The projective-plane and other design estimates remain written. [Lean source](../../lean/Conjectures/PurdyAbelian.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#purdyabelian)

In a nontrivial pairwise balanced design on $`v`$ points with a point-transitive abelian automorphism group, at least $`v`$ blocks have one size. A power improvement over the square-root lower bound also holds for finite noncollinear point sets in a projective plane over any field. For $`O(v)`$ blocks cut from boundedly many quadratic layers in large characteristic, a size occurs $`\Omega(v^{3/4})`$ times on any positive-density point set, and $`\Omega(v)`$ times on full rows of positive density.

**External Lean proof.** [@kaiyue’s Lean proof](https://prove2.me/submissions/9afefaa8-54c5-4913-a3ba-7487328c4911) covers the transitive abelian action theorem. Other design questions have different hypotheses. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

The abelian bound is attained by the Fano plane. For unrestricted finite linear spaces, it remains open whether every sufficiently large order admits a design with maximum block-size multiplicity of order the square root of the number of points. [Erdős and Purdy, §2](https://users.renyi.hu/~p_erdos/1978-42.pdf)

## Proofs

- [Quadratic layers on arbitrary dense subsets](quadratic-subsets.md). One layer recovers all but $`O(q)`$ of its intersections as whole blocks. [Joint projections](quadratic-projections.md) · [Audit and checks](quadratic-audit.md)

- [Polynomial graphs on full rows](polynomial-layers.md). The proof also handles quadratics in every characteristic under vertical translation symmetry.
- [Stability for transversal designs](template-rigidity.md) and [scope, examples and audit](polynomial-audit.md)

- [Transitive designs and the sharp abelian bound](regularity.md)
- [The power gap over arbitrary fields](field-obstruction.md)
- [Finite subfields from small projections](small-projections.md)
- [Prime-order planes](prime-planes.md)
- [Limiting block-size distribution](profiles.md)
- [Restriction to prescribed orders](restriction.md)
- [Averaging block-size counts](windows.md)
- [Point-symmetry obstruction](symmetry.md)
- [Original formulations and preceding bounds](PROOF.md)

**Reproducible check.** Direction energies and finite subplane incidences. Run `python3 results/erdos-block-size-multiplicity/check_field.py` from the repository root. [Verifier](check_field.py)

The [polynomial checker](check_polynomial_layers.py) tests the line estimates, tangent identities and two examples. Run `python3 results/erdos-block-size-multiplicity/check_polynomial_layers.py` from the repository root. The asymptotic results have written proofs.

For the dense-set extension, run `python3 results/erdos-block-size-multiplicity/check_quadratic_subsets.py` to [check the shear and projection identities](check_quadratic_subsets.py).

**Review record.** Independent proof review is pending. [Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/780) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/17fbd24838da0aff7b8081d6338b5e03d601893b/research/erdos-block-size-multiplicity).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and [the specific proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-block-size-multiplicity/regularity.md).
