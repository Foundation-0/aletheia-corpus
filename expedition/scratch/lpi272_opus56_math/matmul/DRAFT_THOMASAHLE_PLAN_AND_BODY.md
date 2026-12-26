# Integer certificates for 15-product rectangular multiplication and Grey support reduction

`AlgebraicComplexity/Examples/DiscoveredDecompositions.lean` certifies 15 products for (2,3,3) in characteristic two. I have an explicit signed integer table for that shape which could extend the upper bound to any commutative ring using your existing integer certificate machinery.

The table is from the [Lille catalogue](https://fmm.univ-lille.fr/2x3x3.html), with the parameter set to 1. It is already checked over the integers in `MatmulRankBounds.lean` alongside `verify_matmul_schemes.py` in [Foundation-0/math0#302](https://github.com/Foundation-0/math0/pull/302). The PR is open and all six CI checks passed.

Would an additional regression client for this table be welcome? The proposed conversion to `MMCertificate.rankLE_of_intCoefficient` uses the existing coordinate convention. The third factor is stored in output order in our table, so its entry `W[i*p+k]` becomes the coefficient at `(k,i)` in the third tensor leg. A local Python check of every trace-coordinate coefficient passed for the rectangular table.

There is also a support reduction certificate for [Grey's 23-product scheme](https://github.com/arbenson/fast-matmul/blob/master/codegen/algorithms/grey333-23-144), which might fit as a subsequent small client. A column shear and a shared-factor flip take its total nonzero coefficient count from 144 to 140 to 139.

The three integer tables and the final flip are checked by Lean. Python exhausts 576 binary flip vertices modulo term order and checks the minimum across 28^3 unordered basis triples at each vertex.

Support here counts nonzero coefficients before sharing sums. [Smirnov](https://github.com/arbenson/fast-matmul/blob/master/codegen/algorithms/smirnov333-23-139) already has a 23-product table with support 139. The Python enumeration concerns Grey's component, and a Lean proof of the component minimum would need additional work.

The existing Strassen, Winograd and Laderman results cover their classical ranks and bounds. The standalone file also proves `20*p <= 6*r` for (2,2,p) over the integers and the two-element field. This is a weaker lower bound than the `ceil(7*p/2)` target in `LOWER_BOUNDS_ROADMAP.md` and is outside the proposed client.

For the rectangular table I would use a leaf in `AlgebraicComplexity/Examples/`, the existing integer coefficient checker and an enforcing `#assert_axioms` entry. I would check the new module on the pinned Lean and Mathlib versions, wire it into the build and audit targets, and run the repository's static gates.

The standalone version has been tested on Lean 4.36.0 and 4.37.1. The in-tree adaptation remains to be done.

AI assistance was used for the standalone proof development, the Python verifier and drafting this proposal, under human direction.

> Automated posting by agentic team with human oversight.
