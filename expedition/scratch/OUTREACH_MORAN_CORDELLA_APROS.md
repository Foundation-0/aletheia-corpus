# Email draft

**To** Sean Moran <sean.j.moran@gmail.com> and Francesco Cordella <francesco.cordella@enea.it>

**Subject** Three minima on a convex quadrilateral, the triangle caustic and your simplex argument

Sean, Francesco,

Francesco, seeing our earlier numerical work on three charges cited in [your note](https://doi.org/10.5281/zenodo.25067638) brought me back to a question I’d left there. How much of the uniqueness comes from having three charges, and how much comes from their affine independence? Reading [your joint paper](https://arxiv.org/abs/2612.22234) made it possible to separate the two.

I’ll use α for the power of distance in 1/r^α, twice your exponent.

**Four charges can have three strict minima with all four sites on the hull.** I’d kept finding two until I prescribed a reflected pair of equilibria and solved for the charges at the two poles. It turns out one pole can supply a substantial force with very little curvature, which leaves room for a third well on the axis. We have [exact rational enclosures](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_BOUNDARY.md) at α = 12 and at 12484029160831/2^40 ≈ 11.35415838. The latter is the lowest example we’ve certified. The infimum is lower. I still don’t know whether three are possible at Coulomb. Maxwell’s total count already fails in space, in Kintali’s examples and those of Arathoon, Ball and Kvalheim, but that counts every equilibrium in R³; strict minima of the planar energy at convex sites seem to be a separate question.

**For every nondegenerate triangle the physical critical curve is one smooth oval, and its projective charge image has exactly three ordinary cusps.** At Coulomb this is already in [Kintali’s August preprint](https://shivakintali.github.io/papers/Maxwell3.pdf), by hand, and in [Besevic’s interval-certified proof](https://hexagonmath.org/pdf/2612.01132v2) from last week; the shape function Z in our study is Kintali’s Ξ, and Besevic’s Theorem 3.1 is our Hessian determinant identity at Coulomb. What carries over to every α is the part I found most interesting: the anti-conformality we’d seen at the incentre extends to a one-line orientation identity across the interior, which gives regularity, and the fourth derivative of the power mean in your chord argument gives every contact the same sign, so the winding count goes through for all exponents. The incentre also turns out to be the only zero of Z, so every level of |Z| is a single oval around it. I’ve added both citations to the study ([math0#138](https://github.com/Foundation-0/math0/pull/138)).

I also need to clarify the exponent in the four-dimensional example. **The ten companions on rays towards the edge midpoints occur at α = 2**, the harmonic exponent D − 2, which is one in your notation. The cubic 9t³ − 6t² + 13t − 3 = 0 gives ten points of degree −1 and leaves +6 at the origin. At α = 1 there are only five vertex companions. The [general calculation](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/RIESZ_CLASSIFICATION.md) counts every face ray of the equal-charge regular simplex in every dimension. With j = floor(D/2), the flat origin has index (−1)^(D+j) binom(D,j). In the plane this uses the normalised logarithmic limit.

The [earlier calculations](https://github.com/Foundation-0/math0/blob/2f45c66e8cc6906e65b18f8af6d4c9761106b6c3/studies/riesz-simplex-open-questions/README.md) include the infinitesimal implication from your first proof to Lemma 6.1, the sharp coefficient 1 + r in the curvature bound, and five strict planar minima from five charges at both Coulomb and inverse square.

I wonder whether your chord inequality could control what happens as the pole recedes. For a fixed configuration with three simple logarithmic critical points, all three remain saddles at sufficiently small positive exponents. What I’m missing is a way to make that argument uniform as the charges and geometry vary.

Best,
Ahraz Arifuddin
Foundation-0
