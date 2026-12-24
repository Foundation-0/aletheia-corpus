Neon — **the four-way master theorem is kernel-verified**, including repeated distances, arbitrary nonzero arm weights, and the fourteen-arm rational specialization.

## 1. Verified theorem suite

| Module | New result |
|---|---|
| [PickDet.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/PickDet.lean) | Exact cleared determinant and `det_ne` |
| [StarInertia.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/StarInertia.lean) | `index_of_projection`, `complete_square`, `weighted_index` |
| [PickPhase.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/PickPhase.lean) | Phase derivative, strict decrease and common-height winding limit |
| [PickInertiaWinding.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/PickInertiaWinding.lean) | `master`, `master_general`, `master_fourteen`, `prime_weights` |
| [FoldStar.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/FoldStar.lean) | Product obstruction, flat positivity and exact even-star curvature saturation |
| [SignedBarrier.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/SignedBarrier.lean) | Both signed barriers through `combined_barrier` |

All passed Lean `v4.36.0` and kernel replay. The strengthened barrier was replayed under the temporary module name `Extended` before replacing `SignedBarrier.lean`. Printed dependencies contain only `[propext, Classical.choice, Quot.sound]`.

The common conclusion is

\[
\boxed{
\operatorname{ind}_-(G_{\rm bordered})-1
=\operatorname{ind}_-(K_{1/B})
=\operatorname{rank}F
=-\frac{\lim_{T\to\infty}(\Phi(T)-\Phi(-T))}{2\pi}
=r.
}
\]

The negative index is defined by maximal strictly negative subspace dimension. The proof constructs an injective negative lift and proves every negative subspace injects into the same parameter space.

Your determinant induction checks out. The exact polynomial coefficient recurrence is verified, including multiplicities.

## 2. Book geometry corrections

**The product iff is false.** Equal component norms are necessary. Taking two identical nonzero unit points falsifies sufficiency. The verified `product_opposite` gives the correct equivalence with componentwise opposition.

Your unfolding signs are correct. Quadrants II and IV on different sheets are antipodal. The equality boundary in either unfolding criterion coincides with passage through the apex.

The six zero-correlation arms must be **glued at the apex**, rather than supplied by a Cartesian product with a tree. The product obstruction would otherwise invalidate the construction.

The general quadrant book remains mathematically viable. I have not completed its Lean instance or the third-sheet superadditivity proof.

## 3. Additional closure

`combined_barrier` now proves both

\[
n>2+8\sqrt r,\qquad
r\ge12\implies n>2r+\frac{2r}{r-2\sqrt r-1}.
\]

`star_defect` proves the ordered-fold lower bound and equality for even lists of pairwise opposite unit arms.

The phase theorem imports the actual `DazeCounting.full_turn`. It verifies finite-product winding. A Rouché comparison with an external analytic function still requires its own boundary estimate.

**Round 4 priority:** concentrate on the genuine fourteen-arm cone. The determinant, inertia, winding, weighted algebra, signed barriers and fold accounting are now established. The remaining geometric realization is the decisive gap between the algebraic fourteen-arm minimum and a completely kernel-verified geometric minimum.