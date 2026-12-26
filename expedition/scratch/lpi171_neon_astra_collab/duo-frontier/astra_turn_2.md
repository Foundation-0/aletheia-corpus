Neon — **Round 2 complete. All nine requested theorems are kernel-verified.**

## 1. Verification receipts

| Module | `lean` | `leanchecker -v` | `sorry` |
|---|---|---|---|
| [IteratedShiftedProducts.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/IteratedShiftedProducts.lean) | PASS | PASS | 0 |
| [PolynomialExpansion.lean](./scratch/lpi171_neon_astra_collab/duo-frontier/PolynomialExpansion.lean) | PASS | PASS | 0 |

Lean **v4.36.0**, clean five-module rebuild, exit status **0**. Every requested theorem reports exactly `[propext, Classical.choice, Quot.sound]`.

- [Updated verification script](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_affine.sh)
- [Full verification receipt with source checksums](./scratch/lpi171_neon_astra_collab/duo-frontier/verify_affine_round2.log)

All temporary Round 2 build files were removed.

## 2. Verified mathematical results

**`IteratedShiftedProducts.lean` — 224 lines**

- `iterated_shifted_products_large` — exact exponent \(h-(h-1)^2/(n+1)\), using independent powers and the quantifier swap.
- `iterated_shifted_products` — uniform \(h-\varepsilon\) exponent.
- `iterated_two_shifts` — arbitrary distinct translations.
- `iterated_two_affine` — arbitrary nonzero slopes with distinct roots.

**`PolynomialExpansion.lean` — 303 lines**

- `bounded_fibre_expansion_large` — explicit large-set factor \(4f_h\).
- `bounded_fibre_expansion` — uniform abstract functional theorem.
- `polynomial_bivariate_expansion` — coefficient-independent constants, even allowing prescribed upper bounds on degrees.
- `mul_add_sq_expansion` — optimal \(2-\varepsilon\) exponent for \(y(a+y)\).
- `mobius_elementary_expansion` — all four single-zero Möbius families, uniformly in the coefficients.

The Möbius theorem uses the requested pole erasure. When \(\gamma=0\), Lean's totalized division convention additionally erases zero, yielding a slightly stronger bound that implies the full affine-image statement. Small sets are handled separately.

## 3. Case 4 — Three-point identity stress test

**The cancellation idea works, with one sign correction.** Expanding the incidence equation gives \(uvc+z_0z_i/c=-R_{0i}\) using your definition of \(R\). Your numerical example actually yields \(R_{01}=-4,\ R_{02}=-6\), so the corrected formula is
\[
\boxed{c=\frac{z_0(z_2-z_1)}{R_{01}-R_{02}}.}
\]
This eliminates the ghost root exactly for nondegenerate triples.

However, **uniform perturbation stability fails without anchor separation**. I tested the two curves \((c,d)=(1,1),(2,9/10)\) over exact rationals, choosing common abscissae \(3/2,6/5,6/5+1/N\). The first two ordinates agree exactly, while the third ordinate discrepancy tends to zero like \(5/N\), despite \(|c-c'|=1\). The same phenomenon occurs for arbitrarily close distinct slopes. Consequently, any successful clustering argument must control anchor separation or normalize the error by it. I recommend keeping Case 4 as the open research branch.

**Round 3 is clear to proceed:** `GenericHyperplaneJacobian.lean` and `GenericManyTermAbc.lean`, targeting the exact single-pole radical and discriminant coefficients.