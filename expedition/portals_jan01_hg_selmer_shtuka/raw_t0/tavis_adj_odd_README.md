# Simultaneous Elliptic Descent for Adjacent Odd Symmetric Powers

Tavis Rudd — December 2026.

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25824231-blue.svg)](https://doi.org/10.5281/zenodo.25824231) · Originally published 2026-12-31 ([10.5281/zenodo.25824232](https://doi.org/10.5281/zenodo.25824232))

Two adjacent odd symmetric powers of the residual representation of an elliptic curve admit a common descent at a supersingular prime. Polynomial interpolation detects the elliptic classes coming from the pair. Reciprocity compares their local condition with the Bloch–Kato condition. For degrees $2k+1$ and $2k-1$ the local cost is $k$. Each independent direction detected by the first $k$ logarithm coefficients on the paired image lowers the resulting upper bound by two. For the fifth and third powers, rank two on three inverse-character coefficients determines both finite localization ranks modulo their first ramification lines. At five we apply the one-coefficient test to the cubic and linear powers of a curve of conductor 162. We prove a rank increase of four over the quadratic intermediate field. Using the Riemann hypothesis for Dedekind zeta functions, we prove that both residual finite Selmer groups vanish. We also study a transfer to a nonsplit torus and prove finiteness of a reconstruction problem at seven for each fixed nonconstant slope.

## Overview

For the fifth and third powers there are two local obstructions. What
can we learn from the first two coefficients of an elliptic logarithm?
On the paired image, rank zero allows the sum of the two Selmer dimensions
to exceed the dimension of that image by two. Rank one forces equality.
Rank two puts the sum two below it.

A third coefficient lets us test the two powers separately. At 29 use
rows 1, 2 and 28 in the inverse character. The test concerns localization
modulo the break-one lines. The global kernels are still unknown.

## Reading the paper

The [manuscript](https://tavisrudd.github.io/adjacent-odd-descent/main.pdf) opens with the bound at 29. Theorem 1.1 compares the two local
conditions. Section 4 gives the separate rank test and the conditional
bound at 29. The signed inequalities in that application remain open.
The forward comparison uses Section 13 of the
[Fano Surfaces of Cubic Threefolds and a Rank-Two Selmer Group for the Symmetric Fifth Power of an Elliptic Curve](https://github.com/tavisrudd/sym5-fano-selmer/tree/v0.19.0).

The seven examples in Section 8 use auxiliary curves over fixed fields.
They certify saturation at seven and one direction in each character.
Each auxiliary curve has a different projective representation from
the curve defining the fields.

Section 9 applies the localization theorem at five to a curve of conductor
162. Two points and their conjugates account for all four new ranks.
A 3-isogeny gives the upper bound, and both inverse projections have
nonzero first logarithm coefficient. The final unit calculation uses
the Dedekind zeta zero theorem and gives zero for both finite Selmer
dimensions.

## Verification

Run `make check` for the manuscript and `bash verification/verify.sh`
for the examples at five and seven. The latter requires PARI/GP 2.17.3. The verification
directory contains the coordinate inputs, checker, output and hash manifest.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with proof
exploration, literature research, exact computation, verification, and
manuscript drafting and revision. The author checked the resulting arguments,
computations, code, and cited sources, reviewed and edited all AI-assisted
material, and assumes responsibility for all content.

## Citation

Tavis Rudd, *Simultaneous Elliptic Descent for Adjacent Odd Symmetric Powers*, December 2026.

## License

The manuscript and accompanying files are licensed under the Creative Commons
Attribution 4.0 International License (CC BY 4.0); see [LICENSE](LICENSE).
