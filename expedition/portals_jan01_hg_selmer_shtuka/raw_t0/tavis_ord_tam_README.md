# Tamagawa Factors of Odd Symmetric Powers at Ordinary Primes

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25871722-blue.svg)](https://doi.org/10.5281/zenodo.25871722) · Originally published 2027-01-01 ([10.5281/zenodo.25871723](https://doi.org/10.5281/zenodo.25871723))

Tavis Rudd — January 2027.

## Read the paper

[**Open the paper (PDF) →**](https://tavisrudd.github.io/ordinary-tamagawa/ordinary_tamagawa.pdf)

We compute the local Bloch–Kato factor at an odd prime of good ordinary
reduction for every centrally twisted odd symmetric power of an elliptic
curve. In the symmetric quotient lattice with the Néron monomial measure,
the factor is a product of factorial norms times a power of the prime.
The degree and the residual ordinary representation determine the exponent.
For the fifth power at three, two curves with the same reduction give
factors 9 and 1. For the seventh power the factor can be 1/3. These
examples disprove the good reduction guess of Dummigan and Watkins.

## Overview

The curves y² = x³ + x² + 1 and y² = x³ + x² + 4 have the same reduction
at three. Their local Euler factors agree in every symmetric power.
Doubling a point modulo nine distinguishes the two curves and explains
why the Tamagawa factors of their fifth powers differ.

The formula separates the factorials coming from the exponential
determinant from the integral correction at an anomalous prime.
The proof computes two finite groups and shows that every
coefficient boundary from the quotient lifts to the finite cohomology
of the symmetric power. Corollary 6.4 lists exactly when the factor is one.

## Build

Run `make manuscript` with Nix and flakes enabled. The source is
`ordinary_tamagawa.tex` and the output is `ordinary_tamagawa.pdf`.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with proof
exploration, literature research, exact computation, verification, and
manuscript drafting and revision. The author checked the resulting arguments,
computations, code, and cited sources, reviewed and edited all AI-assisted
material, and assumes responsibility for all content.

## Citation

Tavis Rudd, *Tamagawa Factors of Odd Symmetric Powers at Ordinary Primes*, January 2027, DOI
[10.5281/zenodo.25871722](https://doi.org/10.5281/zenodo.25871722).

## License

The manuscript and accompanying files are licensed under the Creative Commons
Attribution 4.0 International License (CC BY 4.0); see [LICENSE](LICENSE).
