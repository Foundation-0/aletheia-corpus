# Sample Kurtosis, a Calabi–Yau Family, and Thin Monodromy

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25821550-blue.svg)](https://doi.org/10.5281/zenodo.25821550) · Originally published 2026-12-31 ([10.5281/zenodo.25821551](https://doi.org/10.5281/zenodo.25821551))

Tavis Rudd · December 2026 · [PDF](https://tavisrudd.github.io/kurtosis-monodromy/main.pdf)

The exact density of sample kurtosis for n independent normal readings satisfies a linear differential
equation. Continuing its solutions around the singular values gives a group of integral matrices, the
monodromy group. We prove that for n = 6 this group is thin: it is Zariski dense in a symplectic group of rank four
but has infinite index in the integral group, and modulo ±1 it is a free product
ℤ ∗ ℤ ∗ ℤ ∗ ℤ/2. The density is then a period of a family of
Calabi–Yau threefolds whose singular members lie over the Igusa quartic, the Burkhardt quartic and two other
quartics with S₆ symmetry. For n = 7 we prove, with computer assistance, that the group is a cocompact arithmetic
group in O(2,2). For every even n ≥ 8 not divisible by three we prove that it is arithmetic, because two kinds of local minima
of kurtosis give commuting transvections.

## Overview

Take six readings from a normal distribution and compute their kurtosis. Its exact density has four special
values, 1, 3/2, 3 and 21/5. Follow a formula for the density around one of them through complex numbers and it
can come back changed. These changes form a group of four by four integer matrices, which preserve an alternating form.

One can ask how much of the group of all integer matrices preserving that form appears. For six readings it is a vanishingly small
part, although it satisfies no extra polynomial equations. For every even number of readings from eight on that is not
a multiple of three it is almost everything: only finitely many copies are needed to fill the whole group. The same holds for seven
readings, with a symmetric form, after dividing by the solutions that never change.

## Verification

`make -C verification -j4` repeats every computation. See [verification/README.md](verification/README.md).
`make check` rebuilds the PDF and compares it with the committed copy.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with
proof exploration, literature research, exact computation, verification,
and manuscript drafting and revision. The author checked the resulting
arguments, computations, code, and cited sources, reviewed and edited all
AI-assisted material, and assumes responsibility for all content.

## Citation

Tavis Rudd, *Sample Kurtosis, a Calabi–Yau Family, and Thin Monodromy*, December 2026. DOI: [10.5281/zenodo.25821550](https://doi.org/10.5281/zenodo.25821550).

## License

Creative Commons Attribution 4.0 International. See [LICENSE](LICENSE).
