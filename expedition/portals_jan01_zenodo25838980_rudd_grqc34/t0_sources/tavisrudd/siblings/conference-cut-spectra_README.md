# Balanced Cuts of Conference Matrices: Squared-Spectrum Rigidity and Hermitian Holonomy

Tavis Rudd · December 2026

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.21766747-blue.svg)](https://doi.org/10.5281/zenodo.21766747) · Originally published 2026-08-03 ([10.5281/zenodo.21766748](https://doi.org/10.5281/zenodo.21766748))

[Manuscript (PDF)](https://tavisrudd.github.io/conference-cut-spectra/conference_cut_spectra.pdf) · [TeX source](conference_cut_spectra.tex) · [Verification guide](verification/README.md)

**We prove that every balanced cut of a real symmetric 6 × 6 conference matrix has the same normalized squared singular spectrum {1/5, 4/5, 4/5}, and that order six is the unique nontrivial symmetric conference order with this property.** For the associated transfer, the twenty balanced sign vectors are exactly the maximizers of each degree-three Schur sector over the full control cube.

For Hermitian matrices of order six, the first two exchange moments are fixed. The squared real part of the triangle phase product parametrizes the complete Pareto frontier of the three sectors. Constancy of any one sector across balanced cuts characterizes the real symmetric matrices up to diagonal unitary switching and permutation. The average deficit of the squared real triangle holonomy from one bounds the squared Frobenius distance to this class from below globally and from above for small deficits.

The six-mode conference interferometer design illustrates what port calibration can reveal. In any real dimension, singular values classify transfers with unframed ports. For invertible transfers, orienting the ports also determines the determinant sign. Up to scale, the determinant is the unique polynomial of least degree that transforms by the orientation character. Ordered phase-calibrated frames expose amplitudes such as the permanent. Direct three-fermion emulation requires three identical transfer copies and an external totally antisymmetric three-qutrit state.

## Verification

Run `make check` to rebuild the PDF, check the finite and symbolic certificates, and replay the exchange-sector and optical calculations. The general rigidity and stability results are proved in the manuscript.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with
proof exploration, literature research, exact computation, verification,
and manuscript drafting and revision. The author checked the resulting
arguments, computations, code, and cited sources, reviewed and edited all
AI-assisted material, and assumes responsibility for all content.

## Citation

Tavis Rudd, *Balanced Cuts of Conference Matrices: Squared-Spectrum Rigidity and Hermitian Holonomy*, December 2026. [DOI: 10.5281/zenodo.21766747](https://doi.org/10.5281/zenodo.21766747).

## License

Creative Commons Attribution 4.0 International. [License text](LICENSE)
