# The Information Revealed by Future Attention Queries

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25503335-blue.svg)](https://doi.org/10.5281/zenodo.25503335) · Originally published 2026-12-21 ([10.5281/zenodo.25503336](https://doi.org/10.5281/zenodo.25503336))

Tavis Rudd · December 2026

[Manuscript (PDF)](https://tavisrudd.github.io/attention-observability/main.pdf) · [TeX source](main.tex) · [Build](#building-the-paper)

## Overview

A weighted average hides the total weight. Append a new record and the distance the average moves gives a clue to that total. How much can we learn if the answers are noisy? Take 4096 old records and 64 appends per copy with squared radius bound R = 1. Under a Euclidean tolerance the factor in the error bound rises from eight to sixty-four when the old values can have full norm instead of zero. These factors describe the rate up to constants before saturation.

## Abstract

Softmax attention returns a weighted average. How accurately can an observer recover the total weight from noisy answers after appending bounded records to fresh copies of a hidden prefix? We prove matching bounds on the worst relative error under a product of conjugate norms. Opposite probe values cancel the old numerator, but the old values still enter the error allowance. For the Euclidean norm at bounded scores, the error grows with the square root of the ratio of prefix length to probe length when the old values vanish. It grows linearly in that ratio when the old values can have full norm, up to saturation. At one fixed query, suppose all old records have zero value and share one unknown weight from a widely separated dictionary. For short lists of probes from that dictionary we determine the exact number of fresh copies needed for identification with adaptive or fixed probes.

## Building the paper

Run `make check` with Nix to verify the annotations and reproduce the PDF.
Run `make update` to rebuild it.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with
proof exploration, literature research, exact computation, verification,
and manuscript drafting and revision. The author checked the resulting
arguments, computations, code, and cited sources, reviewed and edited all
AI-assisted material, and assumes responsibility for all content.

## Citation

Tavis Rudd, *The Information Revealed by Future Attention Queries*, December 2026.

## License

Creative Commons Attribution 4.0 International. [License text](LICENSE)
