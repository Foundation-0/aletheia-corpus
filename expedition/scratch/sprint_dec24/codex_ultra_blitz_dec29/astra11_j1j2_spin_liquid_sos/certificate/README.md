---
pretty_name: ASTRA-11 square-lattice spin energy certificates
tags:
- mathematical-physics
- exact-arithmetic
- heisenberg-model
---

# ASTRA-11 certificate data

This directory is the complete data payload for the integer verifier. Keep its filenames unchanged. The accompanying lightweight source package contains the analytic report, `verify_j1j2_exact.py`, `angular.py`, `exact_core.py` and `verify_handoff.py`. Pass the path to this directory as the optional argument of `python3 -I -B verify_j1j2_exact.py`.

* `meta.json` records the rational claims, symmetry labels, dimensions, local exchange orbits, factor digests and exact Gram commitments.
* `CERTIFICATE_SHA256SUMS` covers the metadata and 325 binary files. Run `sha256sum -c CERTIFICATE_SHA256SUMS` inside this directory.
* Each binary is a triangular list of signed little-endian 64-bit integers. With zero-based column indices, column \(j\) contains \(j+1\) entries of an upper factor, top to diagonal. The size is \(4n(n+1)\) bytes. A label such as `half_1_-3_-1_1` means the midpoint, total spin 1, standard spatial representation, odd three-row translation, even outer exchange.
* `half`, `square`, and `left` use 105 factors each for \(g=1/2,0,2/5\), respectively. Divide the integer Gram matrices by \(2^{68}\). The ten `local` files certify the 16-spin cluster used for \(3/5\), with an exact diagonally dominant remainder at integer scale \(2^{64}\).

The checker evaluates all matrices locally, with no network, external solver or accelerated device. Read the accompanying report for the proof of passage to every periodic side at least six and to the infinite lattice. The files do not determine a magnetic phase. No public upload is implied by this dataset card.
