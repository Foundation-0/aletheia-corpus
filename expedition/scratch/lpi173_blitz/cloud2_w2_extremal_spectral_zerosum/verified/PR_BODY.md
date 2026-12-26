## Summary

Adds `studies/rectangular-davenport-spectrum/` containing a complete end-to-end `Init`-only Lean 4.36.0 formalization and exact-integer Python verification oracle for the three-support Davenport constant and near-extremal length spectrum of centered integer rectangles $R = ([-m, m] \times [-n, n]) \cap \mathbb{Z}^2$ with $2 \le m \le n$.

Let
$$A(m, n) = \{(i, j) \in \mathbb{Z}_{>0}^2 : \gcd(i, m) = \gcd(j, n) = \gcd(2m - i, 2n - j) = 1\}, \qquad \delta(m, n) = \min_{(i, j) \in A(m, n)} ij.$$
We prove:
- **Exact near-extremal spectrum:** every integer $L > 4mn - 2m$ is the length of a minimal zero-sum sequence in $R$ supported on exactly three distinct vectors if and only if $L = 4mn - ij$ for some $(i, j) \in A(m, n)$.
- **Exact extremum:** $D^{(3)}(R) = 4mn - \delta(m, n)$, with $(2m - 1, 1) \in A(m, n)$ ensuring $1 \le \delta(m, n) \le 2m - 1$ and $D^{(3)}(R) \ge 4mn - 2m + 1$.

This extends the square theorem $D^{(3)}([-m, m]^2) = 4m^2 - q(m)$ of Girard–Plagne ([arXiv:2610.16562](https://arxiv.org/abs/2610.16562)) to arbitrary centered rectangles, strictly improving inscribed-square and radius-one strip bounds whenever $m < n$, and showing that non-square rectangles with $\gcd(2m - 1, 2n - 1) = 1$ (including every $n = m + 1$) hit the ceiling $4mn - 1$ that squares never reach.

## Mechanism

Every minimal zero-sum sequence on three distinct vectors in $R$ either has rank $\le 1$ — collapsing to a 1D minimal zero-sum sequence whose length is bounded by $4n - 3 \le 4mn - 2m$ — or has rank $2$, where coordinate sorting and sign reflections normalize it into a positively oriented circuit with $x \le y \le z$ and $u \le w$, and minimality is equivalent to $\gcd(a, b, c) = 1$. Writing $(D_1, D_2, D_3) = g(a, b, c)$, twice the signed triangle area obeys the exact corner identity
$$gL + (z - y)(w - u) = (z - x)(w - v).$$
Above $4mn - 2m$, this locks the full box span $(x, z, v, w) = (-m, m, -n, n)$, forces $g = 1$ and strict corner offsets $i = m - y \ge 1$, $j = n - u \ge 1$, and reduces primitivity $\gcd(n(2m-i), m(2n-j), 4mn-ij) = 1$ identically to $(i, j) \in A(m, n)$.

## Verification

- **Lean 4.36.0 (`Init`-only, zero prose gap):** compiled `RectangularDavenportSpectrum.lean` with `-DwarningAsError=true`; replayed with both `leanchecker -v` and `leanchecker --fresh`. Every stage — collinear exclusion (`collinear_le_threshold`), Bézout primitivity (`minimal3_bezout`), rank-two normalization (`rank2_normalizes_to_circuit`), converse minimality (`circuit_to_minZeroSum3`), Bézout-coprimality equivalence (`test_iff_spectrumTest`), determinant band (`band`), full spectrum (`spectrum_above_threshold`), and exact extremum (`exact_davenport_three_support`) — is kernel-verified with axioms strictly in `[propext, Classical.choice, Quot.sound]`, zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact Python oracle (`verify_rectangular_davenport.py`):** AST-verified zero `assert` statements and zero floating-point calls or literals; passed byte-identically under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, exhaustively testing all 13,420,684 vector triples across 27 rectangles ($2 \le m \le 7$, $m \le n \le 8$) and rejecting all 208 single-element spectrum perturbations (`27 13420684 208`).
- **Checksums:** `SHA256SUMS` included and verified.

## Files Added

- `studies/rectangular-davenport-spectrum/README.md`
- `studies/rectangular-davenport-spectrum/RectangularDavenportSpectrum.lean`
- `studies/rectangular-davenport-spectrum/verify_rectangular_davenport.py`
- `studies/rectangular-davenport-spectrum/HEADLINER_ENTRY.json`
- `studies/rectangular-davenport-spectrum/SHA256SUMS`
