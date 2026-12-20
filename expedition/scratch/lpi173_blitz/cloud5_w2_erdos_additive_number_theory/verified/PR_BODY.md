## Summary

Adds `studies/mixed-linear-reciprocal-rado/` containing a standalone `Init`-only Lean 4.36.0 formalization and exact-arithmetic Python certificate verifier for the mixed linear–reciprocal Rado number $F(k, \ell) = f(L_k, U_\ell)$, where red avoids $x_1 + \dots + x_k = y$ and blue avoids $\sum_{i=1}^\ell 1/x_i = 1/y$ (repetitions permitted).

For every $k \ge 4$ and $\ell \ge k^2$:
- **Exact infinite progressions:** whenever $1 \le t \le k - 2$ and $(kt + k - 1) \mid (k - 1)(\ell - t)$, we have $F(k, \ell) = k\ell + k - 1$ (in particular for all $\ell = 1 + (2k - 1)j \ge k^2$).
- **Uniform additive bounds:** $k\ell + k - 1 \le F(k, \ell) \le k\ell + k$ for odd $\ell$, and $k\ell + k - 1 \le F(k, \ell) \le k\ell + 2k$ for even $\ell$.

Compared with the previously known lower bound $k\ell + k - 1$, upper bound $3k\ell$ (Gaiser–Zavhorodko, [arXiv:2612.02949](https://arxiv.org/abs/2612.02949)), and eventual fixed-$k$ upper bound $(k+1)\ell$ (He, [doi:10.5281/zenodo.25029513](https://doi.org/10.5281/zenodo.25029513)), the uniform bound drops the additive error from linear in $\ell$ to $O(k)$ throughout $\ell \ge k^2$, and the sharp progressions improve $(k+1)\ell$ by $\ell - k + 1$.

## Mechanism

Reciprocal splitting on any avoiding two-colouring reaching $k\ell$ forces $1, \dots, k - 1$ red, pinning $k$ blue and $k\ell$ red. Sums of $k - 1$ red integers from $\{1, \dots, k - 1\}$ cover $[k - 1, (k - 1)^2]$, forcing opposite-side blue bands $[k\ell - (k-1)^2, k\ell - (k-1)]$ and $[k\ell + (k-1), \min(n, k\ell + (k-1)^2)]$. Balancing $a$ copies of $L = k\ell - s$ against $\ell - a$ copies of $H = k\ell + q$ at $y = k$ gives $k a (q + s) = q(k\ell - s)$, which forces $s = kt$ at $q = k - 1$ and yields both the divisibility criterion for $F(k,\ell) = k\ell + k - 1$ and the parity-dependent uniform bounds.

## Verification

- **Lean 4.36.0 (`Init`-only):** compiled `MixedLinearReciprocalRado.lean` with `-DwarningAsError=true`; replayed with both `leanchecker -v` and `leanchecker --fresh`. All public theorems (`Mixed.lower`, `Mixed.initial`, `Mixed.finish`, `Mixed.sharp`, `Mixed.near`, `Mixed.progression`) depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, custom axioms, `native_decide`, or `unsafe`.
- **Exact Python oracle (`verify_mixed_rado.py`):** AST-verified zero `assert` statements and zero floating-point calls or literals; passed byte-identically under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, checking 680 uniform-bound certificates, 510 sharp-threshold certificates, and rejecting all 16 negative controls (`bounds 680 sharp 510 rejected 16`).
- **Checksums:** `SHA256SUMS` included and verified.

## Files Added

- `studies/mixed-linear-reciprocal-rado/README.md`
- `studies/mixed-linear-reciprocal-rado/MixedLinearReciprocalRado.lean`
- `studies/mixed-linear-reciprocal-rado/verify_mixed_rado.py`
- `studies/mixed-linear-reciprocal-rado/HEADLINER_ENTRY.json`
- `studies/mixed-linear-reciprocal-rado/SHA256SUMS`
