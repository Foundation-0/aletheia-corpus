# Finite operator convergence · Verification receipt

The [proof](GRAND_META_CONVERGENCE_THEOREMS.md) gives the optimal residual rank, a sharp two-sided product count, six dossier reductions, five reopen gates and five ranked next moves.
The [T1–T4 sieve](RECURSIVE_WHY_PEEL_META_CONVERGENCE.md) and [independent audit](GRAND_META_CONVERGENCE_AUDIT.md) record the matched failures and scope limits.
Both standalone verifiers use standard-library integers and rational numbers. No bare assertions or inexact numeric literals were found.
Run each file with `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
All six runs exited 0 with 0 B stderr, byte-identical stdout per program and `PYCACHE=0`.

| Program | Stdout bytes | Stdout SHA-256 |
|---|---:|---|
| `verify_grand_meta_convergence.py` | 797 | `77e4805a7a19041c3ca8a0dee2046bca26578876d71b4b2b448dbbb4a7b5921e` |
| `verify_grand_meta_convergence_independent.py` | 1016 | `26effce68d84f7aa256ab581adcc66761ebfb9a534770f17e41f295c98f108f9` |

The primary checks include 1,200 optimizer cases, 4,320 damping decisions, 56 Stein systems, 4,096 entropy leaves and 64 quartic pairs.
`NO_FORCED_LINK` applies to global arithmetic, PDE transfer, hardware speed or trained quality. No Lean build or device run was performed.
Run `sha256sum -c SHA256SUMS.txt` here to check both scripts, the theorem, sieve, audit and this receipt.

