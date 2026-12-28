# Constant weight codes, 27 December 2026

The [study](deliverable/README.md) improves 18 upper and five lower bounds over [Brouwer’s table](https://aeb.win.tue.nl/codes/Andw.html). Both endpoints improve at A(46,8,7). Priority beyond the table remains open.

| Bound | Cell | Table | Proved | Lean theorem |
|:--|:--|--:|--:|:--|
| Upper | A(26,8,7) | 371 | 370 | `Upper.A26_8_7` |
| Upper | A(27,8,8) | 1252 | 1248 | `Upper.A27_8_8` |
| Upper | A(29,10,11) | 2036 | 2027 | `Spectral.A29_10_11` |
| Upper | A(30,10,11) | 2924 | 2737 | `Spectral.A30_10_11` |
| Upper | A(30,10,12) | 5008 | 4573 | `Spectral.A30_10_12` |
| Upper | A(31,10,7) | 109 | 102 | `Spectral.A31_10_7` |
| Upper | A(31,10,12) | 7259 | 6924 | `Spectral.A31_10_12` |
| Upper | A(32,10,12) | 10446 | 10088 | `Spectral.A32_10_12` |
| Upper | A(33,10,7) | 146 | 136 | `Spectral.A33_10_7` |
| Upper | A(34,10,8) | 620 | 578 | `Spectral.A34_10_8` |
| Upper | A(37,10,8) | 832 | 831 | `Upper.A37_10_8` |
| Upper | A(39,6,5) | 889 | 888 | `Upper.A39_6_5` |
| Upper | A(40,6,6) | 5926 | 5920 | `Upper.A40_6_6` |
| Upper | A(46,8,7) | 4337 | 4336 | `Upper.A46_8_7` |
| Upper | A(52,8,7) | 7577 | 7576 | `Upper.A52_8_7` |
| Upper | A(55,8,7) | 9617 | 9616 | `Upper.A55_8_7` |
| Upper | A(55,10,7) | 707 | 706 | `Upper.A55_10_7` |
| Upper | A(56,10,8) | 4949 | 4942 | `Upper.A56_10_8` |
| Lower | A(44,8,7) | 2497 | 2498 | `Lower.A44_8_7` |
| Lower | A(45,8,7) | 2577 | 2619 | `Lower.A45_8_7` |
| Lower | A(46,8,7) | 2577 | 2708 | `Lower.A46_8_7` |
| Lower | A(47,8,7) | 2644 | 2786 | `Lower.A47_8_7` |
| Lower | A(53,8,7) | 4319 | 4333 | `Lower.A53_8_7` |

The scan checked 719 numeric upper bounds across four distances. It used exact rational linear programs and counting rules. A full semidefinite search remains open.

Lean 4.37.1 used only `Init`. All `lake build --wfail` runs in the [final log](deliverable/evidence/lean.log) exited 0. Each `leanchecker --fresh` replay exited 0 for `Upper`, `Spectral` and `Lower`.
Fifteen results use no axioms. The eight in `Spectral` use only `propext`, `Classical.choice` and `Quot.sound`.

The C++ verifier and search replay both exited 0. All 14,944 words matched byte for byte. Each verifier checked 23,477,085 pairs.
Python exited 0 in each mode, `-I -B`, `-I -O -B` and `-I -B -W error`. The [log](deliverable/evidence/oracles.log) includes rejection tests.

All 31 entries in `SHA256SUMS` passed `sha256sum -c SHA256SUMS` with exit 0 in the package and the extracted [archive](deliverable.tar.gz).
The README passed `verify_apros_gate.py --dupes --strict` with exit 0, zero failures and zero warnings.
