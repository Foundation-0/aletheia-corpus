# Seven certified lower bounds for weight seven

All seven codes exceed the [Brouwer table](https://aeb.win.tue.nl/codes/Andw.html#d8) checked on 27 December 2026. The results establish lower bounds. Optimality remains open.

| Cell | Published lower | Certified lower | Gain | Lean theorem |
|---|---:|---:|---:|---|
| A(37,8,7) | 918 | 924 | 6 | `Records.A37_8_7` |
| A(38,8,7) | 1080 | 1099 | 19 | `Records.A38_8_7` |
| A(39,8,7) | 1266 | 1308 | 42 | `Records.A39_8_7` |
| A(40,8,7) | 1512 | 1561 | 49 | `Records.A40_8_7` |
| A(41,8,7) | 1851 | 1861 | 10 | `Records.A41_8_7` |
| A(42,8,7) | 2109 | 2181 | 72 | `Records.A42_8_7` |
| A(43,8,7) | 2250 | 2297 | 47 | `Records.A43_8_7` |

Direct shortening of the public length 41 seed already gives 1,278 and 1,542 at lengths 39 and 40. The new codes improve those comparisons by 30 and 19 words respectively.

Lean 4.37.1 imported only `Init`. All seven theorems have zero axioms. Both `lake build` and `lake env "$HOME/.local/bin/leanchecker" --fresh Records` returned 0. The C++ replay reproduced all 11,231 words byte for byte.

The two independent Python verifiers each checked 9,847,111 pairs per mode. All six runs passed under `-I -B`, `-I -O -B` and `-I -B -W error`. All 36 damaged inputs were rejected.

The spherical codes beat scalar signs in all 28 fixed budget tests. At equal target mean rate, they beat the entropy scalar encoder in seven Gaussian tests and lost all seven Laplace tests.

The strict prose gate `verify_apros_gate.py --dupes --strict` returned 0 with zero failures and zero warnings for README, FINDINGS and REPORT. All 32 entries in `SHA256SUMS` passed in the [package](deliverable/README.md) and after extracting the [archive](deliverable.tar.gz).
