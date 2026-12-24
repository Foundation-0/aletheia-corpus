# Historical exact operators
PR https://github.com/Foundation-0/hist0ria/pull/7 · commit `210d1ebef9ec28d7cba895eae07c2b8c08552328`
CI [Offline verification](https://github.com/Foundation-0/hist0ria/actions/runs/49033767113) — PASS 3/3 on this SHA including ASan + UBSan. PR open and mergeable.
CPU only, WEIGHTS=0. i9-11900H, GCC 16.2.1, C11 -O3 -Wall -Wextra -Werror, contraction off. Three runs of five warm batches per clock.
All three isolated Python modes passed. ASan + UBSan clean. Sanitised local RSS ≤ 221,152 KiB (runner + largest child).
Fraction payload SHA-256 `23fd2e070f579829ccd7ed9fc4529023b59631828c4c3f63dffaa53841054014`.

| Sine, 100,000 per interface | ns/eval | cycles | max abs ≤ | binary64 ULP | indexed bytes |
|---|---:|---:|---:|---:|---:|
| Given sine, cubic / asin then sin | 28.62 / 7.98 | 112 / 30 | 1.187e−19 / 1.611e−17 | 433 / 2 | 0 / — |
| Radians, cubic / direct fixed | 62.65 / 18.17 | 230 / 70 | 4.715e−18 / 5.824e−18 | 547 / 547 | 0 / 0 |
| CORDIC32 / 64 | 53.26 / 111.40 | 212 / 447 | 1.289e−8 / 5.113e−18 | 468081943292 / 412 | 124 / 504 |
| Scalar / vector libm | 6.33 / 3.23 | 24 / 12 | 5.577e−17 / 3.394e−16 | 1 / 3 | — |

| Mirror, 10,000 apertures | ns/scene | wrong counts | missing / extra | max rad on matched counts |
|---|---:|---:|---:|---:|
| GMP / filtered | 3500 / 2624 | 0 / 0 | 0 / 0 each | ≤ 2⁻⁵⁵ |
| Ferrari | 112 | 4409 | 3112 / 3106 | 3.710e−4 |
| Damped Newton | 257 | 2438 | 1155 / 1292 | 1.076e−8 |
| Companion QR | 2409 | 2522 | 1230 / 1322 | 2.215e−8 |

Exact centre signs 0/10,000 wrong. Binary64 reversed 9 and lost 2,429 zeros. Newton passed all 2,500 grazing scenes. Fold split supplied. Hosted QR missed 2,518 counts.

| Eight-op atan or 10,000-step rotation | ns/eval or step | endpoint error or signed drift | grid max error or radius (rad) |
|---|---:|---:|---:|
| R1 / R2 / R3 | 0.638 / 0.634 / 0.639 | 2.065e−3 / 1.874e−4 / 3.231e−5 | 2.826e−3 / 3.605e−3 / 3.521e−3 |
| Chebyshev / polynomial Remez | 0.651 / 0.679 | 6.998e−5 / 8.137e−5 | 9.188e−5 / 8.137e−5 |
| Padé / rational Remez | 0.679 / 0.674 | 1.084e−3 / 4.309e−6 | 1.084e−3 / 4.309e−6 |
| 60 regular / uniform 60 / uniform 64 | 4858 / 2.233 / 2.236 | 0 / +5.070e−13 / −1.443e−15 | 0.103941 / 0.052360 / 0.049087 |
| Same angle binary64 / normalised | 2.229 / 2.476 | −3.856e−13 / +1.203e−16 | — |

PR opened in about 13 minutes. Hosted runner queue and checks brought elapsed time to about 23 minutes.

Exact signs preserve contact. The cubic buys absolute precision. Orders 3, 5 and 7 hold at one. Rational Remez wins across the interval. Zero drift costs 162,535 denominator bits.
