# LPI-157 · Arithmetic and continuum physics

The grounded response at retained taps equals the inverse Brownian Gram. An entropy budget additionally requires a joint PSD certificate.

| Seam | Verdict | Exact result |
|---|---|---|
| 1 · Network | EXACT TRANSFER | 120 chains, 1,434 tap sets, energy 19/2, augmented determinants −1/2, 0, 1/2 |
| 2 · Projection | PARTIAL | Affine SPD 20 = 2 + 18. Bures fails CAT(0) since √82 > 9. AeST signs −, 0, + |
| 3 · Tripod | EXACT TRANSFER | Quadratic form −3, Gram determinant −4, Cayley–Menger 4/3 for resistance and −32 for unit path lengths |
| 4 · Gibbs | KILLED | Half tilt cancels scale in the bound. First levels vary. Budget 1034822493844992000000 |
| 5 · GHZ | PARTIAL | 3,375 interval triples. Signed overlap and planar half-perimeter. Disjoint I₃ = −1, 0, 1 rules out universal MMI and RT |
| 6 · Arithmetic | PARTIAL | 128 shells each for Sabra and dyadic spin. No Kerr selection, generic KAM bound or k = 8 inference |

[verify_lpi157.py](verify_lpi157.py) passed all six seams. [check_sabra.sh](check_sabra.sh) compiled [SabraPrime.lean](SabraPrime.lean) with exit 0, default heartbeats, zero warnings and zero sorry.
- Sabra.cancel uses [propext, Quot.sound].
- Sabra.prime_bound uses [propext, Classical.choice, Quot.sound].

## Stage-1 Lean targets

1. Foundation-0/continuum — prove the grounded tap theorem and four-point tripod obstruction.
2. Foundation-0/fractals #69 — identify the reduced numerator of the equal-flux dyadic coefficient with \((2^n-(-1)^n)/3\), then apply the compiled eventual prime bound \(P^+>n^{2-\eta}\) for every \(\eta>0\).
