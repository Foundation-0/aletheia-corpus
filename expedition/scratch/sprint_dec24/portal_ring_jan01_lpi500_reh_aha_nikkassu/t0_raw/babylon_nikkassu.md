# LPI-500 Babylon notes — igi, Plimpton, YBC 7289, BM 13901, nikkassu

Probe: `t0_raw/babylon_operators.py` (exact `Fraction` assertions; float only as a rounding witness).
RAG read-only: `tradition:T5_ancient_egypt_unit_fractions_frustum` and `track:track-s144-eastasia-egypt-maya-operators` are already indexed. There is no Babylon / Plimpton / nikkassu tradition node. `lpi:LPI-500` is the live discovery track. Mesopotamian material below is not a dedup of T5.

Clay was not re-read in this session. Generator pairs for the 15 Plimpton rows are the standard Neugebauer–Sachs / Robson list already used in the expedition's transformed-fits check. Sexagesimal school-table values below were recomputed, not copied from a plate. CBS 1215 and AO 6456 were not collated line by line; the reciprocal recurrences are checked as arithmetic, and the tablet attribution stays at the level of the usual scholarly association.

## 1. Regular numbers and the reciprocal

`Z[1/2, 1/3, 1/5] = Z[1/60] = Z[1/30]`. A positive integer `n = 2^a 3^b 5^c` has a finite sexagesimal reciprocal. Minimal length: `k = max(ceil(a/2), b, c)`, and `n * rho = 60^k` with `rho = 60^k / n`.

Checked on all 130 regular `n` in `1..3600`:

- Closed form and factor-peeling (replace each factor 2, 3, 5 by the table entries 30, 20, 12, then cancel trailing sexagesimal zeros) agree.
- Head/tail recurrence agrees with `1/n` on the same set (129 tail splits, 218 prime peels). When `n = 60*h + t` with `t` regular and `t` dividing `n`, and `t * rho = 60^a`, the cofactor `c = h*rho + 60^(a-1)` satisfies `n * rho = 60 * c`, so `1/n = rho / (60 * c)`. If the last digit is not a usable regular divisor (81 = 1,21 and 21 is not regular), the step peels a single factor 2, 3, or 5 instead. That peel is the doubling rule run backwards: `igi(2m) = igi(m) / 2`, and the same for 3 and 5.

School-table values the probe reproduces (argument, then digits including the leading 0):

- 2 → 0;30, 3 → 0;20, 4 → 0;15, 5 → 0;12, 6 → 0;10
- 8 → 0;07,30, 9 → 0;06,40, 16 → 0;03,45, 27 → 0;02,13,20, 32 → 0;01,52,30, 54 → 0;01,06,40

`igi(3) = 0;20` is finite. `1/3` is not a finite binary. That is the ring's real content: exact reciprocals of 3 and 5, at the price of a place-value that binary hardware does not shift for free.

## 2. Plimpton 322 — two different exact objects

Robson's reading (Historia Mathematica 2001): each row comes from a regular reciprocal pair `x, 1/x`, and the scribal computation is

```
s = (x - 1/x) / 2,    d = (x + 1/x) / 2,    s^2 + 1^2 = d^2.
```

No square root is taken. Mansfield–Wildberger's "exact trigonometric table" reading is a modern reinterpretation of the same pairs. The identity is older than either paper; the pedagogical-table reading and the trigonometric-table reading are not the same historical claim.

For every one of the 15 standard generators `(p, q)`, with `x = p/q`:

- `p` and `q` are 5-smooth and coprime.
- `s` and `d` lie in `Z[1/60]`, and `d^2 - s^2 = 1`.
- The integer triple `(p^2 - q^2, 2pq, p^2 + q^2)` is primitive up to the usual common factor, and it satisfies the Pythagorean equation.

The unit-circle coordinates are a further division, by the diagonal:

```
cos = 2pq / (p^2+q^2),    sin = (p^2-q^2) / (p^2+q^2).
```

That denominator is 5-smooth for exactly one of the 15 rows: row 11, generator `(2, 1)`, triple `(3, 4, 5)`, unit point `(3/5, 4/5)`. The other fourteen reduced unit denominators introduce a prime that is not in `{2, 3, 5}`: 13 (row 1), 193 (row 2, together with a surviving 5), 61·109 (row 3), 18541, 97, 13·37, 3541, 1249, 769, 8161, 29·101, 17, 3229, 53. Row 2's disputed diagonal cell is irrelevant here: the generator computation uses `(64, 27)`, and the unit denominator is not pure `S_5` either way.

So the tablet's own terminating object is the unnormalized frame `(s, 1, d)` in `Z[1/60]^3`. The unit Givens matrix in `SO(2, Z[1/60])` is a different object. A generic regular pair does not produce it. `x = 3/2` gives the 5-12-13 triangle; 13 is not regular.

## 3. Which prime buys a unit rotation

Primitive hypotenuse primes are sums of two coprime squares, so they are 2 or a prime `≡ 1 (mod 4)`. A prime `≡ 3 (mod 4)`, including 3, cannot appear in a reduced unit denominator. Any common factor of 3 in a non-primitive triple cancels when cosine and sine are reduced. Therefore

```
SO(2, Z[1/2]) = SO(2, Z[1/3]) = SO(2, Z[1/6]) = C_4,
```

the quarter-turns. The only points are `(±1, 0)` and `(0, ±1)`.

Dyadic proof, short form: write `c = A/2^m`, `s = B/2^m` in lowest terms, so `A^2 + B^2 = 2^{2m}`. If `m ≥ 1` then `A` and `B` are both even (squares mod 4), and descent reaches the axis points.

Prime 5 does split: `5 = (2+i)(2-i)` up to units, and `(2+i)^2 = 3+4i`. The rational rotation is multiplication by `(3+4i)/5`. Niven's theorem: if `θ/π` is rational and `cos θ` is rational, then `cos θ ∈ {-1, -1/2, 0, 1/2, 1}`. Here `cos = 3/5`, so `arctan(4/3) / π` is irrational, the cyclic group is infinite, and it is dense on the circle.

Gaussian factorization says this is the whole group: a rational point on the unit circle whose reduced denominator divides a power of 2 and 5 must be

```
k * arctan(4/3) + r * 90°,    k, r ∈ Z.
```

Extra factors of `1+i` only reproduce the quarter-turns, because `(1+i)^2 = 2i`. Search witness, not a substitute for that argument: every coprime first-quadrant point with hypotenuse dividing `2^x 3^y 5^z` and hypotenuse `≤ 5000` is a leg pair of `(3+4i)^k`. Five such pairs. Reduced hypotenuses found: `5, 25, 125, 625, 3125`. None is divisible by 3. No extra points. `(3+4i)^k` is not real or imaginary for `k = 1..29`.

`SO(3)` and `SO(6)` inherit the same seed by Givens embedding. One explicit product, plane 01 by `(3/5, 4/5)` and plane 12 by `(-7/25, 24/25)`, lies in `SO(3)` with denominator bit-length 7 and `R^T R = I` exactly. A four-Givens product lies in `SO(6)` on the same terms. Applied to a 6×3 integer frame, the Gram is unchanged as a matrix of rationals, and `det Gram = 301` is unchanged. A real orthogonal matrix with rational entries can move a frame to another rational coordinate representation. It preserves every rotationally invariant sign, including a real-versus-complex sign. It is a transport and a certificate, not a tool that removes a field obstruction.

## 4. Density at a fixed denominator bit budget

Max gap on the circle, in degrees. Dyadic points are the four axes at every budget. `S_5` column is the full group generated by `(3/5, 4/5)`, including inverses and quarter-turns, restricted to denominator bit-length `≤ B`. Gaussian column is every primitive Pythagorean direction with hypotenuse bit-length `≤ B`, plus the axes.

| B | dyadic n / gap | Z[1/5] n / gap | Gaussian n / gap | Gaussian gap is smaller by |
|---|----------------|----------------|------------------|----------------------------|
| 4 | 4 / 90° | 12 / 36.87° | 20 / 22.62° | 1.6× |
| 8 | 4 / 90° | 28 / 16.26° | 316 / 5.45° | 3.0× |
| 12 | 4 / 90° | 44 / 16.26° | 5220 / 1.29° | 12.6× |
| 16 | 4 / 90° | 52 / 11.91° | 83428 / 0.317° | 37.5× |
| 20 | 4 / 90° | 68 / 7.56° | 1.33e6 / 0.079° | 95× |
| 24 | 4 / 90° | 84 / 7.56° | 2.14e7 / 0.020° | 382× |

Reading: inside the Babylonian constraint (denominator a power of 2 and 5, so the sexagesimal of cosine and sine terminates), the rotation group is exactly this thin cyclic group. Its max gap is still 7.6° at a 24-bit denominator. If any prime `≡ 1 (mod 4)` is allowed in the denominator, the same bit budget buys a gap of 0.02°. The fourteen non-row-11 Plimpton directions live in that larger Gaussian set. They terminate before normalization and stop terminating after it.

Binary float64 does not host the exact identity, and it also does not need the exact identity for a coarse sign.

- `float64(3/5)^2 + float64(4/5)^2` rounds to 1. Each factor is 1 ulp away from the rational (`3/5` is off by `1/2^52`, `4/5` by `1/2^51`), and the squared sum cancels.
- A chain of `k` multiplications by `(3+4i)/5` has float norm defect `0` at `k=1`, about `9e-16` at `k=10`, about `2e-15` at `k=40`. Point error against the exact power at `k=40` is `1.9e-15`. The exact denominator then has 93 bits.
- The same chain's exact norm defect is 0 at every `k`, with denominator exactly `5^k`.
- One `SO(6)` product has float orthogonality residual `3.5e-17`. On the particular 6×3 integer frame used here, the float Gram still matched the exact integer Gram at float subtraction. `det = 301` is the invariant.

A published real-side witness whose magnitude is a few hundredths is not moved by a `1e-15` defect. Exact `Z[1/5]` frames are the right tool when the consumer wants `Q^T Q = I` as a rational identity, or a long product with a tracked power-of-5 scale. They are not a numerical rescue of a `10^{-2}` sign.

## 5. RNS, as a different exactness

Moduli `7, 11, 13, 17, 19, 23, 29, 31`, product `P = 6685349671` (33 bits). Signed residues of the integers `(3+4i)^k` reconstruct the true Gaussian integer for `k ≤ 13` and fail at `k = 14` (`5583548873` versus residue `-1101800798`). Multiplying by the modular inverse of 5 produces a residue class, not the rational `3/5` (`3 * inv(5) ≡ 2674139869 (mod P)`).

An RNS channel of this shape gives modular exactness for unnormalized integer entries, up to `P`. The Babylonian object is a rational with a power-of-60 denominator. A hybrid that stores an RNS mantissa plus a separate exponent `k` can carry `(3+4i)^k / 5^k` exactly while `5^k < P/2`. That hybrid is ordinary floating-point in base 5, with a modular mantissa. It does not enlarge the rotation group, and a fixed modulus still overflows at `k = 14` here. Density of directions is a fact about which denominators occur, not about residue arithmetic.

## 6. YBC 7289 and three different iterations

The tablet figure `1;24,51,10` equals `30547/21600`. It is the three-place truncation of the second Heron iterate starting at `3/2`:

```
3/2 → 17/12 → 577/408 = 1;24,51,10,35,17,38...
```

`577/408 - 30547/21600 = 1/367200`. The tablet value lies strictly inside the companion bracket `[816/577, 577/408]`, whose width is `1/235416`. Against `sqrt(2)`, the tablet sits `6.0e-7` low and `577/408` sits `2.1e-6` high. The iteration steps are a reconstruction (Fowler & Robson), not signs written on YBC 7289. The attested object is the three-place numeral and the side-30 multiple `42;25,35`.

Two-sided bracket `b ← (a+b)/2`, `a ← 2/b`, seed `a = 4/3`, `b = 3/2`. Every width has numerator 1 (Pell shape, special to `N = 2`):

| step | width | certified bits (`-log2`) | denom bits of `b` |
|------|-------|--------------------------|-------------------|
| 0 | 1/6 | 2.58 | 1 |
| 1 | 1/204 | 7.67 | 4 |
| 2 | 1/235416 | 17.84 | 9 |
| 3 | 1/313506783024 | 38.19 | 19 |
| 4 | (num 1) | 78.88 | 40 |
| 5 | | 160.26 | 80 |
| 6 | | 323.02 | 162 |

`a*b = 2` and `a^2 < 2 < b^2` hold at every exact step. Bit count roughly doubles. One variable division per step.

Float64 from the same seed: widths `4.9e-3`, `4.2e-6`, `3.2e-12`, then `-2.2e-16`. At step 4 the floating bracket reverses sign and stops being a certificate. The exact bracket does not.

Halley (order 3, not a Babylonian procedure, not al-Kāshī), exact, from `3/2`, measured by `|h^2 - 2|`: 12, 42, 134, 409 bits at denominator bit-lengths 7, 22, 68, 205. Included only so "cubic convergence" has a real example.

al-Kāshī's triple-angle iteration is linear. The historical map for `sin 1°` is `g(x) = (sin 3° + 4x^3) / 3`, and `g'(sin 1°) = 4 sin^2(1°)`, whose information per step is `-log2(4 sin^2(1°)) ≈ 9.681` bits. The probe uses a rational model with the same shape and an exact fixed point: `r = 1/57`, `s = 3r - 4r^3`, `g'(r) = 4/3249`, `-log2(g') = 9.666` bits/step. From seed `1/50` the exact-fraction errors gain 9.67 bits per step after the first (certified bits 8.7 → 18.1 → 27.8 → 37.5 → 47.1 → 56.8). Calling this "cubic contraction" describes the degree of the equation. The convergence order is 1.

Unreduced exact fractions are the wrong cost model for that linear map. Each step cubes the denominator. Denominator bit-length runs 35, 102, 305, 914, 2739 while the certificate only reaches 56 bits. Truncating onto a dyadic grid that grows by 12 bits a step keeps the same certificate (18, 28, 37, 47, 56 bits) at work-precision 28, 40, 52, 64, 76. That truncated form is the one that can be compared with a scribe keeping a fixed number of sexagesimal places.

Newton–Schulz quintic, scalar, from `9/10`:

```
p(x) = (15x - 10 x^3 + 3 x^5) / 8
p(1) = 1, p'(1) = p''(1) = 0, p'''(1) = 15
```

Degree 5, convergence order 3. Exact certified bits: 8.75, 24.94, 73.51, 219.20, at denominator bit-lengths 20, 102, 509, 2545. Float64 on the same map: 8.75, 24.94, then 53.00, 53.00. The third float figure is the binary mantissa wall. The rational iteration continues.

On this scalar square-root / sign problem, Heron with one division dominates work per certified bit, and for `N = 2` the residual numerator stays 1. The quintic is the iteration that extends to a matrix polar factor without a variable division. Those are different jobs.

Matrix check of that extension. One quintic polar step is `X ← X @ ((15/8)I - (10/8)G + (3/8)G^2)` with `G = X^T X`.

- The exact rotation by `(3/5, 4/5)` is a fixed point.
- A scaled seed `(4/5)` times that rotation stays in `Z[1/10]`. Defect `||X^T X - I||_F^2` falls `2.6e-1 → 2.3e-3 → 1.2e-9 → 1.8e-28 → 5.7e-85` while denominator bit-length runs 5, 15, 69, 336, 1672.
- The generic seed `[[1, 1/5], [0, 1]]` has Gram discriminant `101/625`. Finite steps stay in `Z[1/2, 1/5]` (denominator primes `{2, 5}` only) and the defect falls `8.2e-2 → 5.5e-5 → 2.5e-14 → 5.0e-42`. The polar factor of the limit lies in `Q(sqrt(101))`, which is outside the igi ring.

So a 5-smooth frame can be the exact initial value, and a few Newton–Schulz steps can be carried exactly inside `Z[1/10]`. The exact polar factor of a general rational matrix is not a finite 5-smooth matrix.

## 7. BM 13901, the cubic normal form, nikkassu

BM 13901 #1, cut-and-paste. Area plus side equals `0;45 = 3/4`. Splitting the added side into two strips of width `1/2` and filling the corner gives `(x + 1/2)^2 = 1`, so `x = 1/2`. Check: `(1/2)^2 + 1/2 = 3/4`. The translation `x^2 + bx = (x + b/2)^2 - (b/2)^2` is an identity. It preserves area. It does not approximate.

BM 13901 #2. Area minus side equals `14,30 = 870`. `(x - 1/2)^2 = 3481/4`, so `x = 30`. Check: `900 - 30 = 870`.

Cubic reduction, the standard scaling, checked on a constructed example rather than quoted as a line of TMS IX. For `a x^3 + b x^2 = c`, set `y = (a/b) x`. Then `y^3 + y^2 = c a^2 / b^3`. Example: `2x^3 + x^2 = 9` becomes `y^3 + y^2 = 36`, and the table value `n^3 + n^2` hits at `n = 3` (`27 + 9 = 36`), so `x = 3/2`. Direct substitution returns 9. The table was checked for `n = 1..30`. This is a one-parameter normal form: every equation of that shape is one lookup after an exact rational scaling. TMS IX, in the usual reading of the Susa procedure texts, is explicit cut-and-paste pedagogy around igi / igibûm. The `n^3 + n^2` numerical tables are a separate genre. They should not be glued together as one tablet.

Ur III balanced account, the structural identity used by the editions, not a specific museum transliteration and not a category-theoretic object the scribes named. For each commodity separately,

```
sag-nig-ga = zi-ga + la2-ia3
```

when the remainder is carried as `lá-ì`, and the opposite overshoot is `diri`. Schematic integers used only to check the identity: capital charge 150 (opening 100 plus receipt 50), expenditures 30 + 40, remainder 80. `150 - 70 - 80 = 0`. Adding the same quantity 10 to capital and to expenditure leaves the remainder. Adding it only to expenditure leaves residual `-10`, which is the audit failure. Barley and silver are separate coordinates; a barley surplus does not cancel a silver deficit. On the directed graph of transfers this is `∂f = 0` per commodity: opening capital is a boundary source, closing remainder is a boundary sink, and every internal disbursement cancels. That is ordinary signed incidence. It is the same arithmetic as a double-entry identity. It does not require naming a chain complex.

## 8. What this round would actually hand a prover

Worth an exact statement, and small enough to formalize:

- `SO(2) ∩ M_2(Z[1/6])` is the group of quarter-turns.
- `SO(2) ∩ M_2(Z[1/5])` is the infinite group generated by `(3/5, 4/5)` and the quarter-turn.
- For each of the 15 standard Plimpton generators, `(s, 1, d)` lies in `Z[1/60]^3` and `d^2 - s^2 = 1`; the unit pair lies in `Z[1/60]^2` only for row 11.
- The Heron bracket for `sqrt(2)` from `(4/3, 3/2)` has width a unit fraction and doubles its certified bits; the YBC numeral is the three-place truncation of `577/408` and lies in that iterate's bracket.
- BM 13901 #1 and #2 are the two completed-square identities above.
- `a x^3 + b x^2 = c` scales exactly onto `y^3 + y^2 = c a^2 / b^3`.

Not a prover target:

- `S_5` as a quantizer codebook on an interval. The dyadic grid wins that Pareto; this probe did not reopen it.
- Plimpton 322 as an ancient trigonometric table, or as a listing of unit matrices over `Z[1/60]`.
- A claim that these rotations are required to trust a real-side sign whose magnitude is `~10^{-2}`.
- al-Kāshī's triple-angle map as an order-3 algorithm. It is linear, about 9.67 bits per step, and only cheap if each step is truncated.
- The quintic Newton–Schulz scalar iteration as if float64's stop at 53 bits were the method's order. Exact rationals go 8.75 → 24.94 → 73.51 → 219.
- Ur III bookkeeping as a cohomology theory.

Open cost that a weaver can place and a skeptic can try to break: on a job that truly needs `Q^T Q = I` over `Q`, the legal denominators inside the igi ring are powers of 5 (times a quarter-turn). Any denser exact rational rotation leaves that ring. Any RNS channel with a fixed modulus eventually leaves the integer `(3+4i)^k` as well.
