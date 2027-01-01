# Arithmētikē & Harmonikē — Phase-1 findings

All figures below are produced by `arith_harm/probe_arithmetike_harmonike.py`.
Integer identities use `int` and `fractions.Fraction`. Bounds for `log2` are
rational enclosures from the artanh series with an explicit remainder; cents
are printed from those enclosures only after the rounding decision is unique.
The script aborts if a Bézout identity, the return-grid formula, a Plimpton
column, a cube decomposition, or an FP8 endpoint fails.

## 1. Anthyphairesis, Euclid, kuṭṭaka, Dayan

Anthyphairesis of the octave against the fifth is exact rational arithmetic:
`S^q <= R` is a `Fraction` comparison, and the remainder is carried as a
frequency ratio. Quotients:

`[1, 1, 2, 2, 3, 1, 5, 2]`

They are the tail of the certified continued fraction

`log2(3) = [1; 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, …]`

so `log2(3/2) = [0; 1, 1, 2, 2, 3, 1, 5, 2, …]`. The first four remainders are
`4/3`, `9/8`, `256/243`, and **`531441/524288 = 3^12/2^19`**. The Pythagorean
comma is the fourth anthyphairesis remainder of octave against fifth.

The syntonic comma is one subtraction of the pure major third from the
Pythagorean ditone: `(81/64)/(5/4) = 81/80`. The schisma is the quotient of
the two commas: `(3^12/2^19)/(81/80) = 32805/32768 = 3^8 * 5 / 2^15`.

Euclid on the comma pair `(3^12, 2^19) = (531441, 524288)`:

- quotients `[1, 73, 3, 2, 1, 1, 1, 23, 2, 5]`
- 10 division steps, **111** subtractions until the two numbers meet (Euclid VII.1)
- `gcd = 1`, and `531441*95505 + 524288*(-96808) = 1`

On `(137, 60)` the same quotient list is what kuṭṭaka reduces: `[2, 3, 1, 1, 8]`,
5 divisions against 14 subtractions. The pulverizer solution of `137x + 10 = 60y`
is `x = 70`, `y = 160`. Fibonacci `(F_18, F_17) = (2584, 1597)` takes 16
divisions and 16 subtractions (quotients are fifteen `1`s and a final `2`).

Dayan / Sunzi on `x ≡ 2 (mod 3)`, `x ≡ 3 (mod 5)`, `x ≡ 2 (mod 7)` returns
**`23 (mod 105)`**. The pairwise Euclidean CRT also solves the non-coprime
system `x ≡ 2 (mod 4)`, `x ≡ 4 (mod 6)` as **`10 (mod 12)`**, and it rejects
`x ≡ 1 (mod 4)`, `x ≡ 2 (mod 6)` because `gcd(4,6)` does not divide the
residue gap. Classical Dayan states the coprime case; the Euclidean form is
the one that certifies inconsistency.

## 2. Diophantus and Nicomachus

The chord through `(-1, 0)` with rational slope `t` is

`x = (1-t^2)/(1+t^2)`, `y = 2t/(1+t^2)`.

| `t` | point | denominator primes |
| --- | --- | --- |
| `1/2` | `(3/5, 4/5)` | `5` |
| `2` | `(-3/5, 4/5)` | `5` |
| `12/5` | `(-119/169, 120/169)` | `13` |
| `9/5` | `(-28/53, 45/53)` | `53` |
| `7/2` | `(-45/53, 28/53)` | `53` |

So the same parameter that is 5-smooth can put a new prime in the reduced
denominator of the rational point. `t = 2` (the Planisphaerium sample
`(4/5, 0, 3/5)` on `S^2`, and `(−3/5, 4/5)` on `S^1`) stays inside `Z[1/5]`.
Plimpton's own `t = 12/5` does not.

On the Mordell curve `y^2 = x^3 - 2`, the point `(3, 5)` has infinite order.
Numerator bit-length of `x` after `k` doublings:

`8, 32, 125, 499, 1994, 7975, 31900, 127600`

Each doubling multiplies the bit-length by 4. That is the height duplication
formula, read as a silicon cost.

Adequality on `f(x) = x(a-x)` is the polynomial identity

`(x+e)(a-x-e) - x(a-x) = e(a-2x) - e^2`.

In the dual ring where `e^2 = 0`, the linear coefficient vanishes at `x = a/2`.
Checked for `a ∈ {2, 6, 10, 137}` at a nonzero rational increment.

Nicomachus: for `s = 3..12` sides, the second difference of the polygonal
numbers is the constant `s-2`. Each cube is a block of consecutive odds,

`k^3 = Σ_{j=0}^{k-1} (k^2 - k + 1 + 2j)`,

and `Σ_{k=1}^n k^3 = (n(n+1)/2)^2`, both checked for every `k, n < 400`. The
block identity is also the closed form above, not only a search.

## 3. Archytas

`(n+1)/n = (p/q)^2` in lowest terms forces `p^2 - q^2 = 1`. For `q >= 1` the
gap between consecutive squares is `2q+1 >= 3`. No positive solution. A direct
search through `n <= 200000` finds no counterexample, as the identity already
forbids.

## 4. Commas, radicals, and the 7-smooth epimoric census

`abc` quality of a coprime triple `a + b = c` is `q = ln c / ln rad(abc)`.

| comma | triple | `rad` | `q` | cents |
| --- | --- | --- | --- | --- |
| `4375/4374` | `5^4·7 - 2·3^7 = 1` | `210` | `1.567887` | `0.3958` |
| schisma `32805/32768` | `2^15 + 37 = 3^8·5` | `1110` | `1.482910` | `1.9537` |
| diesis `128/125` | `5^3 + 3 = 2^7` | `30` | `1.426565` | `41.0589` |
| syntonic `81/80` | `2^4·5 + 1 = 3^4` | `30` | `1.292030` | `21.5063` |
| limma `256/243` | `2^8 - 3^5 = 13` | `78` | `1.272790` | `90.2250` |
| Pythagorean `3^12/2^19` | `3^12 - 2^19 = 23·311` | `42918` | `1.235895` | `23.4600` |
| tone `9/8` | `3^2 - 2^3 = 1` | `6` | `1.226294` | `203.9100` |
| diaschisma `2048/2025` | `2^11 - 3^4·5^2 = 23` | `690` | `1.166434` | `19.5526` |
| septimal `64/63` | `2^6 - 3^2·7 = 1` | `42` | `1.112694` | `27.2641` |
| Mercator `3^53/2^84` | see factors | `242595323075718608987442` | `1.081358` | `3.6150` |

Mercator difference, factored completely (product checked):

`3^53 - 2^84 = 40432553845953101497907 = 11 · 467 · 11979433 · 657030219467`.

The syntonic comma is a high-quality triple and it is not the champion.
Among superparticular ratios the schisma is higher, and the best 7-smooth
epimoric hit under `n < 2^60` is `4375/4374`.

That census has **23** pairs and is short enough to be the whole list in the
bound (largest term `4375`):

`1/2, 2/3, 3/4, 4/5, 5/6, 6/7, 7/8, 8/9, 9/10, 14/15, 15/16, 20/21, 24/25, 27/28, 35/36, 48/49, 49/50, 63/64, 80/81, 125/126, 224/225, 2400/2401, 4374/4375`

(written smaller/larger). `2401/2400 = 7^4 / (2^5·3·5^2)` has `q = 1.455673`.

Continued-fraction collisions, same quality:

- `log2(3)` convergent `3/2` is the tone `9/8`, `q = 1.226294`
- `log2(3)` convergent `19/12` is the Pythagorean comma, `q = 1.235895`
- `log2(3)` convergent `84/53` is the Mercator comma, `q = 1.081358`
- `log2(5)` convergent `7/3` is the diesis `128/125`, `q = 1.426565`
- `log2(7) = [2; 1, 4, 5, 4, 5, 4, 1, 29, …]`; convergent `73/26` has
  `q = 1.051247` (difference `17·2729·2857·8969·48160247`)

Holder's comma is one step of 53-EDO: `1200/53 = 22.641509…` cents.
Mercator's comma is `3.6150` cents. In 53-EDO, Mercator rounds to **0** steps.
The fifth is 31 steps, and `12·31 - 7·53 = 1`, so the Pythagorean comma is
**one Holder step**. Twelve times the fifth-error `0.0682c` is the gap between
that Holder step and the pure comma `23.4600c`.

## 5. EDO Pareto against the EIM-1 return grid

`U_0 = 0`, `U_1 = 1`, `U_{n+1} = k U_n + U_{n-1}`, `g_n(k) = gcd(U_n, U_{n-1}-1)`.
The closed form (Lucas `V` on `n ≡ 2 (mod 4)`, `gcd(k,2) U_{n/2}` on
`n ≡ 0 (mod 4)`, and `2` or `1` on odd `n`) matches the direct gcd for every
`k = 1..8` and `n = 1..180`. In particular `g_24(1) = 144`, `g_12(1) = 8`,
`g_24(2) = 27720`.

5-limit error is `max(|err(3/2)|, |err(5/4)|)` in cents. Record-setting `N <= 256`:

| `N` | fifth | third | seventh | max 5-limit | `g_N(1)` |
| --- | --- | --- | --- | --- | --- |
| 12 | `1.9550` | `13.6863` | `31.1741` | `13.6863` | `8` |
| 19 | `7.2182` | `7.3663` | `21.4575` | `7.3663` | `1` |
| 22 | `7.1359` | `4.4955` | — | `7.1359` | `199` |
| 31 | `5.1808` | `0.7831` | `1.0840` | `5.1808` | `1` |
| 34 | `3.9274` | `1.9216` | `15.8847` | `3.9274` | `3571` |
| 53 | `0.0682` | `1.4081` | `4.7590` | `1.4081` | `1` |
| 65 | `0.4165` | `1.3786` | — | `1.3786` | `1` |
| 118 | `0.2601` | `0.1270` | `2.7242` | `0.2601` | `2139295485799` |

`41-EDO` has a fine fifth (`0.4840c`, the convergent `65/41` of `log2(3)`) and a
`5.8259c` third, so it sets no 5-limit record. `72-EDO` places the fifth at
`42` steps and `42/72 = 7/12`, the same rational as `12-EDO`, hence the same
`1.9550c`. `55 = F_10` has `g_55(1) = 1` and 5-limit max error `6.4136c`.

`g_53(1) = 1`. The golden return grid does not select 53. It does select 12:
the Pisano period `π_1(8) = 12` and `g_12(1) = 8`. The Pareto points that are
also heavy return ages are `34` (`g = L_17 = 3571`) and `118`
(`118 ≡ 2 (mod 4)`, so `g = V_59 = 2139295485799`). Comma steps:
syntonic and Pythagorean are `0` steps in `12-EDO` and `1` step in both
`31-EDO` and `53-EDO`; schisma and Mercator are `0` steps in all three.

## 6. Plimpton 322 is `Z[1/30]` in one chart only

All 15 Neugebauer parameters `(p, q)` below lie in the group generated by
`2, 3, 5`, the triples satisfy `short^2 + long^2 = diag^2`, and the tablet
ratio `diag/long` has a 5-smooth denominator. Column I,
`(diag/long)^2`, is strictly decreasing.

`(12,5), (64,27), (75,32), (125,54), (9,4), (20,9), (54,25), (32,15), (25,12), (81,40), (2,1), (48,25), (15,8), (50,27), (9,5)`.

The stereographic denominator is `p^2 + q^2`. It introduces a prime outside
`{2,3,5}` on 14 of the 15 rows (`13` on row `(12,5)`, `5·193` on `(64,27)`,
`53` on `(9,5)`, and so on). The one row that stays smooth on the circle is
`(2,1)`, the scaled `3-4-5`. Row `(9,5)` is the sharper leak: the tablet
parameter `9/5` is 5-smooth, the generated triple is `56, 90, 106 = 2·(28, 45, 53)`,
and the primitive generator is **`(7, 2)`**.

`Z[1/30]^×` is the exact group of the sexagesimal denominators on the tablet.
It is not the group of the reduced coordinates of the corresponding point on
`S^1`.

## 7. FP8 against equal-budget log grids — N0

OCP E4M3 (bias 7, no infinity, mantissa `111` at the all-ones exponent is NaN)
has 126 positive finite codes, max `448`, and 119 normals. E5M2 has 123
positive finite codes, max `57344`.

On each normal gap `[a, b]` the linear round-to-nearest relative error peaks at
the midpoint with value `(b-a)/(a+b)`.

- E4M3 normals: that peak is exactly **`1/17`** (`0.05882353`)
- E5M2 normals: exactly **`1/9`**
- E4M3 including subnormals: the first gap gives **`1/3`**

An equal-density logarithmic grid (8 codes per octave beside E4M3, 4 beside
E5M2) has relative error `2^{1/16} - 1 = 0.04427378` and
`2^{1/8} - 1 = 0.09050773`.

- E4M3 to 8-per-octave LNS: gain **`1.3286× = 0.4099` bits**
- E5M2 to 4-per-octave LNS: gain **`1.2276×`**

The textbook float bound `2^{-(m+1)}` is `1/16` for E4M3 and is not achieved.
Using it inflates the LNS advantage to about `1.44×`.

Both formats send every tested comma to `1`:

`81/80`, `80/81`, `3^12/2^19`, `32805/32768`.

A 53-step grid across 16 octaves has `16·53 = 848` codes, which already costs
10 index bits before a sign, against 8 bits for E4M3.

**N0 for a `kernels#128` / mockingbird general quantizer.** At equal bit width
and equal dynamic range, moving the eight mantissa codes from linear to
logarithmic spacing buys under half a bit of relative error. The 12/19/31/53
lattices are pitch-class divisions, not a competing activation format. For the
5-limit group itself the exact silicon object is the exponent triple
`(a, b, c) ∈ Z^3`: multiplication is vector addition, and
`81/80 = (4, -4, -1)` with distortion 0. FP8 erases that comma; an EDO index
folds it to a single step and loses the rank-3 kernel.

## Verdicts

- `N0` — EDO/LNS as a drop-in replacement for E4M3/E5M2 activations.
- Keep, as exact Diophantine data: the comma qualities, the 23 epimoric pairs,
  the continued fractions, and the exponent lattice.
- `g_53(1) = 1` — do not identify 53-EDO with the EIM-1 golden return
  (`g_24 = 144`, or `F_10 = 55`).
- Plimpton's 5-limit statement is true for tablet denominators and false for
  the stereographic point.
