# Suanxue bare operators — fangcheng, dingshu, geyuan, yingbuzu, zengcheng, zhaocha

Phase-1 notes. Exact checks live in `t0_raw/probe_suanxue.py` (stdlib `int`, `fractions.Fraction`, `decimal.Decimal` only). Re-run prints `ALL_ASSERTS_PASSED`.

Corpus touched, read-only:

- `epistemic_rag.sqlite` nodes `op:fangcheng_noncoprime_crt`, `tradition:T4_east_asian_fangcheng_crt_dougong`. Summaries lump Nine Chapters elimination, Qin non-coprime CRT, and the Maya multi-clock into one operator.
- `track-s178-convergence-engine-s1/epistemic_convergence_engine.py` maps tag `fangcheng_noncoprime_crt` to the pair (`fraction_free_bareiss_elimination`, `noncoprime_modular_crt`).
- `track-s20a` `bareiss_det_exact` divides by the previous pivot. That is Bareiss. It is the algorithm the tag names.
- `neon_classical_lab.py` `qin_dingshu_crt` is pairwise LCM reconstruction with a compatibility test. It never builds 定数.
- `mixed_radix_zorn_crt.py`: channel 0 is `M0 = 256`, reduced by `mask8` (`value & 0xFF`). `garner_center` requires pairwise coprime moduli. Comment in that file: Hurwitz stays on odd primes because `a**2 + b**2 == -1` has no solution mod 4, hence none mod 256.
- `residue_product.py`: `REAL_MODULI = coprime_descending(range(256, 1, -1), 40)`. Same guard.

Peer notes already on disk and used below: `t0_raw/wasan_enri_operators.md`, `t0_raw/sangaku_probe.py`.

## Killed identifications

### K1. 直除 and Bareiss agree only at depth 1

Rod step, Chapter 8, right column as pivot (九章, problem 1, traced literally):

    col_j := pivot_head * col_j − target_head * pivot_col

No division of a column. 正负术 on `{0, ±1, ±4, ±7, ±12}` matches `a − b` in Z. Red/black is the sign.

Grain columns `(上, 中, 下, 实)`, left / middle / right:

    start   (1,2,3,26), (2,3,1,34), (3,2,1,39)
    after right-pivot 直除: middle (0,5,1,24), left (0,4,8,39)
    after middle-pivot 直除: left (0,0,36,99)

Back-substitution is the first division: 下禾 `99/36 = 11/4`, 中禾 `17/4`, 上禾 `37/4`.
Coefficient determinant `−12`. Surviving heads `36 · 5 · 3 = 540 = 45 · 12`. The `45 = 3·3·5` counts the column scalings (right head 3 scales middle and left; new middle head 5 scales left). Bareiss’s last pivot on this matrix is the determinant `−12`. Stage bits on the augmented grain columns: 直除 `6,6,7`; Bareiss `6,6,6`. The textbook 3×3 hides the gap.

Bareiss, same cross-multiply, then exact division by the pivot from the previous stage (`a_{−1,−1} = 1` at stage 0). Depth 1: identical matrices. Depth 2: the cross-multiply block equals the previous pivot times the Bareiss block.

Witness, nested on

    M4 = [[12,5,3,1],[7,15,4,2],[3,8,11,6],[1,4,9,14]],  det = 11788

| depth | cross-multiply bits | Bareiss bits | cross (0,0) | Bareiss (0,0) |
|---|---|---|---|---|
| 1 | 8 | 8 | 145 | 145 |
| 2 | 15 | 11 | 15648 | 1304 |
| 3 | 28 | 14 | 246133440 | 11788 = det |

`15648 = 12 · 1304`, and 12 is the original pivot. The chains no longer share pivots after depth 1.

Larger witness, no zero leading minor:

    M6 = [[8,3,1,4,2,5],[2,9,4,1,3,2],[1,2,11,5,1,3],[4,1,2,10,4,1],[3,2,1,3,12,4],[1,4,3,2,1,9]]
    det = 411640 (19 bits)

Column-elimination stage bits, consts omitted: 直除 `4,7,12,19,37,72`; Bareiss `4,7,9,11,16,19`.
Nested Schur on M6 ends at a cross-multiply entry of 98 bits and a Bareiss entry equal to the determinant (19 bits).
Column Hermite form (unimodular gcd steps, positive diagonal): diagonal product `411640`, result bits 19, intermediate peak 40 in this implementation. Ordering of the swell actually observed: iterated cross-multiply above this HNF peak, Bareiss at determinant size.

重差 is the depth-1 case, so the two operators agree. Poles `p = 3`, separation `d = 1000`, retreats `s1 = 5`, `s2 = 8`:

    H = p + p·d/(s2−s1) = 1003
    D = s1·d/(s2−s1) = 5000/3

The 2×2 determinant is `p(s2−s1) = 9`, and the single cross-multiply entry equals the Bareiss entry. Island height does not see the bit gap. A third unknown does.

Consequence for an integer Schur complement inside a block elimination of depth ≥ 2: the numerator is the rod step; the exact division by the previous pivot is what keeps the entry a minor. Skipping it reproduces the 72-bit and 98-bit columns above.

### K2. 约奇弗约偶 is not the LCM iterator

1247 rule as an executable pair step: if the two moduli share a factor and exactly one is odd, divide that factor out of the odd one. Both-even and both-odd: no instruction.

| input | bare 约奇 | with the 五/十 repair | valuation digits | lcm |
|---|---|---|---|---|
| (25, 10) | `[1, 10]`, product 10 | `[25, 2]`, product 50 | `[25, 2]` | 50 |
| (45, 75) | undefined, both odd | undefined | `[9, 25]` | 225 |
| (256, 192) | undefined, both even | undefined | `[256, 3]` | 768 |
| `[256, 192, 240, 251, 257]` | undefined on (256, 192) | undefined | `[256, 3, 5, 251, 257]` | 247706880 |

The 五/十 repair used here: if dividing the gcd out of the odd modulus leaves a shared factor, divide it out of the even modulus instead. That saves (25, 10). It still has nothing to say about (45, 75) or (256, 192). Stripping the whole gcd from one side of (45, 75) and repeating yields product 75 or 45, each short of 225, because `3^2` and `5^2` sit on opposite moduli. A gcd subtraction deletes a prime power the other modulus needed to keep.

Valuation assignment, stated as the modulus-preserving operator and not as a sentence of the 1247 text: for each prime, give `p^{max v_i}` to the first modulus attaining the max. Then `d_i | m_i`, the `d_i` are pairwise coprime, and the product equals the lcm.

`coprime_descending` on the same pool, the guard in `residue_product.py`, keeps `[256, 251, 257]`, product `16513792 = lcm/15`. The factors 3 and 5 lived in the even lanes that the guard rejected. Those tokens are gone; Garner on the kept triple cannot rebuild the class mod `247706880`.

The descending packer `coprime_descending(range(256,1,-1), 6)` returns `[256, 255, 253, 251, 247, 241]`. It is doing its own job: one even channel, then the largest integers coprime to what is already kept. `255 = 3·5·17` stays one composite digit. That packer is not a reducer of a redundant residue list.

Garner on the valuation digits of the pool recovers `123456789` mod `247706880`. Largest digit square is `257^2` (17 bits). Horner assembly is 28 bits. Explicit CRT peak on these digits is 39 bits, overshoot +11. Neon’s +20 was measured on a coprime 136-bit pool. Different quantity.

Spurious class if the compatibility test is dropped. Residues `7 (mod 8)`, `1 (mod 12)`: `(7−1) mod 4 ≠ 0`, pairwise LCM returns no solution. Digits `[8, 3]`, inherited remainders `[7, 1]`, Garner returns `7 (mod 24)`, and `7 ≢ 1 (mod 12)`.

Separate from dingshu: the Hurwitz block at modulus 256 in `mixed_radix_zorn_crt.py` is the failure of `a^2 + b^2 ≡ −1 (mod 4)`. One 2-power digit, reduced by a mask, is the CRT fact. Which algebra splits on that digit is the other fact.

大衍求一, as the Euclidean continuant with the step-parity correction (odd number of divisions returns `m − D`, even returns `D`), matched `pow(a, −1, m)` on every coprime pair with `2 ≤ m < 60`. Sample: `65 · 23 ≡ 1 (mod 83)`.

### K3. The weight 1/3 is one column, and only under a ratio hypothesis

Proved enclosure, inscribed regular `n`-gon in the unit circle, half-angle recurrence in `Decimal` (prec 70), π from Machin: checked

    S_{2n} < π < S_{2n} + (S_{2n} − S_n)

from the hexagon through the 768-gon.

The weighted point `S_{2n} + (1/3)(S_{2n} − S_n)` equals `(4 S_{2n} − S_n)/3`. That is zōyaku at `m = 1`, the formula in `wasan_enri_operators.md`:

    r_{k,m+1} = (4^m r_{k,m} − r_{k−1,m}) / (4^m − 1).

Ratio `(π − S_{2n}) / (S_{2n} − S_n)`:

| step | ratio | error of the 1/3 point |
|---|---|---|
| 6 → 12 | 0.352287 | 7.62×10^{−3} |
| 24 → 48 | 0.334478 | 3.07×10^{−5} |
| 96 → 192 | 0.333405 | 1.20×10^{−7} |
| 384 → 768 | 0.333338 | 4.69×10^{−10} |

One more column, divisor `16 − 1 = 15`, at the 768-gon: error `1.20×10^{−14}`.

The constant `1/3` is what you get when successive errors tend to the ratio `1/4`. Trapezoid of `∫_0^1 √(1−x^2) dx = π/4`. The integrand lies above its chords, so the trapezoid underestimates. Signed error ratio at `N = 512` is `0.546969`. The `h^{3/2}` limit is `2^{−3/2} / (1 − 2^{−3/2}) = 0.546918`. Wasan’s measurement on the same integral, raw ratio tending to `2^{3/2} ≈ 2.828` and a deepest `4^m` entry `6.70×10^{−5}` at `N = 128`, is the same stall read from the reciprocal ratio. Their circumscribed tableau is the bound failure: odd columns at `n = 1024` lie below π. An accelerated entry is not the geometric enclosure.

## Operators that stayed intact

### 盈不足, with the divided-difference remainder

Signed secant, excess positive:

    x_s = (x1 y2 − x2 y1) / (y2 − y1)

`f(x) = x^2 − 2` on `[1, 2]`: `x_s = 4/3`. Polynomial identity

    (x − 4/3)·3 + (x − 1)(x − 2) = x^2 − 2,

so on the root the error is `−(x−1)(x−2)/3`. On `[1, 2]` the quadratic factor is at most `1/4`, hence `|error| ≤ 1/12`. The sign on the bracket puts the root above `4/3`. Certificate `[4/3, 17/12]`, width `1/12`. The bracket has width `1`. The convexity-only interval that runs from the secant point out to the far endpoint, `[4/3, 2]`, has width `2/3`.

`f(x) = x^3 − x` on `[−2, 3/2]` returns `x_s = 2/3`, `f(x_s) = −10/27`. Distances to the three roots `−1, 0, 1` are `5/3, 2/3, 1/3`. The secant point lies between roots. Without a uniqueness certificate the identity does not isolate one.

### 增乘 rows are the Taylor coefficients

`p(x) = (x−1)(x−2)(x−3) = x^3 − 6x^2 + 11x − 6`.

Synthetic shift by 1, repeated Horner, equals the binomial shift: `[1, −3, 2, 0] = p(y+1)`. Those entries are `p^{(k)}(1)/k!` read from the top. Sign variations of `p` at 0: 3. Of `p(x+4)`: 0. Difference 3, and there are 3 roots in `(0, 4)`.

Shift by `−b/(3a) = 2` kills the quadratic term: `y^3 − y`. Discriminant `−4p^3 − 27q^2 = 4`. The shift is the shared prefix with the al-Tusi depression. The discriminant is a different tail. The digit algorithm does not read the sign variations; the rows contain them anyway.

### 招差 stays in Z; the Bernoulli denominators are the monomial change of basis

Forward-difference heads of the summand `n^4` at `n = 0`: `0, 1, 14, 36, 24`. Reconstruction `Σ_k Δ^k(0) C(n, k)` matches `n^4` for `n = 0..11`. Summing the binomial series, `Σ_{n=1}^{N} C(n, k) = C(N+1, k+1)`, matches Faulhaber at `N = 20` for powers `1..6`.

Wasan’s table is the same operator on the sum `S_4(n) = n(n+1)(2n+1)(3n^2+3n−1)/30`, heads recomputed here: `0, 1, 15, 50, 60, 24, 0`.

Monomial coefficients of that sum, two bookkeepings, same polynomial at `p = 4`:

- `B_1 = −1/2` and a factor `(−1)^j`
- `B_1 = +1/2` and no alternating factor (the 1712 sign in `wasan_enri_operators.md`)

both give `0, −1/30, 0, 1/3, 1/2, 1/5`. Denominators `30, 3, 2, 5`. One difference table determines one polynomial. The p-independent sequence `B_j` is the further recurrence `Σ_{j=0}^{m} C(m+1, j) B_j = m+1`. That recurrence is ruisai, not one Zhu table.

### Elimination swell, and where the n=5 sign bug does not enter

Iterated cross-multiply pseudo-remainder (互乘 continued down the remainder sequence) on

    f = x^8 + x^6 − 3x^4 − 3x^3 + 8x^2 + 2x − 5
    g = 3x^6 + 5x^4 − 4x^2 − 9x + 21

Raw PRS: degrees `(4,2,1,0)`, coefficient bits `(3,9,28,61)`, peak 89, final constant / resultant `= −6567614308125`.
Sylvester determinant `260708` (18 bits). Matrix entries are 5 bits. Rational GE peak on that matrix: 18 bits.
Content-primitive PRS: peak 28 bits. The constant’s content is removed, so this path no longer holds the resultant. Full content removal and a subresultant divisor are different operations. The subresultant divisor was not run.

Bivariate check, leading coefficient 1, so cross-multiply does not swell: `y^3 + x^3` against `y + x^5 + 1`. Three steps, peak 2 bits, value agrees with `x^3 − (x^5+1)^3` at `x = −3..3`. Sylvester shape in `y` is 4×4 with two nonzero `y`-coefficients on each input. Sparse support stays sparse in the prem; the matrix is the dense index set.

Laurent grid: `x^{−3} + x^3` clears to `1 + x^6`, degree 6, valuation gap 3. The Cauchy product on the recentered grid matches the cleared product up to the index shift. Multiplication is not the divergence. The degree you hand to a Sylvester matrix is.

Wasan witness, recomputed: the integer matrix

    [[-1,-2,2,-2,-1],[1,2,-2,1,-1],[1,-1,0,-2,2],[0,0,2,1,2],[-1,2,-2,1,0]]

has determinant `−42`. Their 1683 shuffle list does not return that value. Bareiss and the rod prem never form that shuffle. Order ≤ 4 is the range their note marks as matching Leibniz; order 5 is the broken table.

Sangaku Malfatti quadratics in `sangaku_probe.py`:

    f1 = w^2 + 2v w + (2v^2 − 3)
    f2 = w^2 + 2u w + (3u^2 − 4)
    f3 = 2v^2 + 2u v + (3u^2 − 5)

First elimination in `w`: both inputs degree 2, Sylvester order 4, inside the verified cone. Resultant in `v` has degree 4 (leading term of `(b−d)^2` is `4v^4`, no cancellation). Second elimination against `f3` (degree 2 in `v`): Sylvester order 6, past the broken `n = 5` table. A 1683 expansion of that second determinant is the wrong sign rule. The prem of the same two polynomials does not consult the shuffle.

## Forward candidates

- U-1. Stop equating the T4 tag with Bareiss. Depth ≥ 2 integer Schur divides by the previous pivot. Falsifier: an `n ≤ 8` nonsingular integer matrix whose 直除 stage bits stay equal to the Bareiss stage bits at every stage after the first. M6 is a counterexample to the equality.
- U-2. When residues arrive on a non-coprime family, the digits fed to `garner_center` are the valuation digits, and the pairwise gcd test stays in front. Falsifier: a second modulus divisible by 2 that is coprime to 256. None exists. Falsifier 2: `coprime_descending` on `[256,192,240,251,257]` retains the factor 15. It returns a product short by 15.
- U-3. Use the geometric weight-0 / weight-1 enclosure when the polygon inclusion is the certificate. Use zōyaku past column `m = 1` only where the error spectrum is the even powers `4^{−m}`, which is the polynomial-jet case their note already makes exact over Q. The quarter-circle trapezoid is the witness that column `m = 1` with weight `1/3` is the wrong constant.
- U-4. 盈不足 plus a bound on the second divided difference, plus uniqueness in the bracket, shrinks `[1, 2]` to `[4/3, 17/12]` for `x^2 − 2`. The cubic with three roots is the witness that the point alone is not a certificate.
- U-5. Keep power-sum certificates in the binomial basis (integer heads). The monomial form pays denominators `30, 3, 2, 5` at `p = 4`. Ruisai is the recurrence that packs those monomials into one sequence `B_j`.

Refused: calling 直除 a Bareiss run; calling pairwise LCM a 定数 construction; calling the weight `1/3` a Romberg tableau; identifying the 2-power digit assignment with the mod-4 Hurwitz block; claiming the tai-grid product is a different Cauchy product from the cleared table.
