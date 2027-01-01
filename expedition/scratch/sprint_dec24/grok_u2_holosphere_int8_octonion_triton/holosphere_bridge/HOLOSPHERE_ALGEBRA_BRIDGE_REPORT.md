# HoloSphere algebra bridge

This note records exact integer W8A8 hypercomplex layers and the byte, multiply, and INT32 bounds that go with them. Every figure is a closed-form integer count or a pure Python integer check from `holosphere_bridge/hypercomplex_rns_layers.py`. Device time is not part of this report.

A square layer of logical width `d` stores one algebra element per input and output channel. With `n` real components, the shared int8 weight tensor is `n * d * d` bytes. The dense real map on the unfolded `n * d` lanes stores `n * n * d * d` int8 coefficients, and the FP32 copy of that dense map stores four bytes per coefficient. One token, with contraction length `d`, costs `d * d` algebra products. `naive_hypercomplex_muls` counts a full bilinear product (`n * n` real multiplies). `split_matrix_muls` counts the split or structure-constant product. `dense_real_muls` is the unfolded real matvec, `(n * d) * (n * d)`. For every algebra below, the naive count equals the dense count. The split column is the reduction.

The widths `d in {64, 128, 256, 512, 1024}` are evaluated by those formulas. The script checks the formulas at each width. It does not execute a width-1024 matrix product. The integer parity checks are products and short dots. They do not depend on `d`.

Cache budgets used below: 4 MiB is 4,194,304 bytes, 24 MiB is 25,165,824 bytes. A tensor fits when its byte count is less than or equal to the budget. Copy counts are integer division of the budget by the tensor size.

## Architectures

| Algebra | n | Naive muls | Split muls | Reduction | Compression | Lane rank S | Rule |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| Gaussian Z[i] | 2 | 4 | 2 | 2 | 2 | 1 | Two scalar channels when `p = 1 (mod 4)` |
| Eisenstein Z[w] | 2 | 4 | 2 | 2 | 2 | 1 | Two scalar channels when `p = 1 (mod 3)`. The product `bd` is shared, so the expanded form is 4 multiplies |
| Lipschitz / Hurwitz | 4 | 16 | 8 | 2 | 4 | 2 | Hamilton product on Z^4. Odd prime only for the M_2(F_p) form (8 multiplies) |
| Dirac Cl(3,1) | 16 | 256 | 64 | 4 | 16 | 4 | Witness-free M_4(Z). Generator entries lie in `{-1, 0, +1}`. No Lagrange pair |
| Spin(6) Cl(0,6) | 64 | 4096 | 512 | 8 | 64 | 8 | M_8(Z) on the monomial basis. Image index `2^96`. Isomorphism modulo every odd prime |
| Zorn E8 | 8 | 64 | 32 | 2 | 8 | 4 | 32-term vector-matrix product. Not an associative matrix ring. Channel 0 is `& 0xFF` |

Compression is the parameter ratio `n`, shared int8 against dense int8. The Zorn multiply reduction is 2 (64 down to 32). Its parameter compression is 8. Those are different ratios.

Dirac and Spin(6) packing is a sum of coefficients against 0, +1, -1 matrices. The following matrix product is 64 or 512 multiplies of those integer entries. The entries are wider than int8 before an odd-prime reduction. The multiply counts are operation counts, not a claim that every intermediate fits in int8.

Gaussian and Eisenstein split counts are the per-token contraction after weights are stored as the two scalar channels. Encoding one activation element is two extra multiplies by the root and is outside `split_matrix_muls`.

## Integer parity

The script's aggregate `integer_drift` is 0.

Gaussian and Eisenstein, prime 241 (241 is 1 mod 4 and 1 mod 3):

- `decode(encode(x)) = x` for every residue pair.
- The encoding of every residue pair equals the linear combination of the two axis encodings.
- Basis products match, and every field element times each basis element matches on both sides.
- Every int8 element `(a, b)` in `-128..127` times `(b, a)` matches after centering.
- 4096 LCG pairs match.
- A width-4 int8 layer matches between the Cayley sum and the split sum, after centering.
- The integer rotor `(a, b)` equals the real block `[[a, -b], [b, a]]` on that same int8 family.
- The same family matches the Eisenstein left block `[[a, -b], [b, a - b]]`.

Hurwitz, prime 251:

- All 16 basis products match the M_2 product and both the left and right 4 by 4 real blocks. Both sides are bilinear, and the four basis elements round-trip through M_2, so the identity covers the whole algebra over that field.
- 256 further int8 pairs match after centering.
- A width-3 int8 layer matches the Cayley sum over Z and the centered M_2 sum.
- All 8 Lipschitz units (norm 1) sandwich 32 int8 vectors. The sandwich equals left multiply by the unit, then right multiply by the conjugate. The norm is unchanged.
- The 2-power M_2 channel is rejected. In the Hurwitz order with basis `{1, i, j, w}`, `w = (1 + i + j + k) / 2`, the element `pi = 1 + i` is nonzero mod 2 and `pi^2 = 2 i` is zero mod 2. The map `x |-> pi x pi` sends each of the four basis elements into `2 O_D4`. The map is Z-linear, so it sends the whole order into `2 O_D4`. Separately, `j - 1` is nonzero mod 2 and the M_2 formula at modulus 2 sends it to the zero matrix.

Dirac Cl(3,1), over Z:

- All 256 monomial products match the 4 by 4 matrix product. Gram scale is 4. The basis-change determinant has 2-valuation 16.
- Generator squares are `+1, +1, +1, -1`, distinct generators anticommute, and every generator entry is in `{-1, 0, +1}`.
- 8 int8 products and a width-2 int8 layer match the matrix form with integer error 0.
- The spinor block is the packed matrix times a 4-column. It agrees on all 16 by 16 basis pairs and all 4 axis spinors, and on 16 int8 samples. `rho(ab) v = rho(a) rho(b) v`.
- Lagrange witnesses used: 0.

Spin(6) Cl(0,6), over Z:

- All 4096 monomial products match the 8 by 8 matrix product. Gram scale is 8. The basis-change determinant has 2-valuation 96.
- 4 int8 products and a width-2 int8 layer match with integer error 0.

Zorn:

- All 64 basis products agree across the vector formula, the 32-term list, and the Cayley table.
- All 65,536 pairs modulo 2 agree.
- The two-sided ideal generated by each of the 255 nonzero elements of Zorn(F_2) is the whole algebra. Proper nonzero ideals found: 0. The split idempotents `e1 = (1, 0, ..., 0)` and `e2 = (0, ..., 0, 1)` square to themselves and multiply to 0. The unit `(1, 0, 0, 0, 0, 0, 0, 1)` has norm 1.
- On 128 int8 pairs, the norm multiplies, the product matches the Cayley table, and reduction modulo 2, 256, 251, and 241 is a homomorphism.
- `& 0xFF` agrees with remainder modulo 256 on `-2048..2048` and on the sample products, including negative values. Masking after every term agrees with masking the finished coordinate.
- Garner lift on channels `(256, 251, 241, 239)`, product `3,701,081,344`, then centering into `[-M/2, M/2)`, reproduces 32 int8 products and one int8 dot of length 4 with error 0.
- The concrete pair with left `(-128, -128, -128, -128, 0, 0, 0, 0)` and right `(-128, 0, 0, 0, -128, -128, -128, 0)` puts `4 * 128 * 128 = 65,536` in coordinate 0. That is why the signed lane rank is 4.
- A width-3 int8 layer matches the Cayley table with error 0.
- Those CRT checks cover dots whose coordinates sit under `M/2`. A contraction long enough to leave that range needs more odd prime channels before the centered lift is unique. The bitmask homomorphism itself does not depend on that range.

## Layer bytes and one-token multiplies

Shared int8 is `n * d * d`. Dense int8 is `n` times larger. Dense FP32 is four times the dense int8 size. Naive multiplies equal dense multiplies. Split multiplies are the naive count divided by the reduction in the architecture table.

| Algebra | d | Shared int8 | Dense int8 | Dense FP32 | 4 MiB shared | 24 MiB shared | 4 MiB dense int8 | 24 MiB dense int8 | Naive / dense muls | Split muls |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Gaussian | 64 | 8192 | 16384 | 65536 | yes | yes | yes | yes | 16384 | 8192 |
| Gaussian | 128 | 32768 | 65536 | 262144 | yes | yes | yes | yes | 65536 | 32768 |
| Gaussian | 256 | 131072 | 262144 | 1048576 | yes | yes | yes | yes | 262144 | 131072 |
| Gaussian | 512 | 524288 | 1048576 | 4194304 | yes | yes | yes | yes | 1048576 | 524288 |
| Gaussian | 1024 | 2097152 | 4194304 | 16777216 | yes | yes | yes | yes | 4194304 | 2097152 |
| Eisenstein | 64 | 8192 | 16384 | 65536 | yes | yes | yes | yes | 16384 | 8192 |
| Eisenstein | 128 | 32768 | 65536 | 262144 | yes | yes | yes | yes | 65536 | 32768 |
| Eisenstein | 256 | 131072 | 262144 | 1048576 | yes | yes | yes | yes | 262144 | 131072 |
| Eisenstein | 512 | 524288 | 1048576 | 4194304 | yes | yes | yes | yes | 1048576 | 524288 |
| Eisenstein | 1024 | 2097152 | 4194304 | 16777216 | yes | yes | yes | yes | 4194304 | 2097152 |
| Hurwitz | 64 | 16384 | 65536 | 262144 | yes | yes | yes | yes | 65536 | 32768 |
| Hurwitz | 128 | 65536 | 262144 | 1048576 | yes | yes | yes | yes | 262144 | 131072 |
| Hurwitz | 256 | 262144 | 1048576 | 4194304 | yes | yes | yes | yes | 1048576 | 524288 |
| Hurwitz | 512 | 1048576 | 4194304 | 16777216 | yes | yes | yes | yes | 4194304 | 2097152 |
| Hurwitz | 1024 | 4194304 | 16777216 | 67108864 | yes | yes | no | yes | 16777216 | 8388608 |
| Dirac | 64 | 65536 | 1048576 | 4194304 | yes | yes | yes | yes | 1048576 | 262144 |
| Dirac | 128 | 262144 | 4194304 | 16777216 | yes | yes | yes | yes | 4194304 | 1048576 |
| Dirac | 256 | 1048576 | 16777216 | 67108864 | yes | yes | no | yes | 16777216 | 4194304 |
| Dirac | 512 | 4194304 | 67108864 | 268435456 | yes | yes | no | no | 67108864 | 16777216 |
| Dirac | 1024 | 16777216 | 268435456 | 1073741824 | no | yes | no | no | 268435456 | 67108864 |
| Spin(6) | 64 | 262144 | 16777216 | 67108864 | yes | yes | no | yes | 16777216 | 2097152 |
| Spin(6) | 128 | 1048576 | 67108864 | 268435456 | yes | yes | no | no | 67108864 | 8388608 |
| Spin(6) | 256 | 4194304 | 268435456 | 1073741824 | yes | yes | no | no | 268435456 | 33554432 |
| Spin(6) | 512 | 16777216 | 1073741824 | 4294967296 | no | yes | no | no | 1073741824 | 134217728 |
| Spin(6) | 1024 | 67108864 | 4294967296 | 17179869184 | no | no | no | no | 4294967296 | 536870912 |
| Zorn | 64 | 32768 | 262144 | 1048576 | yes | yes | yes | yes | 262144 | 131072 |
| Zorn | 128 | 131072 | 1048576 | 4194304 | yes | yes | yes | yes | 1048576 | 524288 |
| Zorn | 256 | 524288 | 4194304 | 16777216 | yes | yes | yes | yes | 4194304 | 2097152 |
| Zorn | 512 | 2097152 | 16777216 | 67108864 | yes | yes | no | yes | 16777216 | 8388608 |
| Zorn | 1024 | 8388608 | 67108864 | 268435456 | no | yes | no | no | 67108864 | 33554432 |

Crossings of the shared int8 tensor:

- Gaussian and Eisenstein at `d = 1024` are 2,097,152 bytes. That is 2 copies in 4 MiB and 12 copies in 24 MiB. Dense int8 at the same width is 4,194,304 bytes, equal to 4 MiB.
- Hurwitz at `d = 1024` is 4,194,304 bytes, equal to 4 MiB (1 copy, 6 copies in 24 MiB). Dense int8 is 16,777,216 bytes and fits only in 24 MiB.
- Dirac shared weights equal 4 MiB at `d = 512` and are 16,777,216 bytes at `d = 1024` (1 copy in 24 MiB, 0 copies in 4 MiB).
- Spin(6) shared weights equal 4 MiB at `d = 256`, are 16,777,216 bytes at `d = 512` (24 MiB only), and are 67,108,864 bytes at `d = 1024` (0 copies in either cache).
- Zorn shared weights are 2,097,152 bytes at `d = 512` (2 copies in 4 MiB) and 8,388,608 bytes at `d = 1024` (3 copies in 24 MiB, 0 copies in 4 MiB).

Single-product tiles, separate from the wide layer:

| Tile | Bytes | Copies in 4 MiB | Copies in 24 MiB |
| --- | ---: | ---: | ---: |
| Spin(6) / M_8 int8 matrix | 64 | 65536 | 393216 |
| W8A8 triple of that matrix (left, right, output) | 192 | 21845 | 131072 |
| One Zorn element | 8 | 524288 | 3145728 |
| W8A8 triple of one Zorn element | 24 | 174762 | 1048576 |

24 MiB divided by 192 is exactly 131,072. The 4 MiB triple count 21,845 leaves a 64-byte remainder.

The sum of shared int8, dense int8, dense FP32, and split multiplies over the 30 layer rows is the footprint checksum `32,007,602,176`.

## INT32 lane and the conservation identity

The extreme int8 product is `(-128) * (-128) = 16,384`. A split lane of rank `S` accumulates `S` such products at each step of a contraction of length `K`. The closed form is `K * S * 128 * 128`. A loop of 64 worst-case scalar products equals that closed form (`1,048,576`).

`K_1 = 131,056`. For each rank `S` in `{1, 2, 4, 8, 16}`, the operational length is `K_op = K_1 / S`. Then `S * (K_op / K_1) = 1` as an exact rational. The peak at every one of those five pairs is `2,147,221,504`. That is strictly below `2^31 = 2,147,483,648` and at most `2^31 - 1 = 2,147,483,647`.

`131,072 * 128 * 128 = 2,147,483,648 = 2^31`, which is outside signed int32.

The sharp safe length is `floor((2^31 - 1) / (S * 128 * 128))`. The next integer exceeds `2^31 - 1`. The operational length is the member of the divisible family. For `S < 16`, `K_op + 1` is still inside int32. At `S = 16` the two bounds are both 8,191.

| S | K_op | K_sharp | S * K_op / K_1 | Peak at K_op | Used by |
| ---: | ---: | ---: | --- | ---: | --- |
| 1 | 131056 | 131071 | 1/1 | 2147221504 | Gaussian, Eisenstein |
| 2 | 65528 | 65535 | 1/1 | 2147221504 | Hurwitz M_2 |
| 4 | 32764 | 32767 | 1/1 | 2147221504 | Dirac M_4, signed Zorn (4 terms) |
| 8 | 16382 | 16383 | 1/1 | 2147221504 | Spin(6) M_8 at radius 128 |
| 16 | 8191 | 8191 | 1/1 | 2147221504 | Family check only |

Two tighter radii, same accumulator shape:

- Spin(6) tiles whose entries are centered residues modulo 251 lie in `-125..125`. With `S = 8`, the last safe length is 17,179 and the peak is `2,147,375,000`. Length 17,180 peaks at `2,147,500,000`, which is above `2^31 - 1`. This is the centered-residue bound. The radius-128 row above is the bound for raw int8 entries.
- The Zorn uint8 channel, before the mask, has four terms of `255 * 255 = 65,025`. The last safe length is 8,256. Length 8,257 exceeds `2^31 - 1`.

`K_max` limits the contraction that feeds one int32 lane. It is independent of the layer width `d`. The L2 section limits stored bytes. The two constraints are separate.

## Algebraic channel counts

Recomputed from coprime descending tables. The bit budget is `2^(bits + 9) + 2^(bits - 11)`. A split modulus contributes 2 channels. An inert modulus contributes 3. The printed pair is the minimum channel count, with the split and inert moduli that achieve it.

| Bits | Gaussian channels | Gaussian (split, inert) | Eisenstein channels | Eisenstein (split, inert) |
| ---: | ---: | --- | ---: | --- |
| 90 | 28 | 11, 2 | 27 | 12, 1 |
| 128 | 39 | 18, 1 | 38 | 19, 0 |
| 180 | 58 | 20, 6 | 57 | 21, 5 |
| 204 | 68 | 19, 10 | 66 | 21, 8 |

At 180 bits the Eisenstein plan is 57 channels (21 split moduli and 5 inert moduli). The Gaussian plan at the same budget is 58 channels (20 split and 6 inert).

## FP32 baseline

Binary32 rounding is the only use of floating point in the script. `2^24 + 1 = 16,777,217` rounds to `16,777,216`. The gap is 1. The integer rounder and `math.frexp` / `math.ldexp` agree on that value.

A running binary32 sum of 1,041 copies of `127 * 127 = 16,129` finishes at `16,790,288`. The exact integer sum is `16,790,289`. The drift is 1. The integer lane holds `16,790,289` with no rounding.

Clipping into int8 is a separate residual. On the sample `{200, -200, 127, -128, 0, 128, -129}` the total absolute clip is 147. Algebraic drift is measured after values are already inside int8.

## Script check

`python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` print the same stdout. Its SHA-256 is `0fd22ce494e2d1440e3447ac05002db6006ba1e4ec61584dfa0ca84885f9445b`.

The layer script contains 0 `assert` statements. The success record ends with `integer_drift 0` and `status pass`.
