# Mixed-Radix Zorn Fused MMA Schedule

This schedule is the silicon image of exact Coxeter E8 octonion matrix multiplication. One output coordinate is a sum of four bilinear terms. Eight such coordinates are eight real GEMMs whose inner width is `4K`. Channel 0 is modulus `256`. Its reduction is the mask `acc & 0xFF`. Odd channels are the descending primes `251, 241, 239, 233, ...`. A Garner lift returns the signed integer. Byte counts below are exact. They are not measured device times.

## 1. Channel map

| Lane | Modulus | MMA kind | Epilogue |
| --- | --- | --- | --- |
| 0 | 256 | unsigned `u8` x `u8` to `s32` | `acc & 0xFF`, store `u8` |
| 1.. | odd prime `p <= 251` | signed `s8` x `s8` to `s32` | centered residue in `[-floor(p/2), floor(p/2)]` |

`256 = 2**8`, so the free channel adds exactly 8.00 bits. The odd-prime count that reaches a product of at least `2**bits` drops by one:

| Target bits | Odd primes without 256 | Odd primes with 256 | Total lanes with the free channel |
| --- | --- | --- | --- |
| 64 | 9 | 8 | 9 |
| 128 | 17 | 16 | 17 |
| 180 | 24 | 23 | 24 |
| 256 | 36 | 35 | 36 |

The 8-prime and 23-prime prefixes sit inside the descending coprime residue table that starts at 256. Channel 0 never divides and never multiplies by a Barrett or Montgomery constant.

Hurwitz `D4` does not receive lane 0. In `O_D4 / (2)` the element `1 + i` is nonzero and squares to `0`. The two-sided ideal it generates has four elements, `{0, 1+i, i+j, 1+j}`, and that ideal squares to `0`. It is the Jacobson radical. `M_2(F_2)` has no nonzero nilpotent two-sided ideal, so the rings are not isomorphic. Separately, squares modulo 4 are `0` and `1`, and sums of two squares modulo 4 are `0`, `1`, and `2`. They never equal `3`, which is `-1`. Therefore `a**2 + b**2 = -1` has no solution modulo 4 and none modulo 256. The `M_2` coefficient pair does not exist on the free channel. Odd primes keep the `M_2` image. At `p = 251` the same formula is a ring homomorphism.

`Zorn(F_2)` is the opposite case. Every one of the 255 nonzero elements generates the unit ideal as a two-sided ideal, so the radical is zero and lane 0 is a legal split.

## 2. MMA atoms

Preferred atom, Ampere and later, PTX:

```
mma.sync.aligned.m16n8k32.row.col.s32.u8.u8.s32
mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32
```

Lane 0 uses the unsigned form. Odd lanes use the signed form. Centered residues of every odd prime at most 251 lie in `[-125, 125]`, which fits in signed int8. The unsigned corner `255 * 255` is reserved for lane 0 and for any odd lane that stores a nonnegative residue.

WMMA fallback, Turing and later, when the PTX `m16n8k32` atom is not selected:

```
wmma::fragment<wmma::matrix_a, 16, 16, 16, unsigned char, wmma::row_major>
wmma::fragment<wmma::matrix_b, 16, 16, 16, unsigned char, wmma::col_major>
wmma::fragment<wmma::accumulator, 16, 16, 16, int>
```

The signed WMMA fragments replace `unsigned char` with `signed char`. A WMMA `k16` step is half of one MMA `k32` step. The K-pipeline below counts MMA `k32` steps. On the WMMA path each of those steps is two `k16` instructions and the same int32 accumulator.

Triton lowers `tl.dot` on int8 tiles with an int32 accumulator to these atoms. The tile constants are `BLOCK_M = 128`, `BLOCK_N = 128`, `BLOCK_K = 32`, `num_stages = 2`.

## 3. CTA tile and the 8-GEMM 4K pipeline

One cooperative thread array owns a `128 x 128` output tile of one Zorn component.

| Quantity | Value |
| --- | --- |
| Warps | 8 (256 threads) |
| Warp grid | 4 along M, 2 along N |
| Warp output | 32 x 64 |
| MMA atoms per warp per `k32` step | `(32/16) * (64/8) = 16` |
| K stage | 32 |

Zorn components, in order, are `(a, u1, u2, u3, v1, v2, v3, b)`. The eight panels of A and of B are loaded once per stage. Each component GEMM consumes four of them. The four right-hand panels carry the cross-product signs, so every fused product is a plain sum of four int8 dots:

```
a  = dot((a,  u1, u2, u3), (c,  z1, z2, z3))
u1 = dot((a,  u1, v2, v3), (w1, d, -z3, z2))
u2 = dot((a,  u2, v3, v1), (w2, d, -z1, z3))
u3 = dot((a,  u3, v1, v2), (w3, d, -z2, z1))
v1 = dot((v1, b,  u2, u3), (c,  z1, w3, -w2))
v2 = dot((v2, b,  u3, u1), (c,  z2, w1, -w3))
v3 = dot((v3, b,  u1, u2), (c,  z3, w2, -w1))
b  = dot((v1, v2, v3, b ), (w1, w2, w3, d ))
```

The eight GEMMs run one after another on the same register accumulator. That keeps the accumulator file at one `32 x 64` int32 tile per warp. Four passes of length `K` produce the inner width `4K`. Instruction count per warp per octonion stage of length 32, for all eight components:

```
16 atoms * 4 passes * 8 components = 512 MMA instructions
```

A negated panel is a second smem view, not a second load: each byte `r` is replaced by `modulus - r` when `r != 0`, and by `0` when `r == 0`. On lane 0, `modulus` is 256, so the negation is a byte subtract from zero in two's complement, which is free. The int32 accumulator then only adds.

## 4. Shared memory

Two stages are in flight. Each stage holds eight int8 panels of A and eight int8 panels of B.

```
A panel: 128 * 32 = 4096 bytes, row major, leading dimension 32
B panel: 32 * 128 = 4096 bytes, row major, leading dimension 128
A stage: 8 * 4096 = 32768 bytes
B stage: 8 * 4096 = 32768 bytes
One stage: 65536 bytes
Double buffer: 2 * 65536 = 131072 bytes
```

131072 bytes is 128 KiB. Each panel is a multiple of 128 bytes, so 128-byte shared-memory alignment needs no extra pad.

Layout of one stage, byte offsets:

```
A[p] starts at p * 4096, for p in 0..7
B[p] starts at 32768 + p * 4096, for p in 0..7
```

Stage 1 starts at byte 65536 and repeats the same offsets. The producer warp-group fills stage `s ^ 1` while the consumers read stage `s`. After the four passes of one component, the accumulator stays in registers. It is not written back to shared memory between panels.

## 5. L2 residency

An int8 Zorn weight has eight lanes. A resident B tile of width `BN = 128` and contraction length `K` occupies

```
8 * K * 128 = 1024 * K bytes
```

The matching A tile of height 128 occupies the same number of bytes. MiB means `2**20` bytes. 4 MiB is 4194304 bytes. 24 MiB is 25165824 bytes.

Weight tile alone (`1024 * K` bytes):

| K | Bytes | Fits in 4 MiB | Fits in 24 MiB |
| --- | --- | --- | --- |
| 1024 | 1048576 | yes | yes |
| 2048 | 2097152 | yes | yes |
| 4096 | 4194304 | yes, exact fill | yes |
| 8192 | 8388608 | no | yes |
| 24576 | 25165824 | no | yes, exact fill |
| 24577 | 25166848 | no | no |

A and B together (`2048 * K` bytes):

| K | Bytes | Fits in 4 MiB | Fits in 24 MiB |
| --- | --- | --- | --- |
| 1024 | 2097152 | yes | yes |
| 2048 | 4194304 | yes, exact fill | yes |
| 2049 | 4196352 | no | yes |
| 12288 | 25165824 | no | yes, exact fill |
| 12289 | 25167872 | no | no |

A square layer with `K = N = 4096` stores `8 * 4096 * 4096 = 134217728` weight bytes, which is 128 MiB. That tensor does not fit in a 24 MiB L2. The schedule keeps one `BN = 128` slice hot. At `K = 4096` that slice is 4194304 bytes and fills a 4 MiB L2 exactly. The next N-slice is prefetched into the other half of a 24 MiB L2: six such slices are 25165824 bytes and fill 24 MiB exactly.

Output of one CTA, after the epilogue, is eight `128 x 128` byte planes, one per component:

```
8 * 128 * 128 = 131072 bytes
```

Lane 0 stores those bytes as `uint8`. Odd lanes store the centered int8 residue, also one byte per entry.

## 6. Epilogue

Lane 0, Triton shape:

```
acc = tl.zeros((BLOCK_M, BLOCK_N), dtype=tl.int32)
for panel in range(4):
    a = tl.load(a_panel[panel])
    b = tl.load(b_panel[panel])
    acc += tl.dot(a, b)
tl.store(out, (acc & 0xFF).to(tl.uint8))
```

`2**32` is divisible by 256, so an int32 wrap would still leave the low 8 bits correct on lane 0. The odd lanes do not have that property. The same int32 tile is retired at `K_BLOCK_MAX` so every odd residue is exact. Odd-lane epilogue subtracts a multiple of `p` and recenters into `[-floor(p/2), floor(p/2)]`. That step is the only place a reciprocal is allowed, and it is never used on lane 0.

The Garner digit of lane 0 is the masked byte. Later digits use the odd residues. The reconstructed integer lies in `[-M/2, M/2)`.

## 7. Split-K limits

The int8 limb bound is 128, because signed int8 reaches `-128` and `(-128) * (-128) = 16384`. One int32 accumulator must stay strictly below `2**31`. The pure power-of-two cutoff is

```
131072 * 128 * 128 = 2**31
```

which is not a positive int32 value. The published scalar block retires 16 steps earlier:

```
131056 * 128 * 128 = 2147221504 < 2**31
```

`131056` is the largest multiple of 16 below 131072, one WMMA `k16` chunk before the overflow. Split rank `S` divides both the budget and the gap:

| Engine | S | K_BLOCK_MAX | Overflow K | Gap |
| --- | --- | --- | --- | --- |
| Scalar RNS | 1 | 131056 | 131072 | 16 |
| Hurwitz D4, M_2, odd primes only | 2 | 65528 | 65536 | 8 |
| Dirac Cl(1,3) and Cl(3,1), M_4 | 4 | 32764 | 32768 | 4 |
| Spin(6) Cl(0,6), M_8 | 8 | 16382 | 16384 | 2 |

In every row, `S * K_BLOCK_MAX = 131056` and `S * overflow_K * 128 * 128 = 2**31`. The accumulator at `K_BLOCK_MAX` is 2147221504.

Spin(6) also has the tighter centered limb of the prime 251. Residues lie in `[-125, 125]`. The int32 identity is the fraction

```
(2**31 - 1) / (8 * 125 * 125) = 2147483647 / 125000
```

The greatest integer K that stays inside int32 is 17179, with accumulator 2147375000. K = 17180 has accumulator 2147500000, which is above 2147483647. The published block 16382 is below that onset. Its centered accumulator is `16382 * 8 * 125 * 125 = 2047750000`, still inside int32.

Coxeter E8 Zorn uses the 4K formulation, so each int32 lane adds four products per octonion step.

Signed corner, limb 128. The `a` and `b` coordinates of `(-128, ..., -128)` squared each equal `4 * 128 * 128 = 65536`.

```
K = 32767, accumulator = 2147418112 <= 2147483647
K = 32768, accumulator = 2147483648 > 2147483647
```

Unsigned corner, limb 255. The `a` coordinate of `(255, ..., 255)` squared equals `4 * 255 * 255 = 260100`.

```
K = 8256, accumulator = 2147385600 <= 2147483647
K = 8257, accumulator = 2147645700 > 2147483647
```

Those two integers are the signed and unsigned `K_BLOCK_MAX` of the Zorn engine. The software split launches a new K tile when the next octonion step would pass them. Lane 0 still masks with `& 0xFF` at the end of each retired tile.

## 8. Exact integer check that fixes the tile width

The same arithmetic, run in integers rather than on a device, reconstructs naive Zorn matrix products with zero disagreements. The shape is `M = 8`, `N = 8`, `K = 16`, from a fixed linear congruential stream.

| Inputs | Lanes | Odd primes | Primes past 251 | Product bits | Disagreements |
| --- | --- | --- | --- | --- | --- |
| signed 64-bit | 18 | 17 | none | 138 | 0 |
| signed 180-bit | 57 | 56 | 257, 263, 269 | 365 | 0 |

The 64-bit product fits in the primes at most 251. The 180-bit product needs three further odd primes because `16 * 4 * (2**179)**2 = 2**364`, and the centered window must satisfy `M/2 > 2**364`. The fused 4K GEMM matches the naive product on both shapes. Both corners `+/- 2**364` and `+/- 2**132` lift back to themselves through the same Garner map.
