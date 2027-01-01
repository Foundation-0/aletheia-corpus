# Exact representation selection for algebraic GEMM

Decision model for a specified workload `(algebra, M, N, K, target bits, reuse, signed, device)`. It picks one representation, one minimal exact modulus pool, and one packing strategy. Two workloads are executed bit-exact against a Python `int` oracle. The grid costs are model costs.

## Decision

On the achieved SM86 model (INT8/FP32 ratio taken from the published N=1024 Cl(0,6) GEMM-only times, FP64 at 1/64 of that FP32 rate), ordinary real matrix products stay on real INT8, real FP32, or real FP64 whenever the exact output fits in 53 bits. A cheaper Ozaki or RNS price at those widths is rejected on purpose. The specimen at N=1024 and 40 output bits selects `real_fp64` at 13270129 ns while rejected Ozaki FP32 prices at 1907654 ns.

Past 53 bits the model compares packed INT8, packed FP32, packed FP64, Ozaki FP32, Ozaki FP64, minimal split-INT8 RNS, and CPU multiprecision. A 2-limb INT16 pool is eligible only when the output is past the single-byte ceiling (floor 362 bits, log2 362.827805). INT16 is priced at min(INT8/4, FP32/2) with signed int32 tiles. It is not an INT16 tensor-core kernel, and it is not priced at the FP32 rate. Split INT8 RNS wins only when that price beats the strongest feasible packed or Ozaki baseline, the launch stops dominating, and the output still fits the byte pool. It loses on native real widths, on packed FP32/INT8 cells whose accumulator still fits 2^24 or 2^31, on Zorn's mod-256 mask, and on tiny shapes where a CPU call beats a GPU launch.

Algebraic MAC collapse is already present in the strongest real baseline: Howell-Lafon-8 for Hurwitz (8 MACs, not 16), M2(H) plus Howell-Lafon for Dirac (64 MACs, not 256), and one M8(Z) product for Cl(0,6) (512 MACs, not 4096). RNS does not get that collapse again. On Cl(0,6) the matrix embedding multiplies entry magnitudes by 8, which adds 3 bits per operand on the packed and Ozaki paths. Reduction modulo p absorbs that factor, because each residue stays at most 125. Zorn mod 256 stays non-associative: the executed associator is nonzero, so there is no matrix Karatsuba to select.

These statements are about the model. They are not silicon timings, not energy measurements, and not a license to move the 1:64 laptop ratio onto a 1:2 datacenter GPU.

## What was executed, and what is only a model

- Executed, 0 discrepancies: Howell-Lafon against the 16-multiply quaternion product, including a 6x6 non-commuting integer matrix product; Cl(0,6) generator relations, gram 8, determinant 2-valuation 96, monomial round trip, and a sampled geometric-product check against the M8 image; Zorn low-byte mask against the integer product; Cartan determinants det D4 = 4, det E7 = 2, det E8 = 1; Schur numerators at 64, 128, and 180 bit windows; Hurwitz layers and Cl(0,6) layers below.
- Model, not measured here: every grid latency, every crossover, both device transfers. Anchor arithmetic reproduces the published GEMM-only times: INT8 54585301 ns from ops/s 10071499357665, FP32 105600001 ns from ops/s 5206020964848. The published inputs were 54.5853 ms and 105.60 ms.
- Energy, clocks, power, temperature, and VRAM teardown: not measured. No GPU was launched.
- FP8 E4M3 2-slice was measured on [0.5, 1] and rejected. One-slice max abs error 0.031250000000, two-slice max abs error 0.000976562500. Both are nonzero, so the method is not a bit-exact candidate. The order-independent Ozaki guard is the integer test `K * (2^beta - 1)^2 < 2^mantissa` before any FP accumulation.

## Algebra taxonomy

| Algebra | d | School MACs | Reduced MACs | Collapse | Associative | Mod-2 note |
| --- | --- | --- | --- | --- | --- | --- |
| R | 1 | 1 | 1 | 1/1 | yes | negative control, no embedding |
| Hurwitz O_D4 | 4 | 16 | 8 | 2/1 | yes | det Cartan D4 = 4, even; pi=1+i squares to 2i |
| Dirac Cl(1,3) | 16 | 256 | 64 | 4/1 | yes | counted M2(H) plus Howell-Lafon, not re-derived here |
| Cl(0,6) Spin(6) | 64 | 4096 | 512 | 8/1 | yes | embeds in M8(Z), gram 8, det valuation 2^96, odd primes witness-free |
| Zorn E8 mod 256 | 8 | 64 | 32 | 2/1 | no | det Cartan E8 = 1, odd; mask `& 0xFF`; K unsigned 8256, K signed 32767 |

MAC columns are products per M*N*K. They are not speedups. Dirac's 64 is the counted identity 8 * (2N)^3 = 64 N^3. The executed exact Hurwitz baseline is Howell-Lafon-8. Gauss-12 is a larger counted MAC count and is not a separate selected algorithm.

## Modulus pools

All 53 odd primes at most 251 multiply to a pool of log2 333.876873 (floor 333 bits). A leading lane 256, reduced with `& 0xFF`, lifts that prime-only pool to log2 341.876873 (floor 341 bits). Replacing 3, 5, 7, 11, and 13 by 243, 125, 49, 121, and 169 keeps 53 odd factors, all pairwise coprime, all at most 251, all invertible for the factor-8 unpack, and all with balanced residues at most 125. That prime-power product has log2 354.827805. With the same 256 lane the ceiling is log2 362.827805 (floor 362). Zero extra INT8 lanes. The selector's single-byte pool is this prime-power set. The prime-only figures stay in the baseline catalog and are not overwritten.

Minimal pools by the exact product test (largest factors first, then the window with the smallest maximum). Prime-only counts are the baseline catalog. Prime-power counts are what the selector buys:

| B_out | Odd primes | 256 plus odd primes | Prime powers | 256 plus prime powers |
| --- | --- | --- | --- | --- |
| 64 | 9 | 9 | 9 | 9 |
| 128 | 17 | 17 | 17 | 17 |
| 180 | 24 | 24 | 24 | 24 |
| 256 | 36 | 36 | 35 | 35 |

A preregistered nominal list was 10, 19, 26, 37 primes for these four widths. The exact prime-only windows are 9, 17, 24, 36. The selector uses the product test on the prime-power universe, not the nominal list. Regime I means the output fits the prime-power byte ceiling. Regime II means an input width of 180 or 256 bits at N=1024. Those products overflow the 333.88-bit odd-prime pool, the 341.88-bit prime-only lane-0 pool, and the prime-power ceiling. The fallback uses odd primes through 32749. There is no INT16 tensor core: `16374^2` exceeds `2^24`, so the limb is not an exact FP32 product. The billed rate is min(INT8/4, FP32/2). The int32 tile width at residue 16374 is 8 for R, 4 for Hurwitz, 2 for Dirac, and 1 for Cl(0,6).

Garner (mixed radix) is the reconstruction. On the pool 256 plus the eight odd primes in (65000, 65521], log2(M) = 135.988634. Explicit-inverse CRT reaches a term of 152 bits and a running sum of 154 bits before the final reduction. Garner digits stay within 16 bits and the Horner value is already in `[0, M)`, so no final mod M is required.

Accumulator rule used for feasibility: `S * K * m_max^2 < 2^{31}` for signed INT8 lanes, with `S` the matrix grade (1, 2, 4, 8), and `m_max = floor(p/2)` on centered odd residues. Lane 256 is not tiled, because `2^{32}` is divisible by 256. The component-schoolbook product `K * d * B_max^2` is reported beside the engine limit and is not used to reject a packed kernel whose contraction is `S * K` rather than `d * K`. Zorn's published bounds are checked exactly: unsigned `4 * 8256 * 255^2 = 2147385600 <= 2^{31}-1`, and `K = 8257` raises. Signed limb 128 retires at `K = 32767`. The baseline catalog's signed int32 limit for 4 lanes at absolute value 255 is K=8256. Its unsigned analogue 16512 is not a safe int32 limit.

## Baseline catalog, kept separate

The exact-baseline catalog is an input, not a latency. Its MAC counts match the school and reduced columns above. Its CRT report is the prime-only pool: odd log2 333.88, lane-0 log2 341.88, minimal largest-first counts 9/17/24/36. Zorn is the only non-associative algebra and the only one whose native output is mod 256. Feasibility on that catalog is a yes/no certificate. It does not contain a wall time, and this selector does not call the catalog's timer.

Regime II at N=1024 from that catalog. Input widths 64 and 128 fit both prime-only pools for every algebra, so the int16 channel count is empty. Input widths 180 and 256 fit neither pool:

| Algebra | B_in | Worst bits | Fits 333 | Fits 341 | INT16 channels |
| --- | --- | --- | --- | --- | --- |
| R | 180 | 369 | False | False | 25 |
| R | 256 | 521 | False | False | 35 |
| hurwitz | 180 | 371 | False | False | 25 |
| hurwitz | 256 | 523 | False | False | 35 |
| dirac_cl13 | 180 | 373 | False | False | 25 |
| dirac_cl13 | 256 | 525 | False | False | 36 |
| cl06 | 180 | 375 | False | False | 26 |
| cl06 | 256 | 527 | False | False | 36 |
| e8_zorn_mod256 | 180 | 371 | False | False | 25 |
| e8_zorn_mod256 | 256 | 523 | False | False | 35 |

## SRAM bank tuples

Axis order is row, column, diagonal, anti-diagonal. N=32 XOR `c xor r` is (1, 1, 32, 32). N=32 affine `c + 3r` mod 32 is (1, 1, 4, 2). N=31 affine `c + 2r` mod 31 is (1, 1, 1, 1). No affine coefficient mod 32 is 1-way on all four axes. The selector bills the affine worst axis (4) on the shared-memory pack inside encode only. The XOR factor 32 is not billed. Neither tuple enters the MAC ratio or the CRT bit width.

## Packed FP32 and INT8 on Cl(0,6), 24-bit output

The embedding multiplies the contraction length by 8 and the entry magnitude by 8. Packed FP32 is legal only while `K_eff * amax^2 < 2^24` and the requested width is at most 24. Packed INT8 also needs `amax <= 127` and `K_eff * amax^2 < 2^31`.

| N | b_in | amax | K_eff | Product | Packed FP32 | Packed INT8 | INT16 | Selector | Model ns |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 32 | 6 | 256 | 256 | 16777216 | False | False | False | split_int8_rns | 24714 |
| 64 | 5 | 128 | 512 | 8388608 | True | False | False | packed_algebra_fp32 | 43794 |
| 256 | 4 | 64 | 2048 | 8388608 | True | True | False | packed_algebra_int8 | 934879 |
| 512 | 4 | 64 | 4096 | 16777216 | False | True | False | packed_algebra_int8 | 7121091 |

At N=32 the product equals 2^24 and amax is 256, so both packed FP32 and packed INT8 are refused and the selector is split INT8 RNS. At N=64 the product drops under 2^24 but amax is 128, so packed FP32 is the exact one-GEMM baseline and packed INT8 is refused. At N=256 both packed paths fit, and the INT8 rate wins. At N=512 the product again equals 2^24, packed FP32 is refused, and packed INT8 still fits because amax is 64 and the product is under 2^31. The 24-bit Cl(0,6) crossover is not monotone: RNS wins where the packed mantissa or the INT8 lane is exhausted, and it loses where one exact packed GEMM remains legal. INT16 is absent on all four rows.

## Negative control, algebra R

Grid rows with algebra R and `B_out <= 53`: 22. Rows whose selection left `{real_int8, real_fp32, real_fp64}`: 0.

Gate specimen, square N=1024, 40-bit exact output, reuse 1, achieved SM86 model:

| Path | Model ns | Role |
| --- | --- | --- |
| real_fp64 | 13270129 | selected |
| ozaki_fp32 | 1907654 | rejected by the real gate |
| ozaki_fp64 | 13270129 | rejected by the real gate |
| wide_rns_64 | 1076947 | rejected by the real gate |
| mp_naive | 536871028 | rejected by the real gate |

Above 53 bits the gate opens. RNS is selected only when its model time beats packed INT8, packed FP32, packed FP64, and both Ozaki prices on the cells where those baselines are exact. That comparison is inside the grid, not a separate override.

## Selector against every fixed representation

Workloads in the grid: 110. The selector is the exact argmin of this cost model, with a fixed tie break. In-model result: ties 110, losses 0, worst regret 0 ppm. Total selector ns 1170491022, total oracle ns 1170491022.

Regret of each forced representation against the per-workload oracle, on the cells where that representation is exact. A loss means the forced choice was strictly slower than the selector. Win would mean the forced choice beat the oracle, which the argmin forbids.

| Representation | Feasible | Tie | Loss | Worst regret | Mean regret |
| --- | --- | --- | --- | --- | --- |
| real_int8 | 6 | 6 | 0 | 0.000000 | 0.000000 |
| real_fp32 | 8 | 2 | 6 | 0.859469 | 0.796791 |
| real_fp64 | 22 | 14 | 8 | 105.069617 | 0.561390 |
| packed_algebra_int8 | 9 | 9 | 0 | 0.000000 | 0.000000 |
| packed_algebra_fp32 | 11 | 4 | 7 | 0.912715 | 0.870806 |
| packed_algebra_fp64 | 23 | 0 | 23 | 119.130522 | 29.801643 |
| zorn_mod256 | 2 | 1 | 1 | 0.013701 | 0.006546 |
| karatsuba_exact | 56 | 0 | 56 | 4882.110494 | 454.313971 |
| ozaki_fp32 | 88 | 12 | 76 | 33.319064 | 22.452481 |
| ozaki_fp64 | 88 | 0 | 88 | 171.166986 | 121.167759 |
| wide_rns_64 | 40 | 3 | 37 | 7.834694 | 1.247816 |
| wide_rns_128 | 61 | 19 | 42 | 15.659292 | 1.049812 |
| wide_rns_180 | 62 | 1 | 61 | 22.505816 | 1.802653 |
| wide_rns_256 | 82 | 19 | 63 | 33.264638 | 1.325490 |
| split_int8_rns | 82 | 58 | 24 | 2.944321 | 0.049539 |
| wide_rns_int16 | 6 | 6 | 0 | 0.000000 | 0.000000 |
| mp_naive | 88 | 0 | 88 | 39063.883900 | 3537.563941 |

In-model selector regret is zero when the tie count equals the grid size. The forced-representation regrets are the quantity that says how far a single fixed choice sits from the selector. `mp_naive` and the over-wide tiers are the expensive fixed choices. `real_fp64` is infeasible on most wide and algebraic cells, so its mean is only over the cells it can legally finish.

## Transfer regret (what a laptop choice does on another rate card)

The achieved-SM86 choice is repriced on two other cards and compared with the oracle of that card. Feasibility does not change. Only the rates change.

| Target card | Ties | Losses | Worst regret ppm | Worst case |
| --- | --- | --- | --- | --- |
| sm86 peak brochure | 96 | 8 | 1027680 | zorn 512x512x512 bits 24 reuse 16 chose ozaki_fp32 oracle split_int8_rns |
| hypothetical datacenter 1:2 FP64 | 89 | 15 | 2605857 | zorn 512x512x512 bits 24 reuse 16 chose ozaki_fp32 oracle split_int8_rns |

A zero transfer loss would mean the winner is stable across those rate cards. A positive loss is a concrete obstruction to carrying a laptop ranking onto peak tensor-core numbers or onto a 1:2 FP64 part.

## Crossovers on the achieved SM86 model

`N` rows: smallest square size at the stated output bits and reuse where split RNS is strictly faster than the best non-RNS feasible baseline. `threshold none` means it does not happen on 4..4096. `bits` rows: the `bits` column holds the square size, and the threshold is the smallest output width where RNS wins. `reuse` rows: the `reuse` column holds the square size, and the threshold is the smallest reuse where RNS wins.

| Kind | Algebra | Fixed parameter | Reuse or size | RNS wins at | RNS rep | Baseline it passed | Last size that still loses |
| --- | --- | --- | --- | --- | --- | --- | --- |
| N | R | 24 bits | 1 | none |  |  | 4096 |
| N | R | 53 bits | 1 | none |  |  | 4096 |
| N | R | 64 bits | 1 | 256 | wide_rns_64 | ozaki_fp32 | 128 |
| N | R | 128 bits | 1 | 128 | wide_rns_128 | ozaki_fp32 | 64 |
| N | R | 180 bits | 1 | 128 | wide_rns_180 | ozaki_fp32 | 64 |
| N | R | 256 bits | 1 | 64 | wide_rns_256 | ozaki_fp32 | 32 |
| N | R | 128 bits | 16 | 64 | wide_rns_128 | ozaki_fp32 | 32 |
| N | R | 256 bits | 64 | 32 | wide_rns_256 | ozaki_fp32 | 16 |
| N | hurwitz | 24 bits | 1 | none |  |  | 4096 |
| N | hurwitz | 53 bits | 1 | 128 | split_int8_rns | ozaki_fp32 | 64 |
| N | hurwitz | 64 bits | 1 | 128 | wide_rns_64 | ozaki_fp32 | 64 |
| N | hurwitz | 128 bits | 1 | 64 | wide_rns_128 | ozaki_fp32 | 32 |
| N | hurwitz | 180 bits | 1 | 64 | wide_rns_180 | ozaki_fp32 | 32 |
| N | hurwitz | 256 bits | 1 | 32 | wide_rns_256 | ozaki_fp32 | 16 |
| N | hurwitz | 128 bits | 16 | 32 | wide_rns_128 | ozaki_fp32 | 16 |
| N | hurwitz | 256 bits | 64 | 16 | wide_rns_256 | ozaki_fp32 | 8 |
| N | dirac | 24 bits | 1 | none |  |  | 4096 |
| N | dirac | 53 bits | 1 | 64 | split_int8_rns | ozaki_fp32 | 32 |
| N | dirac | 64 bits | 1 | 64 | wide_rns_64 | ozaki_fp32 | 32 |
| N | dirac | 128 bits | 1 | 32 | wide_rns_128 | ozaki_fp32 | 16 |
| N | dirac | 180 bits | 1 | 32 | wide_rns_180 | ozaki_fp32 | 16 |
| N | dirac | 256 bits | 1 | 16 | wide_rns_256 | ozaki_fp32 | 8 |
| N | dirac | 128 bits | 16 | 16 | wide_rns_128 | ozaki_fp32 | 8 |
| N | dirac | 256 bits | 64 | 8 | wide_rns_256 | ozaki_fp32 | 4 |
| N | cl06 | 24 bits | 1 | 32 | split_int8_rns | ozaki_fp32 | 4096 |
| N | cl06 | 53 bits | 1 | 32 | split_int8_rns | ozaki_fp32 | 16 |
| N | cl06 | 64 bits | 1 | 32 | wide_rns_64 | ozaki_fp32 | 16 |
| N | cl06 | 128 bits | 1 | 16 | wide_rns_128 | ozaki_fp32 | 8 |
| N | cl06 | 180 bits | 1 | 16 | wide_rns_180 | ozaki_fp32 | 8 |
| N | cl06 | 256 bits | 1 | 8 | wide_rns_256 | ozaki_fp32 | 4 |
| N | cl06 | 128 bits | 16 | 8 | wide_rns_128 | ozaki_fp32 | 4 |
| N | cl06 | 256 bits | 64 | 4 | wide_rns_256 | ozaki_fp32 | none |
| N | zorn | 24 bits | 1 | none |  |  | 4096 |
| N | zorn | 53 bits | 1 | 64 | split_int8_rns | ozaki_fp32 | 32 |
| N | zorn | 64 bits | 1 | 64 | wide_rns_64 | ozaki_fp32 | 32 |
| N | zorn | 128 bits | 1 | 32 | wide_rns_128 | ozaki_fp32 | 16 |
| N | zorn | 180 bits | 1 | 32 | wide_rns_180 | ozaki_fp32 | 16 |
| N | zorn | 256 bits | 1 | 16 | wide_rns_256 | ozaki_fp32 | 8 |
| N | zorn | 128 bits | 16 | 16 | wide_rns_128 | ozaki_fp32 | 8 |
| N | zorn | 256 bits | 64 | 8 | wide_rns_256 | ozaki_fp32 | 4 |
| bits | R | N=64 | reuse 1 | 256 | wide_rns_256 | ozaki_fp32 | scan |
| bits | R | N=64 | reuse 16 | 64 | wide_rns_64 | ozaki_fp32 | scan |
| bits | R | N=256 | reuse 1 | 64 | wide_rns_64 | ozaki_fp32 | scan |
| bits | R | N=256 | reuse 16 | 64 | wide_rns_64 | ozaki_fp32 | scan |
| bits | R | N=1024 | reuse 1 | 64 | wide_rns_64 | ozaki_fp32 | scan |
| bits | R | N=1024 | reuse 16 | 64 | wide_rns_64 | ozaki_fp32 | scan |
| bits | hurwitz | N=64 | reuse 1 | 96 | split_int8_rns | ozaki_fp32 | scan |
| bits | hurwitz | N=64 | reuse 16 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | hurwitz | N=256 | reuse 1 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | hurwitz | N=256 | reuse 16 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | hurwitz | N=1024 | reuse 1 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | hurwitz | N=1024 | reuse 16 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | cl06 | N=64 | reuse 1 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | cl06 | N=64 | reuse 16 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | cl06 | N=256 | reuse 1 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | cl06 | N=256 | reuse 16 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | cl06 | N=1024 | reuse 1 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | cl06 | N=1024 | reuse 16 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | zorn | N=64 | reuse 1 | 40 | split_int8_rns | ozaki_fp32 | scan |
| bits | zorn | N=64 | reuse 16 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | zorn | N=256 | reuse 1 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | zorn | N=256 | reuse 16 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | zorn | N=1024 | reuse 1 | 32 | split_int8_rns | ozaki_fp32 | scan |
| bits | zorn | N=1024 | reuse 16 | 32 | split_int8_rns | ozaki_fp32 | scan |
| reuse | hurwitz | 53 bits | N=32 | 16 | split_int8_rns | ozaki_fp32 | scan |
| reuse | hurwitz | 128 bits | N=32 | 4 | wide_rns_128 | ozaki_fp32 | scan |
| reuse | hurwitz | 256 bits | N=32 | 1 | wide_rns_256 | ozaki_fp32 | scan |
| reuse | hurwitz | 53 bits | N=256 | 1 | split_int8_rns | ozaki_fp32 | scan |
| reuse | hurwitz | 128 bits | N=256 | 1 | wide_rns_128 | ozaki_fp32 | scan |
| reuse | hurwitz | 256 bits | N=256 | 1 | wide_rns_256 | ozaki_fp32 | scan |
| reuse | hurwitz | 53 bits | N=1024 | 1 | split_int8_rns | ozaki_fp32 | scan |
| reuse | hurwitz | 128 bits | N=1024 | 1 | wide_rns_128 | ozaki_fp32 | scan |
| reuse | hurwitz | 256 bits | N=1024 | 1 | wide_rns_256 | ozaki_fp32 | scan |
| reuse | cl06 | 53 bits | N=32 | 1 | split_int8_rns | ozaki_fp32 | scan |
| reuse | cl06 | 128 bits | N=32 | 1 | wide_rns_128 | ozaki_fp32 | scan |
| reuse | cl06 | 256 bits | N=32 | 1 | wide_rns_256 | ozaki_fp32 | scan |
| reuse | cl06 | 53 bits | N=256 | 1 | split_int8_rns | ozaki_fp32 | scan |
| reuse | cl06 | 128 bits | N=256 | 1 | wide_rns_128 | ozaki_fp32 | scan |
| reuse | cl06 | 256 bits | N=256 | 1 | wide_rns_256 | ozaki_fp32 | scan |
| reuse | cl06 | 53 bits | N=1024 | 1 | split_int8_rns | ozaki_fp32 | scan |
| reuse | cl06 | 128 bits | N=1024 | 1 | wide_rns_128 | ozaki_fp32 | scan |
| reuse | cl06 | 256 bits | N=1024 | 1 | wide_rns_256 | ozaki_fp32 | scan |
| reuse | R | 53 bits | N=32 | none |  |  | scan |
| reuse | R | 128 bits | N=32 | 32 | wide_rns_128 | ozaki_fp32 | scan |
| reuse | R | 256 bits | N=32 | 8 | wide_rns_256 | ozaki_fp32 | scan |
| reuse | R | 53 bits | N=256 | none |  |  | scan |
| reuse | R | 128 bits | N=256 | 1 | wide_rns_128 | ozaki_fp32 | scan |
| reuse | R | 256 bits | N=256 | 1 | wide_rns_256 | ozaki_fp32 | scan |
| reuse | R | 53 bits | N=1024 | none |  |  | scan |
| reuse | R | 128 bits | N=1024 | 1 | wide_rns_128 | ozaki_fp32 | scan |
| reuse | R | 256 bits | N=1024 | 1 | wide_rns_256 | ozaki_fp32 | scan |

Read a `none` in the RNS-wins column as a negative result for that probe, not as a missing measurement. The first-win column is not a claim that every larger size also wins. Cl(0,6) at 24 bits first beats Ozaki FP32 at N=32, then loses again once packed FP32 or packed INT8 is exact. Its last scanned loss is 4096.

## Workload 1: exact Schur numerator

Block update `S = D - C A^{-1} B` is cleared over the integers as `S_num = det(A) D - C adj(A) B`, with `S = S_num / det(A)`. The executed shape is 4x4. The integer path uses the Leibniz formula. The split-FP64 path recomputes 3x3 minors and the two products with limb dots whose magnitude is guarded by an integer bound before the FP64 accumulation. The RNS path reduces every minor modulo each pool prime and lifts with Garner. Both executed paths match the integer oracle, including a cancellation `C = B = D = A` whose numerator is the zero matrix while the partial product `C adj B` is not.

This is the real-algebra certificate (integer Gram / Schur block). It is not an algebraic-split speedup. The n=4 column is the executed shape. The n=256 column is a model price of the same bit window. The RNS column is the canonical single-byte tier, and it matches the selector column only when that tier is the argmin. `wide_rns_int16` is refused at 64, 128, and 180 bits because those widths fit the byte pool.

| Bits | Entry max | Bound bits | Result bits | Cancel partial bits | Pool size | Ozaki FP muls | Discrepancies | Selector at n=4 | Selector at n=256 | MP ns at 256 | Ozaki FP32 ns | Ozaki FP64 ns | RNS ns |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 64 | 2047 | 62 | 57 | 52 | 9 | 522 | 0 | mp_naive | wide_rns_64 | 8388724 | 65177 | 839785 | 37422 |
| 128 | 16777215 | 127 | 120 | 118 | 17 | 1882 | 0 | mp_naive | wide_rns_128 | 8388724 | 276990 | 1873375 | 57520 |
| 180 | 17179869183 | 177 | 157 | 159 | 24 | 2528 | 0 | mp_naive | wide_rns_180 | 25165956 | 562485 | 3319027 | 74959 |

At n=4 the selector's model prefers a CPU multiprecision call because a GPU launch is larger than a handful of bigint products. At n=256 the model prices are in the table. Correctness of RNS and of split FP64 does not depend on that ranking: both were executed at n=4 with 0 discrepancies. Signed entries are drawn from `[-entry_max, entry_max]`.

## Workload 2: structured layers, not a model

The map is `Y = X W + b` over Hurwitz quaternions and over Cl(0,6). Model columns use batches of 64, 256, and 1024 tokens. The bit-exact oracle checks every token of the batch-64 rows, 16 and 8 tokens of the larger Hurwitz rows, and 8 and 4 tokens of the larger Cl(0,6) rows. Checked outputs match the schoolbook product and an RNS or matrix-image evaluation. No weights were trained. No loss was computed. No statement about recognition accuracy or about transformer tokens per second follows from a faster structured multiply.

Hurwitz checks the prefix against the 16-multiply product and against Howell-Lafon-8. The three small-coefficient batches use a 20-bit Garner pool. The wide row draws coefficients from [-2^20, 2^20 - 1], checks all 16 tokens, and lifts them with a 64-bit pool. Cl(0,6) checks the prefix through the M8(Z) embedding and through Garner on the three odd primes 251, 241, and 233. Geometric schoolbook is checked on that same prefix.

| Algebra | Batch | In | Out | Bits | School checked | Discrepancies | Selector | Packing | Selector ns | MP ns | Reduced CPU ns | RNS ns | Packed FP64 ns |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| hurwitz | 64 | 8 | 8 | 32 | 64 | 0 | ozaki_fp32 | amortized_persistent_pack | 9567 | 32823 | 16439 | 9863 | 9951 |
| hurwitz | 256 | 8 | 8 | 32 | 16 | 0 | ozaki_fp32 | amortized_persistent_pack | 10198 | 131127 | 65591 | 10451 | 11734 |
| hurwitz | 1024 | 8 | 8 | 32 | 8 | 0 | split_int8_rns | amortized_rns_chain | 10981 | 524343 | 262199 | 11390 | 17461 |
| hurwitz | 16 | 4 | 4 | 64 | 16 | 0 | karatsuba_exact | cold_one_shot | 1140 | 2164 | 1140 | 15030 | None |
| cl06 | 64 | 2 | 2 | 32 | 64 | 0 | ozaki_fp32 | amortized_persistent_pack | 10198 | 524343 | 65591 | 10451 | 11734 |
| cl06 | 256 | 2 | 2 | 32 | 8 | 0 | split_int8_rns | amortized_rns_chain | 10981 | 2097207 | 262199 | 11390 | 17461 |
| cl06 | 1024 | 2 | 2 | 32 | 4 | 0 | split_int8_rns | amortized_rns_chain | 13113 | 8388663 | 1048631 | 14752 | 39972 |

Feature widths are small (8 and 8 for Hurwitz, 2 and 2 for Cl(0,6), 4 and 4 on the wide Hurwitz row) so the bit-exact loops finish quickly. The model columns are the cost of that same small layer, not of a production GEMM.

## What prevents extrapolation

1. The achieved INT8 and FP32 rates are one GEMM shape on one uncontrolled laptop: Cl(0,6), N=1024, GEMM only, 54.5853 ms and 105.60 ms. Encode, CRT, transfer, clocks, power, and thermal drift are not in that anchor. Applying the rate at other sizes assumes linear scaling plus a flat 5 us launch.
2. FP64 on that laptop is modeled as 1/64 of the achieved FP32 rate. A datacenter part at 1/2 changes the FP64 column by about 32x relative to FP32. Any ranking of RNS against FP64 that was produced on the laptop is a statement about the throttle.
3. The peak brochure card (19 TFLOP FP32, 150 TOPS INT8) is a different model. Transfer regret against that card is in the table above. Brochure TOPS are not the achieved GEMM rate (about 10.1 TOPS INT8 and 5.2 TFLOP FP32 at the anchor).
4. Prime-only single-byte RNS stops at log2 341.876873 with the 256 lane (log2 333.876873 without it). The selector's prime-power ceiling is log2 362.827805. Regime II inputs of 180 and 256 bits at N=1024 still overflow that ceiling. INT16 then runs as min(INT8/4, FP32/2) with int32 tiles, not as an INT8 or INT16 tensor core.
5. Cl(0,6), Hurwitz, and Dirac already have their MAC collapse over Z or Z[1/2] before any RNS is introduced. Quoting an 8x or 4x product-count ratio as an end-to-end silicon multiplier double-counts the isomorphism. Zorn does not have that isomorphism.
6. The layer timings are structured multiplies of random certificates. Training was not run. A faster multiply is not a better network and is not a transformer throughput claim.
7. CPU multiprecision uses a flat model rate of 4000000000 int64 operations per second. It is there so tiny shapes have a competitor that does not pay a GPU launch. It is not a GMP benchmark.

## Packing rule

For one use, the model bills host-to-device transfer of both operands, encode and pack, GEMM, modular reconstruction, and device-to-host transfer. For `reuse_steps > 1` it keeps the packed weight and bills that pack once. A third strategy, an in-RNS chain, also defers CRT and the download until the last step. The selector keeps the cheapest of the three. At reuse 1 the three bills match the cold bill.

## Metric separation

Four facts stay in different columns: the algebraic MAC ratio (school over reduced), the CRT bit width of the pool, the model time, and the SRAM bank tuple. The bank tuple is not a MAC ratio and it is not a CRT width. The billed pack stall is the affine worst axis, 4. The XOR tuple (1, 1, 32, 32) is recorded and not multiplied into the GEMM.

## Reproducing

Run this file with the three isolated modes `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. The stdout receipt is the parity surface. The file contains no bare assertions. Expected discrepancies on every executed check: 0.
