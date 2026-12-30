# Door 36 · Exact AVX-512 extension arithmetic, NTT and FRI

Measured 29 December 2026 on one logical CPU of an Intel Core i9-11900H. The scope is forward transforms and field kernels. This is an implementation study with exact integer range certificates.

## Executive summary

**Delayed quartic multiplication beat both local SIMD schoolbook and Karatsuba in every field tested.** The Bear kernels use an exact noncanonical representative of the wrapped coefficient, so one signed 64-bit sum per output can absorb four products. The Goldilocks kernel accumulates three IFMA limbs. Mersenne31 uses a signed expansion of the tower and an unsigned bias. Each design removes reductions between independent products.

For BabyBear the fastest quartic took **1.6316 ns**, or **612.902 million products/s**. The seven-product option took 5.5825 ns. The interpolation cost outweighed the lower bilinear rank. For Goldilocks the IFMA base product lost to the ordinary split product. For Mersenne31 quadratic multiplication Karatsuba won. These are useful dispatch boundaries.

The primary run on logical CPU 7 used 13 timings per variant in randomized order. Speedups below are ratios of median wall times against the local eager SIMD implementation. The last column uses the local recursive Karatsuba implementation. The full tables include scalar controls, cycles measured with the performance monitoring unit (PMU), invariant timestamp counter ticks, quartiles and every measured loss.

| Workload | Standard → delayed ns/op | Standard → delayed M op/s | Core cycles/op | Speedup | vs Kara |
|---|---:|---:|---:|---:|---:|
| BB4 | 4.5131 → 1.6316 | 221.576 → 612.902 | 17.483 → 6.329 | 2.7661× | 2.9998× |
| KB4 | 4.7961 → 2.0994 | 208.503 → 476.324 | 18.055 → 7.852 | 2.2845× | 2.5848× |
| G4 | 9.0230 → 5.0522 | 110.828 → 197.934 | 34.765 → 19.541 | 1.7860× | 1.4151× |
| M4 | 3.6455 → 2.2937 | 274.314 → 435.970 | 14.034 → 8.428 | 1.5893× | 1.6852× |
| BB-dot | 1.1602 → 0.4718 | 861.909 → 2119.517 | 4.346 → 1.772 | 2.4591× | · |
| KB-dot | 1.2277 → 0.4943 | 814.520 → 2023.219 | 4.348 → 1.750 | 2.4839× | · |
| BB-full | 3.1362 → 2.2726 | 318.855 → 440.028 | 11.634 → 8.401 | 1.3800× | · |
| KB-full | 3.0335 → 2.1386 | 329.651 → 467.592 | 11.889 → 8.456 | 1.4184× | · |
| Kyber | 89.8292 → 68.1800 | 11.132 → 14.667 | 348.536 → 263.489 | 1.3175× | · |
| Dilithium | 341.1487 → 293.6134 | 2.931 → 3.406 | 1202.100 → 1087.471 | 1.1619× | · |

Quartic and dot batches contain 8192 operations. Full FRI takes 262144 inputs, four per output. PQC units are complete 256-coefficient transforms. In the NTT summary each cell gives the two median speedups against SIMD radix 2 in **radix 4 / radix 8** order.

| Transform | 4096 | 65536 | 262144 |
|---|---:|---:|---:|
| BB-NTT | 1.0655× / 1.1137× | 1.0919× / 1.0439× | 1.0348× / 0.9709× |
| KB-NTT | 1.0634× / 1.1103× | 1.0978× / 1.0431× | 1.1079× / 1.0030× |
| M2-NTT | 1.1548× / 1.3700× | 1.2098× / 1.3521× | 1.0743× / 1.1538× |

For the NTT, the fastest observed Bear variant was radix 8 at 4096 and radix 4 at 65536 and 262144. At 262144 the BabyBear radix-8 path fell to 0.9709×. The Mersenne31 quadratic transform favored radix 8 at every size. Some large-transform timings have overlapping interquartile ranges. The size-specific choices are suggestions from this run. Validate them on the deployment CPU.

**The requested 50–75% reduction saving depends on what is counted.** A quartic convolution goes from 16 per-product reductions to 4 output reductions. A preweighted fold goes from 4 to 1. Full Bear folding goes from 8 product reductions to 5. Three fused Bear NTT layers go from 12 Montgomery reductions (REDCs) to 8, while two fused layers keep 4. Kyber keeps all 896 Montgomery multiplications and removes most separate normalizations. Dilithium combines two independent products in a dot. The results do not establish a universal 50–75% saving in product reductions or a global minimum for the complete signed-addition network.

**Field constraint.** Mersenne31 has only a factor of two in $p-1$. Its requested base-field multiplicative power-of-two transforms do not exist. All M2-NTT measurements use the quadratic extension, with arbitrary complex inputs and a verified root of the requested order. Goldilocks uses $X^2-7$, $X^3-7$ and an extra $X^4-7$ case to test the third quartic constant. Cubic coefficients require a basis conversion for systems using a different defining polynomial.

### Exact timing ratios

The four quartic standard-to-delayed median ratios as reduced fractions are 885776/320225 for BB4, 2871949/1257146 for KB4, 665247/372488 for G4 and 183989579/115766837 for M4. The two PQC ratios are 7335811/5567848 for Kyber and 44540370/38334167 for Dilithium. These fractions record the samples exactly. Measurement precision is limited by the observed timing spread.

## Verification receipt

| Check | Result |
|---|---|
| Python 3.14.8, isolated standard, optimized and warnings as errors | **3/3 PASS**, identical complete text receipts, zero bare assertions |
| Exact oracle vectors | 100,000 deterministic random and 2,304 additional stress vectors **per** field/operation in the multiplication, dot and inversion suite |
| Cartesian boundary suite | All $6^{2d}$ pairs for each extension degree, including $6^8=1,679,616$ per quartic and per dot. Each coordinate takes 0, 1, 2, $p-2$, $p-1$ or $(p-1)/2$ |
| NTT | Independent Python DIF for every requested size and field, with additional all-$p-1$ constant input, including both components in M2 |
| FRI | Every requested size for BB and KB, one boundary and two random input arrays per size, preweighted and full |
| PQC | Per modulus, Python checked 416 random polynomials (106,496 random coefficients) and 32 boundary polynomials. A separate native comparison checked 102,400 random and 1,024 boundary polynomials |
| Undefined behavior checks | UBSan and release agreed on an additional mixed suite covering all six primes |
| CRT and low-bit checks | 4,096 lifted dots, an integer cyclic convolution of length 4,096, and all 4,080 nibble/activation pairs in the chosen alphabet |

The random seed for the main Python check is 360031. The wire transcript SHA-256 is `2efb71c5b78973c440f4b7ea692f4318db44dc641ced4dfee7177c7738c53893`. Each complete Python receipt hashes to `46d23ef96f01bf323a6a3555691131b938d75693ddb82e1c7a290065d0f9575a`. The measured binary hashes to `88bc5dff132b324481bcba7e4e182da034067ba518b552f6a6ee3d20bb4e991a`.

The Python verifier imports no native source, field code, coefficient tables or generated arithmetic constants. It sends canonical little-endian integers with a three-word header (modulus, operation, count, each 64 bits) to `door36 --wire`. The executable computes the scalar output, resets the destination and checks each native variant against that output. It returns the last matching output. Python compares all bytes of that output with its own computed answer. This transitive comparison also checks the C++ scalar oracle. Lengths are explicit and partial packets fail. The wire interface is a test harness for trusted canonical inputs. Operations 1–4 denote degree, 5 dot, 6 inversion, 7 preweighted FRI, 8 NTT, 9 PQC, 10 full FRI. Counts are multiples of 32. Wide multiplication uses 64-bit words and all other payloads use 32-bit words. The NTT count is $N$, the FRI count is $N/4$ and the PQC count is whole 256-coefficient polynomials.

The independent formulas include unrestricted integer products, polynomial coefficient expansion, modular inverses, inverse DFT followed by Horner evaluation for FRI, and descending decimation in frequency with bit-reversed output for transforms. PQC is checked by twisting the input and transforming parity classes or the full polynomial. This avoids the native breadth-first root indexing. Python also checks the dyadic quotient breakpoints, maximal signed Montgomery encodings, limb boundaries, scalar constants and interpolation identities. It proves range invariants by integer inequalities or finite extremization. It does not formally verify compiler output, operating-system scheduling or side-channel resistance. Random tests complement the range arguments.

## What the measurements cover

* The host exposes AVX2, FMA, AVX-512F, DQ, BW, VL and IFMA, BMI2 and ADX. GCC 16.2.1 compiled native integer intrinsics in C++20 mode. All reported vector paths actually ran. No floating-point arithmetic enters any field value. The target is x86-64 Linux with the listed AVX-512 subsets, GCC-compatible intrinsics and 128-bit scalar integers. This binary has no AVX2-only runtime fallback. The host supports the requested higher ISA.
* Arithmetic uses masks and fixed address patterns for coefficient-dependent work. Loops, operation selection, stage size, table lookup positions and the fixed exponent bits use public data. Reference arithmetic, plan construction, input validation and differential checks have separate control flow. A branch-free arithmetic body is a narrower claim than constant-time execution of the whole program.
* Timing includes the kernel calls, data loads and output stores. Extension arrays are coefficient-major and disjoint, with the same representation across variants of each workload. Bear microbenchmarks stay in centered Montgomery representation. Wide-field multiplication uses canonical 64-bit arrays even for Mersenne31. The three large NTT families and both PQC transforms include the full input-to-output permutation, packing and canonicalization. Plans, twiddle generation, allocation and verification are outside the timing. FRI reads a reusable domain table whose construction is excluded. The full SIMD fold derives the challenge-dependent terms inside the kernel.
* Each case checks the scalar oracle and all variants first. Every variant gets two warmup calls, a calibration call, then one warm batch. Repetitions target about 1.8 ms with a floor of one call. The 13 measured rounds shuffle variants deterministically from seed `0xd0036`. A compiler memory barrier follows each call. A volatile sink consumes output outside the clock interval. No samples were dropped.
* `CLOCK_MONOTONIC_RAW` and LFENCE-bracketed RDTSC time each batch. User-only per-thread hardware events measure actual unhalted core cycles and retired instructions. Their interval includes small clock-read, sink and counter-read overhead. Kernel time and preemption affect wall time differently. The harness refuses multiplexed samples. Median and quartiles use sorted indices 6, 3 and 9 of the 13 normalized measurements. M op/s is $1000/t$ for median $t$ in ns. Ratios use unrounded medians. Exact rational medians and speed ratios appear in `raw-metrics.csv`. Every one of the 2,093 measured samples is in `raw.csv`.
* A logical CPU was selected using the preceding one-second utilization of both hardware threads of a physical core. The recorded primary sample used CPU 7 with sibling 15. Their pre-run busy fractions were 0.01 and 0.03. Frequency and other users of the host were uncontrolled. The sibling accumulated 813 idle ticks out of 876 during this run. These are throughput estimates on a shared computer. The wall-clock IQR remains important for the largest NTT and for Dilithium.
* Working limits were 768 MiB of address space per process for the recorded main build, benchmark and verification command trees. Peak child resident sizes were 436,328 KiB compiling, 70,232 KiB benchmarking, 119,572 KiB verifying, and 389,972 KiB for the sanitizer job. The driver is single-threaded. Timing runs were pinned and separate from verification. GPU visibility was empty, with no GPU work or Lean builds.

## Counters, bottlenecks and dispatch choices

### SOP-27 recursive why-peel

1. **Why did quartic products improve?** At batch 8192 the BB kernel retires 12.63 instructions per field product versus 35.13 eager, 38.01 Karatsuba and 45.26 rank seven. Core cycles fall from 17.48 to 6.33. The hot emitted body drops from 57 to 33 packed integer multiply sites per eight outputs, including the scale and Montgomery work. Four final REDCs replace sixteen separate product reductions. The rank-seven body has 62 multiply sites and far more corrections. Arithmetic rank alone is a poor predictor here.
2. **Where does the remaining time go?** For BB4 at this size, p0 registers about 0.97 events per core cycle and p5 about 0.83. Data fills into L2 round to 0.0000 per product. For G4 delayed, seven IFMA pieces per base product give 112 IFMA sites for eight quartics, p0 records 0.98 events per cycle and p5 0.39. This supports a compute limit in these hot cases. Dispatch events include other instructions. They cannot isolate multiply-only occupancy or assign an exact fraction of the speedup to reductions.
3. **Could compiler spills or calls explain the result?** The primary build forces small arithmetic helpers inline for both sides. Its BB4 and G4 schoolbook, Karatsuba and delayed bodies have zero detected vector stack operands and no child calls. The compiler-choice control had 27 such stack references for BB4 Karatsuba and 70 for eager G4. Both builds show gains. The delayed Dilithium body still has 84 static vector stack references, some due to local arrays. Its IFMA count rises even as instructions per polynomial fall from about 2,719 to 2,182. Register pressure and the timing spread limit a stronger explanation. The assembly scan counts static instruction sites, including loop bodies once. An address containing RSP or negative RBP displacement is only an indicator of stack traffic.
4. **Why do the gains shrink at larger sizes?** BB4 reads 32 bytes and writes 16 bytes per product at minimum, before write allocation. At 256 elements the 12 KiB footprint fits a 48 KiB L1D. At 8192 it is 384 KiB and fits a 1.25 MiB private L2. At 32768 it is 1.5 MiB and L2 line fills rise to 0.49 per product. At 1,048,576 elements it is 48 MiB, exceeding the 24 MiB shared L3. The same code still retires about 12.63 instructions per product, but takes 12.95 cycles with 0.76 L2 fills per product and only 0.49 p0 events per cycle. Logical stream traffic there is about 14.8 GB/s. The evidence points to data movement and latency. It does not measure DRAM bandwidth directly.
5. **Why does larger radix sometimes lose?** At $N=262144$ the BB radix-8 implementation retires 28.06 instructions per point against 31.55 at radix 4 but records 2.76 versus 1.92 L1D replacements per point. Its table and dot expansion demand more loads. The extra radix-8 twiddle columns can outweigh a saved pass. In M2 the root rotation reduces to signed exchanges and shifts. At the same size its radix-8 path retires 46.75 instructions per complex point versus 81.00 eager.
6. **What should ship first?** Prioritize quartic delayed kernels and four-term dots. Retain the ordinary single Goldilocks product and the Karatsuba M2 product. Group inversion gives a large gain over independent exponentiation, while four-vector versus single-vector batching gives only 1.036× BB and 1.043× KB. Use a size-specific transform dispatch and rerun with production layouts. The small Bear NTT margins and the Dilithium IQR warrant more runs before any regression threshold is set.

The algebraic lower bound, machine-width certificate and event data answer different questions. Only the first two are mathematical guarantees. The primary speedups and separate sensitivity runs below use the corresponding local standard SIMD median in each run. Each column uses all 13 samples. The first compiler-choice measurement encountered substantial concurrent activity, so the experiment repeated after checking utilization. The same was done for the forced-inline build. The primary run is the repeat on the less busy pair. Control runs are retained in full. Frequencies and sibling activity differ across columns, preventing pure causal attribution to compiler flags.

| Workload | Primary CPU 7 | Same build, busier CPU 15 | Compiler choice CPU 10 | Compiler choice, busy CPU 3 |
|---|---:|---:|---:|---:|
| BB4 | 2.7661× | 2.2111× | 2.7800× | 2.5500× |
| KB4 | 2.2845× | 2.2581× | 2.2821× | 2.1280× |
| G4 | 1.7860× | 1.7845× | 1.9382× | 1.7284× |
| M4 | 1.5893× | 1.4597× | 1.4964× | 1.5127× |
| Kyber | 1.3175× | 1.3560× | 1.3021× | 1.4202× |
| Dilithium | 1.1619× | 1.4426× | 1.4901× | 1.3791× |

### Selected counter evidence

The [Intel Tiger Lake event catalog](https://perfmon-events.intel.com/platforms/tigerlake/core-events/core/) and [machine-readable event table](https://github.com/intel/perfmon/blob/main/TGL/events/tigerlake_core.json) specify event A1 masks 01, 02, 20 and 04 for ports 0, 1, 5 and the pair 2/3. The columns below are median event counts per core cycle. They describe speculative dispatch activity. They are neither opcode-specific nor additive fractions of total time. Even-numbered rounds measure the first three, odd rounds measure the grouped load ports, L1D.REPLACEMENT (51/01) and L2_LINES_IN.ALL (F1/1F). Every round measures instructions and cycles. The two cache columns use line events per operation. The footprint sweep, other kernels and unrounded source counts can be audited in the CSV files.

| Workload | N | Variant | Instructions/op | p0 | p1 | p5 | p2+3 | L1D replacements/op | L2 fills/op |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| BB-NTT | 262144 | r4 | 31.5547 | 0.4351 | 0.0596 | 0.4993 | 0.2957 | 1.9245 | 0.8605 |
| BB-NTT | 262144 | r8 | 28.0627 | 0.3548 | 0.0618 | 0.4534 | 0.2656 | 2.7583 | 0.9404 |
| BB-NTT | 262144 | standard | 36.3148 | 0.3940 | 0.0266 | 0.5519 | 0.3385 | 2.2380 | 0.8022 |
| BB-dot | 8192 | delayed | 3.6330 | 0.7823 | 0.0045 | 0.9396 | 0.5617 | 0.5647 | 0.0000 |
| BB-dot | 8192 | standard | 8.8827 | 0.8455 | 0.0037 | 0.8973 | 0.2307 | 0.5673 | 0.0000 |
| BB-full | 262144 | delayed | 14.5023 | 0.7255 | 0.0032 | 0.7866 | 0.1044 | 0.5148 | 0.4918 |
| BB-full | 262144 | standard | 19.7524 | 0.7309 | 0.0032 | 0.7480 | 0.0747 | 0.5268 | 0.4926 |
| BB4 | 256 | delayed | 12.9300 | 0.9809 | 0.0121 | 0.8345 | 0.1735 | 0.0001 | 0.0000 |
| BB4 | 1024 | delayed | 12.7014 | 0.9782 | 0.0060 | 0.8316 | 0.1648 | 0.0543 | 0.0000 |
| BB4 | 8192 | delayed | 12.6347 | 0.9701 | 0.0035 | 0.8250 | 0.1591 | 0.8301 | 0.0000 |
| BB4 | 8192 | kara | 38.0101 | 0.8105 | 0.0012 | 0.8679 | 0.0530 | 0.8407 | 0.0000 |
| BB4 | 8192 | rank7 | 45.2613 | 0.9355 | 0.0008 | 0.8848 | 0.0991 | 0.8317 | 0.0001 |
| BB4 | 8192 | standard | 35.1346 | 0.9376 | 0.0016 | 0.8005 | 0.0576 | 0.8627 | 0.0000 |
| BB4 | 32768 | delayed | 12.6277 | 0.6849 | 0.0027 | 0.6886 | 0.1123 | 0.9145 | 0.4877 |
| BB4 | 262144 | delayed | 12.6257 | 0.4980 | 0.0020 | 0.5642 | 0.0810 | 0.9255 | 0.7645 |
| BB4 | 1048576 | delayed | 12.6253 | 0.4851 | 0.0019 | 0.4206 | 0.0765 | 0.8312 | 0.7561 |
| Dilithium | 256 | delayed | 2182.1543 | 0.5959 | 0.0894 | 0.6102 | 0.2312 | 31.8155 | 0.2202 |
| Dilithium | 256 | standard | 2719.1845 | 0.7173 | 0.0716 | 0.7023 | 0.2113 | 31.8415 | 0.0573 |
| G4 | 8192 | delayed | 31.3873 | 0.9808 | 0.0011 | 0.3903 | 0.0515 | 1.5088 | 0.0023 |
| G4 | 8192 | kara | 54.3875 | 0.9230 | 0.0009 | 0.8036 | 0.0365 | 1.5029 | 0.0078 |
| G4 | 8192 | standard | 68.3872 | 0.9745 | 0.0007 | 0.7735 | 0.0289 | 1.5272 | 0.0046 |
| KB4 | 8192 | delayed | 12.2598 | 0.7390 | 0.0049 | 0.7444 | 0.1278 | 0.7655 | 0.0000 |
| KB4 | 8192 | kara | 38.0102 | 0.7487 | 0.0012 | 0.8241 | 0.0495 | 0.7564 | 0.0001 |
| KB4 | 8192 | rank7 | 46.0114 | 0.9114 | 0.0024 | 0.8595 | 0.1055 | 0.7661 | 0.0001 |
| KB4 | 8192 | standard | 35.1346 | 0.9046 | 0.0017 | 0.7781 | 0.0557 | 0.7584 | 0.0000 |
| Kyber | 256 | delayed | 687.1429 | 0.6498 | 0.2401 | 0.6870 | 0.4327 | 31.4914 | 0.0007 |
| Kyber | 256 | standard | 815.1383 | 0.6639 | 0.1705 | 0.6972 | 0.3247 | 31.5600 | 0.0007 |
| M2-NTT | 262144 | r4 | 56.6179 | 0.2850 | 0.0128 | 0.3094 | 0.1314 | 2.8182 | 2.5852 |
| M2-NTT | 262144 | r8 | 46.7548 | 0.3667 | 0.0157 | 0.3965 | 0.0916 | 2.8088 | 2.1629 |
| M2-NTT | 262144 | standard | 81.0040 | 0.4045 | 0.0133 | 0.4964 | 0.2209 | 3.7180 | 3.4285 |
| M4 | 8192 | delayed | 12.5126 | 0.6384 | 0.0032 | 0.7216 | 0.1324 | 1.5937 | 0.0095 |
| M4 | 8192 | kara | 21.3876 | 0.7201 | 0.0021 | 0.7447 | 0.0765 | 1.5687 | 0.1077 |
| M4 | 8192 | standard | 20.6372 | 0.7603 | 0.0018 | 0.7139 | 0.0806 | 1.5699 | 0.0712 |

## Bilinear complexity and the Bear kernels

Write $p_B=2013265921=15·2^{27}+1$, $p_K=2130706433=127·2^{24}+1$. Use $X^d=β$ for $d=2,4$ with $β=11,3$ respectively by field. The verifier proves primality of all six moduli by checking a primitive element with a trial-divided complete factorization of $p-1$. The element has order $p-1$, forcing at least $p-1$ units and hence primality. Here $p≡1$ modulo 4 and $β^{(p-1)/2}=-1$. In the quadratic field with $z^2=β$ the norm of $z$ is $-β$, a nonsquare. Thus $z$ has no square root in the quadratic field and $X^4-β$ has degree-four roots. Seven is square in **both** Bear fields. The degree-four test with 7 therefore uses Goldilocks.

### What can be optimal

In a bilinear algorithm write the output as $∑_{j=1}^r L_j(a)M_j(b)c_j$, with linear forms over the base field. Set any $d-1$ left forms to zero. A nonzero $a$ satisfying those equations exists, and multiplication by it has rank $d$ because the extension is a field. At least $d$ right forms must remain. This proves $r≥2d-1$, with equality attainable by evaluating degree-below-$d$ polynomials at $2d-2$ distinct finite points and infinity. This argument counts variable-by-variable field products. Constants, modular corrections and memory transfers are separate costs.

For quadratics form $e=ac$, $f=bd$, $g=(a+b)(c+d)$. Return $(e+βf,g-e-f)$. This costs three variable multiplications and five additions or subtractions plus the scale. The quartic Karatsuba version splits the arguments as $A+XB$ and $C+XD$ over $z=X^2$. Compute $U=AC,V=BD,W=(A+B)(C+D)$. Return even pair $U+zV$ and odd pair $W-U-V$, where $z(v_0,v_1)=(βv_1,v_0)$. This costs nine variable multiplications, four scales and 25 modular additions or subtractions. These expressions also apply to the Goldilocks binomials.

The rank-seven candidate evaluates at $S=(0,1,-1,2,-2,3)$ and infinity. Infinity returns the leading coefficient. For finite $s$, define $L_s(X)=∏_{t∈S,t≠s}(X-t)/(s-t)$ and $L_∞(X)=∏_{t∈S}(X-t)$. With $m_s=a(s)b(s)$ and $m_∞=a_3b_3$ the degree-six product equals

$$
m_∞ L_∞(X)+∑_{s∈S}m_s L_s(X).
$$

Subtract the right side. The leading coefficient cancels and the difference of degree at most five has six roots. Reduce the seven columns modulo $X^4-β$ once, at compile time. This gives four length-seven dots. The independent check evaluates each monomial identity at seven points. The same construction works over Goldilocks with $β=7$. The timed rank-seven implementation targets the Bear quartics.

In each input the ±1 pair shares two sums. The ±2 pair shares $a_0+4a_2$ and $2(a_1+4a_3)$. This uses four and nine centered adds/subtracts respectively, counting a doubling as one. Evaluation at 3 is a four-term dot with constant weights. Thus the implementation uses 7 variable products, up to 36 constant products in the two evaluation dots and four interpolation dots, and 13 REDCs. Many constants are inexpensive, but the compiler still emits substantial work. Comparing only 7 against 16 ignores that work.

Integer scales admit short exact circuits. With one unit per binary addition/subtraction or left shift, 3 uses $(x≪1)+x$, 7 uses $(x≪3)-x$, and 11 uses $(((x≪1)+x)≪2)-x$. The cost pairs (add/sub, shift) are (1,1), (1,1), (2,2). No odd constant greater than one is a shift. With at most one add/sub, an odd 11 would require $2^k±1=11$, impossible. With three adds alone the magnitude is at most eight. With two adds and one shift, shifting first can yield an odd magnitude only among $2^k±1$, $2^{k+1}±1$ or small constants. Shifting second permits the same odd possibilities, and a final shift is even. This proves minimal total costs 2, 2 and 4 in this single-scale model. The verifier also enumerates all circuits below those costs with shifts 1 through 8. This result gives no global minimum for the combined linear maps of a rank-seven circuit. The hot Bear kernel uses native integer constant multiplies and a quotient correction.

### Centered delayed convolution

Set $R=2^{32}$, $H=(p-1)/2$. Inputs are structure-of-arrays coefficients $a_i,b_j$ representing ordinary values times $R$ modulo $p$ in $[-H,H]$. A group of eight is widened to signed qwords. A product reads the low signed dwords and forms the full signed qword. Masked addition or subtraction of $p$ centers a value in $[-H-p,H+p]$. Centered additions before correction never exceed $2H$ in magnitude. The scalar oracle uses signed 128-bit unreduced convolution, then multiplies by $R^{-1} \bmod p$ before taking the signed remainder. A bound for the whole expression is $(1+3β)H^2(p-1)<2^{127}$.

The usual diagonal at output $k$ is the sum of terms with $i+j=k$ plus $β$ times the sum with $i+j=d+k$. The naive centered quartic envelope $(1+3β)H^2$ exceeds signed 64 bits in both fields. Instead, replace each wrapped right operand by

$$
q(b)=⌊(s b+2^{30})/2^{31}⌋,\qquad t(b)=β b-pq(b),\qquad
s_B=12,\quad s_K=3.
$$

The division is an arithmetic right shift including for negative inputs. The identity $t≡βb$ holds for **any** integer quotient. The dyadic slope serves only to keep the representative small. No rounding error enters the field result. The integer extrema are attained on the endpoints of the cells

$$
[-H,H]∩[⌈(q2^{31}-2^{30})/s⌉,⌊((q+1)2^{31}-2^{30}-1)/s⌋].
$$

Let $U=\max |t|$. For each output $T_k=∑_{i≤k} a_i b_{k-i}+∑_{i>k} a_i t(b_{d+k-i})$, every partial sum is bounded by $B_k=H((k+1)H+(d-k-1)U)$. For a fixed $k$ the index matching is a permutation, so both endpoints $±B_k$ are attainable by selecting the coefficient signs independently. The final Montgomery numerator bound below allows the worst correction independently of $T$, so is conservative.

| Field | $H$ | $U$ | maximum $B_k$ for $d=4$ | $B_0+pR/2$ | Gap to $2^{63}$ |
|---|---:|---:|---:|---:|---:|
| BB | 1006632960 | 1252698797 | 4796333610196008960 | 9119789254619168768 | 103582782235607040 |
| KB | 1065353216 | 1073741823 | 4566720387701800960 | 9142377611257708544 | 80994425597067264 |

Because $(p-1)^2$ is divisible by $R$, $p^{-1}≡2-p$ modulo $R$. Form $m$ as the signed low word of $T(2-p)$ using only the signed low word of $T$. The actual first multiply has magnitude at most $2^{31}(p-2)$. The product $mp$ has magnitude at most $2^{31}p$. Then $(T-mp)/R$ is integral and represents $T/R$ in the field. The gap in the table proves that the entire subtraction fits. The quotient fits the one-correction interval. The four-term dot has the simpler bound $4H^2$ before correction. For rank-seven interpolation the signed numerator $T$ fits by $7H^2$, but subtracting $mp$ before shifting could overflow. Subtract the arithmetic high halves separately, using equality of the low halves. Its absolute quotient is at most $⌈7H^2/R⌉+H+1≤H+p$.

| Quartic schedule | Variable products | Full Montgomery reductions | Other work |
|---|---:|---:|---|
| Eager | 16 | 19 | Three shared scalar scales included, 12 normalized adds |
| Recursive Karatsuba | 9 | 13 | Four shared or internal scales included, 25 normalized adds |
| Rank seven | 7 | 13 | Two evaluation and four interpolation dots included |
| Delayed | 16 | 4 | Three dyadic scale corrections, 12 exact raw adds |

Against 16 product reductions the saving is 75%. Counting all explicit scale reductions as well gives 19 to 7 including the dyadic corrections, a 12/19 saving. The quadratic analog uses two product reductions in place of four, plus one scale. In a model where each output dot is materialized and only scalar-lane reduction maps it to the chosen field representative, one such map per nontrivial output suffices and is required by that interface. There is no architecture-independent positive lower bound on explicit reduction instructions per butterfly. A unity butterfly with sufficient lazy range needs zero. Any stronger count requires a specified representation, output range and set of fused primitives.

### Dot, inversion and arity-four FRI

The four-term dot performs $∑a_jb_j$ with one REDC instead of four. Inversion uses the identity $x_i^{-1}=P_i/P_{i+1}$ with $P_i$ the prefix before factor $i$. Starting with the inverse of the last prefix, emit the product with the saved previous prefix and update the inverse by multiplying by the current factor. Replace every zero with one using a mask, then mask the corresponding answer to zero. This defines a total function with the explicit convention $\operatorname{inv}(0)=0$. Each chunk contains at most 1024 inputs, in 8 chains for the single-vector control and 32 for the four-vector version. The implementation uses three modular products per input plus one Fermat exponentiation per chain. All its products are centered. The exponent scan depends only on $p-2$.

The FRI workload folds an evaluation vector of length $N=4n$ on the unit subgroup to $n$ evaluations. It uses a base-field challenge $α=123456789$. Let $x=ω^i$, $J=ω^n$, $r=α/x$, and $a_j=f(xJ^j)$ for $0≤j<4$. Write $f(X)=∑_{k=0}^3X^k f_k(X^4)$. Orthogonality of fourth roots gives

$$
∑_{k=0}^3 α^k f_k(x^4)=\frac14∑_{j=0}^3 a_j∑_{k=0}^3(rJ^{-j})^k.
$$

The preweighted variant uses $(1+t)(1+t^2)/4$ for $t=rJ^{-j}$ and one four-product dot. The full SIMD path precomputes only the domain powers $x^{-1},x^{-2},x^{-3}$. It forms $E=a_0+a_2$, $O=a_1+a_3$, $F=a_0-a_2$, $D=J^{-1}(a_1-a_3)$. Dot $(E+O,F+D,E-O,F-D)$ with $(1,r,r^2,r^3)/4$. The latter three nonconstant weights and $D$ cost four reductions in both paths. The final four fall to one, so full product reductions go from eight to five, a 37.5% saving. The preweighted saving is 75%. The scalar full control generates weights directly and pays for doing so. All constants are public. Scalar setup multiplies canonical residues below $p$ or shifts a residue by 32. The factored geometric sum multiplies factors at most $p$ before taking a remainder. All such intermediates fit unsigned 64 bits. This experiment excludes commitments, extension-valued challenges and proof verification.

## Wide-field arithmetic in `wide.hpp`

All vector outputs are canonical. One vector contains eight independent residues, each stored in an unsigned 64-bit word. The public loops use lengths divisible by eight and disjoint arrays in coefficient-major order. The scalar reference reduces using unsigned integer remainder. It reduces each Goldilocks product before the next sum, so the largest scalar product is at most $(p-1)^2<2^{128}$ and the largest scalar update is at most $8(p-1)<2^{67}$. Mersenne scalar products are at most $(p-1)^2<2^{62}$ and updates at most $3p-1$.

### Goldilocks

Set $R=2^{32}$, $P=R^2-R+1$, $E=R-1$. Use the polynomial basis modulo $X^d-7$ for $d=2,3,4$. Direct exponentiation modulo $P$ gives $7^{(P-1)/2}=P-1$ and $7^{(P-1)/3}=P-R$. The first test excludes a square and the second excludes a cube, proving irreducibility for degrees two and three. In degree four, put $z^2=7$. The norm of $z$ from the quadratic extension is $-7$, a nonsquare since $P=1\pmod 4$. A square has square norm, so adjoining a square root of $z$ gives degree four.

For output $k$ compute
$$
c_k=\sum_{j=0}^k x_j y_{k-j}+7\sum_{j=k+1}^{d-1}x_j y_{k+d-j}.
$$
Variant 1 performs $d^2$ canonical field products, $d(d-1)$ modular sums and $d-1$ modular scalings by seven. Variant 3 uses Karatsuba, with cross term $(a+b)(c+d)-ac-bd$, on quadratics, on each of the three pairs for cubics and recursively on even/odd pairs for quartics. These use 3, 6 and 9 canonical field products. For quartics the even and odd factors are pairs in $z=X^2$ with $z^2=7$. Multiplication by $z$ maps $(u,v)$ to $(7v,u)$.

### Standard Solinas reduction and explicit carries

Write $x=x_0+Rx_1$ and $y=y_0+Ry_1$. With $[t]_R=t\bmod R$ define

* $a=x_0 y_0\le E^2$.
* $b=x_1 y_0+\lfloor a/R\rfloor\le R^2-R-1$.
* $c=x_0 y_1+[b]_R\le R^2-R$.
* $h=x_1 y_1+\lfloor b/R\rfloor+\lfloor c/R\rfloor=\lfloor xy/R^2\rfloor\le E^2$ and $l=[a]_R+R[c]_R<R^2$.

Thus $xy=l+hR^2\equiv l-\lfloor h/R\rfloor+E[h]_R$ because $R^2\equiv E$ and $R^3\equiv-1$. The difference of two words is computed with borrow. If $l<\lfloor h/R\rfloor$, the wrapped difference is reduced by $E$, replacing the added $R^2$ by $P$. This is nonnegative because the subtrahend is at most $R-1$. Canonical subtraction uses the same operation. Canonical addition takes the low word of the sum and adds $E$ modulo $R^2$ if carry occurred or the low word is at least $P$. This represents one subtraction of $P$. In every call the **mathematical** sum is below $2P$, including the noncanonical case where a full word is added to a value at most $E^2$, totaling at most $2P-2$. Scaling by seven doubles three times by a bit shift, folds the three high bits by multiplying by $E$ and subtracts the original input. Its first addition is bounded by $R^2-1+7E<2P$. These word operations explicitly encode carry/borrow using masks. A raw, unreduced 64-bit Goldilocks product does not fit a 64-bit lane.

### Delayed reduction using AVX-512 IFMA

Use $L=2^{52}$ and write $x=u+Lv$, $y=s+Lt$, where $0\le u,s<L$ and $0\le v,t\le4095$. Each product contributes three integers

$$
\ell=[us]_L,\qquad m=\lfloor us/L\rfloor+[ut]_L+[vs]_L,\qquad
h=\lfloor ut/L\rfloor+\lfloor vs/L\rfloor+vt.
$$

Their value is $\ell+Lm+L^2 h=xy$ exactly. Seven IFMA instructions accumulate these three numbers. First accumulate terms from the wrapped diagonal, then scale all three accumulators by seven via $(a\ll3)-a$, then add the unwrapped terms. Let $W=k+1+7(d-1-k)$ and $J=\max(W,8(d-1-k))$. The final bounds are $W$ times the per-product column below. The bound for **every partial sum and pre-subtraction shift** uses $J$ instead. This accounts for the larger factor eight, including the temporary value in the shift.

| Integer | Per-product upper bound | Bound with $W\le22$ | Bound with $J\le24$ | Whole high bits free, u64 |
|---|---:|---:|---:|---:|
| $\ell$ | $L-1$ | 99079191802150890 | 108086391056891880 | 7 |
| $m$ | $3(L-1)$ | 297237575406452670 | 324259173170675640 | 5 |
| $h$ | $4095^2+2\cdot4094$ | 369098686 | 402653112 | 35 |

The bounds are inclusive and conservatively independent. Here the bit margin for upper bound $U$ and $b$ available magnitude bits is $b-\operatorname{bitlength}(U)$, with fractional headroom $b-\log_2(U+1)$. To finish once per output, take $q=\lfloor m/2^{12}\rfloor$, $r=q-2^{16}=r_0+Rr_1$ with $0\le r_0<R$. We have $0\le q\le72567767433215$ (17 spare bits), $-65536\le r\le72567767367679$ and $-1\le r_1\le16895$. The code computes a signed shift on the two's-complement representation of $r$. Since $L^2\equiv -256$ and $R(R-1)\equiv-1$,

$$
\ell+Lm+L^2h\equiv
\underbrace{\ell+2^{48}-2^{16}-256h-r_0-r_1}_{v'}
+\underbrace{Rr_0+2^{52}[m]_{4096}}_{w}.
$$

Indeed, $qR^2\equiv q(R-1)\equiv Rr_0-r_0-r_1+2^{16}(R-1)$. The bias keeps $v'\ge281376192397314$. Its subtrahend $256h+r_0\le256\cdot369098686+E$ fits 37 bits. Each summand of $w$ fits one word. Its carry is at most one and contributes $E$ to $v'$. Including that correction, $v'\le99360671073763306$ (7 spare bits). Canonical addition of this value and the low word of $w$ finishes the product. There are $d^2$ bilinear products, $7d^2$ IFMA instructions, $3(d-1)$ shift/subtract pairs and $d$ final reductions. The 50%, 66⅔% and 75% savings for degrees 2, 3 and 4 count final reductions against schoolbook. The savings against Karatsuba are smaller. Degree one is a control and has no opportunity to delay across products.

### Mersenne31

Use $p=2^{31}-1$, $i^2=-1$, $Y^2=2+i$. The first extension is a field since $p=3\pmod4$. The norm of $2+i$ is $5$ and $5^{(p-1)/2}\equiv-1\pmod p$, so the second extension is also a field. The coefficient order is $1,i,Y,iY$. Define $F(t)=(t\mathbin{\&}p)+\lfloor t/2^{31}\rfloor$ for unsigned $t$. Then $F(t)\equiv t$ and $F((p-1)^2)$ need not be its maximum. An inclusive upper bound over $[0,U]$ is $p+\lfloor U/2^{31}\rfloor$.

Standard schoolbook and Karatsuba reduce a single product via $F$ and a conditional subtraction since $p+\lfloor (p-1)^2/2^{31}\rfloor<2p$. Modular sums and differences use inputs $a+b$ and $a+p-b$ in $[0,2p-1]$, then unsigned minimum of the word and its word-sized difference with $p$. If that difference wraps, the minimum selects the first word. Schoolbook and Karatsuba use 4 and 3 field products for quadratic elements and 16 and 9 for the tower.

For the delayed quadratic product $(a+bi)(e+fi)$ use the unsigned integers $ae+p(p-1)-bf$ and $af+be$. The intervals are $[p-1,9223372021822390278]$ and $[0,9223372019674906632]$ (one spare bit each). For the delayed tower product center all eight inputs to $[-B,B]$ where $B=(p-1)/2$ by masked subtraction. Signed 32×32 products then have magnitude at most $B^2$. For inputs $(a,b,c,d)$ and $(e,f,g,h)$ put $u=cg-dh$, $v=ch+dg$ and compute

$$
(ae-bf+2u-v,\;af+be+2v+u,\;ag+ce-bh-df,\;ah+cf+bg+de).
$$

Here $|u|,|v|\le2B^2$. Even the termwise bound $8B^2<2^{63}$ suffices. The tight maximum of $|2u-v|$ is $4B^2$ because $B(|2c-d|+|c+2d|)$ is separately convex in $c,d$ and equals $4B^2$ at every corner. The same argument holds for $2v+u$. Thus all signed partial sums are bounded by $6B^2=6917529014756179974$ (zero whole spare signed magnitude bits). The last two coordinates need only $4B^2$. Each of the four extrema is attainable in isolation. Adding the multiple $2^{32}p$ to each signed result gives an unsigned number in $[2305843017803628538,16140901047315988486]$ (zero whole spare bits), with the low-word sum implementing the signed-to-unsigned bias exactly.

In the quadratic case both accumulators are below $2p^2$. Hence a single fold is below $3p$ and two unsigned minima subtract $p$ up to twice. In the tower the bias requires two folds before one conditional subtraction. The two successive tower upper bounds are 9663676407 and 2147483651 (30 and 32 spare bits), and the latter is below $2p$. There is one final modular reduction per coordinate. Individual fold steps change from 4 to 2 for the quadratic and from 16 to 8 for the tower, excluding canonical sums and differences in the baselines.

## Transform definition and implementation in `ntt.hpp`

The forward map is $y_j=\sum_{k=0}^{N-1}x_k\omega^{jk}$ in natural order on both sides. For each field set $\omega=g^{(p^d-1)/N}$.

| Field | $d$ | $g$ | $v_2(p^d-1)$ |
|---|---:|---:|---:|
| BabyBear | 1 | 31 | 27 |
| KoalaBear | 1 | 3 | 24 |
| Mersenne31 over $i^2=-1$ | 2 | $2+i$ | 32 |

Mersenne31 has $v_2(p-1)=1$. A multiplicative power-of-two NTT of length 4096 or greater cannot exist over its base field. The M2 transform accepts arbitrary interleaved real and imaginary coefficients, including the base-field embedding. The tower is a field since $p\equiv3\pmod4$. In all three rows $g^{(p^d-1)/2}=-1$, verifiable by binary powering. In M2 this also follows from the norm 5 and $5^{(p-1)/2}=-1$. Thus $\omega^{N/2}=-1$ and $\omega$ has exact order $N$. The M2 convention gives $\omega^{N/4}=i$ and $\gamma=\omega^{N/8}=32768(1+i)$.

The plan creates roots, tables and work arrays once. The scalar path uses ordinary residues, scalar modular arithmetic and radix 2. It shares roots and bit reversal with SIMD. The separate Python check is needed to test these choices independently. All SIMD paths gather in bit-reversed order and pair coefficients with fixed permutations for three short radix-2 stages. They omit multiplication at stride one. The baseline continues with radix 2 and canonical reduction of each base product. Variants 2 and 3 use centered representatives after the short stages. Each chooses its largest allowed radix that fits at the current stride. Any remaining single layer is radix 2. The timed path includes permutations, domain changes, scratch traffic and final output conversion. A plan owns mutable scratch. Inputs and outputs are disjoint canonical arrays. Eight 32-bit coefficients widen to eight independent signed 64-bit lanes. All public loops, table indices and stage decisions depend on the plan and position alone.

### Fused stages

Let $s$ be the stride, $r\in\{4,8\}$, $0\le j<s$, $w=\omega^{jN/(rs)}$, $W=\omega^{N/r}$, and let $b(k)$ reverse the low $\log_2 r$ bits. For each contiguous block of size $rs$, write $a_k=x_{j+s b(k)}$. Then

$$
 y_{j+s\ell}=\sum_{k=0}^{r-1}a_k(wW^\ell)^k .
$$

Indeed, a radix-2 merge combines the even and odd halves by their sum and difference after weighting the odd half by $wW^\ell$. Each half uses $w^2,W^2$. Induction yields the displayed rows and accounts for the bit reversal. In particular the first four physical inputs always cover the four even exponents for radix 8.

For radix 4 put $A=a_0,B=w^2a_2,C=wa_1,D=w^3a_3$. The four outputs are
$(A+B)\pm(C+D)$ at indices 0 and 2, and $(A-B)\pm W(C-D)$ at indices 1 and 3. In the prime fields the latter uses precomputed weights $Ww$ and $W^3w^3=-Ww^3$. Every weight includes the Montgomery factor, including the weight for $A$. Radix 8 reuses this four-point formula with $w^2,W^2$. For $0\le\ell<4$, it adds and subtracts $\sum_{k\in\{1,5,3,7\}}a_k(w W^\ell)^k$ for rows $\ell,\ell+4$. This is a deliberate exchange of extra twiddle products and loads for fewer passes.

M2 has cheap multiplication by $i$ via signed exchange. At radix 8 the second four-point merge uses inputs weighted by $w^1,w^5,w^3,w^7$. This gives the odd half up to $\gamma^\ell$. Each half is folded once before that rotation. Multiplication by $\gamma$ takes a sum, a difference and shifts by 15. Powers 2 and 3 use an additional signed exchange where appropriate.

### Lane certificate

Use $R=2^{32}$ and $H=(p-1)/2$. All bounds below enclose every intermediate, including the partial sums in the specified trees. The rectangular product bounds allow independent extreme signs even when the twiddle table precludes simultaneous attainment. For each positive envelope $B$ the exact headroom in bits is $\log_2(2^{63}/B)$. The gap column gives the exact integer distance to the excluded endpoint. Bit values shown in decimal are rounded.

| Field | Envelope $B$ | Integer bound | $2^{63}-B$ | Bits |
|---|---|---:|---:|---:|
| BB | $4H^2$ | 4053239664633446400 | 5170132372221329408 | 1.1862188088 |
| BB | $8H^2$ | 8106479329266892800 | 1116892707587883008 | 0.1862188088 |
| BB | $(R-1)p$ | 8646911286833053695 | 576460750021722113 | 0.0931094040 |
| BB | $4H^2+Rp/2$ | 8376695309056606208 | 846676727798169600 | 0.1389130936 |
| KB | $4H^2$ | 4539909899366170624 | 4683462137488605184 | 1.0226306265 |
| KB | $8H^2$ | 9079819798732341248 | 143552238122434560 | 0.0226306265 |
| KB | $(R-1)p$ | 9151314444981108735 | 72057591873667073 | 0.0113153129 |
| KB | $4H^2+Rp/2$ | 9115567122922078208 | 107804913932697600 | 0.0169618760 |
| M2 | $4H^2$ | 4611686009837453316 | 4611686027017322492 | 1.0000000027 |
| M2 | $8H^2$ | 9223372019674906632 | 17179869176 | 0.0000000027 |
| M2 | $196611p$ | 422218907320317 | 9222949817947455491 | 14.4150154863 |

1. For all fields the scalar oracle and root products have unsigned real numerator $x_0y_0+p^2-x_1y_1\in[2p-1,p^2+(p-1)^2]$ and imaginary numerator in $[0,2(p-1)^2]$, both below $2p^2<2^{63}$. Canonical scalar butterfly intermediates lie in $[0,2p-1]$ and fit 32 bits. SIMD canonical additions and subtractions lie in $[-(p-1),2p-2]$. Compare masks or an unsigned minimum select the canonical answer. When the difference is negative, the unsigned minimum discards the wrapped subtraction candidate. Plan construction uses deliberate arithmetic modulo $R$ for Newton inversion and signed limb encodings. Multiplication by $R$ in twiddle preparation is below $2^{63}$. The five Newton steps double correct inverse bits from 1 to 32 because the new error is the square of the old one.
2. In BB and KB the Montgomery twiddle represents $Rw$. For an integer dot $T$ define $u=Tp^{-1}\bmod R$, choosing either the unsigned or the signed low limb. A signed 32-by-32 multiply forming the low limb has magnitude at most $2^{62}$. The high-half difference $z=\lfloor T/R\rfloor-\lfloor up/R\rfloor=(T-up)/R$ is exact since both products have the same low limb. It represents the intended field result. The baseline uses $0\le T\le4H^2$, unsigned $u$, and computes the difference directly in $[-(R-1)p,4H^2]$. Hence $-p<z<p$. A single masked addition suffices.
3. Centered inputs and weights have magnitude at most $H$. Each partial sum of $k$ terms has magnitude at most $kH^2$. Radix 4 uses $|T|\le4H^2<HR$, unsigned $u$, and separate high halves. Thus $-H-p+1\le z\le H$. Add $p$ if below $-H$. A trailing radix-2 layer uses the same reducer on one product and adds and subtracts centered terms in $[-2H,2H]$, needing at most one addition of $p$. A final radix-4 stage can instead choose signed $u$ and directly subtract in magnitude at most $4H^2+Rp/2<2^{63}$. The quotient is strictly between $-p$ and $p$, so one addition if negative yields canonical output.
4. Radix 8 uses signed $u$ and separate high halves. Since $8H^2<2HR$, the first high half lies in $[-2H,2H-1]$ and the second in $[-H-1,H]$. Thus $-3H\le z\le3H$, restored by adding or subtracting at most one $p$. A final masked addition for negative centered values restores canonical output.
5. In M2 set $F(t)=\lfloor t/2^{31}\rfloor+(t\bmod 2^{31})$. This preserves the residue even for negative $t$. The baseline reduces each of four base products with $0\le F(t)\le2p-1$ and one correction before combining them. A centered complex product has component magnitude at most $2H^2$, and four summed products fit by $8H^2$. This also bounds any trailing radix-2 merge. For $|t|\le8H^2$ the first fold lies in $[-2p,3p]$, and the second in $[-2,p+2]$. One subtraction above $H$ restores centered form. In radix 8 the two first folds precede rotation. The unshifted sum and difference have magnitude at most $6p$, and the merged result at most $(1+2\cdot 32768)3p=196611p<8H^2$. The same two-fold bound applies again. All final coordinates are normalized before interleaving.

### Operation accounting

Each row covers one group at stride at least eight. A normalization means producing a bounded field representative after a product, sum, difference or entire dot. The BB and KB product count includes the Montgomery weight of one. M2 counts scalar products in the complex multiplication and excludes signed exchanges and shifts. The final conversion from centered to canonical is separate.

| Field and group | Base products before reductions | REDCs or individual Mersenne folds | Normalizations |
|---|---:|---:|---:|
| BB/KB two radix-2 layers | 4 | 4 | 12 |
| BB/KB radix 4 | 6 | 4 | 4 |
| BB/KB three radix-2 layers | 12 | 12 | 36 |
| BB/KB radix 8 | 22 | 8 | 8 |
| M2 two radix-2 layers | 16 | 16 | 40 |
| M2 radix 4 | 12 | 16 | 8 |
| M2 three radix-2 layers | 48 | 48 | 120 |
| M2 radix 8 | 28 | 48 | 16 |

The table separates saving normalization points from saving full REDCs or folds. In particular the prime-field radix-8 path saves one third of REDCs and reads 21 table columns versus 12 twiddle values per equivalent radix-2 group. M2 trades canonical corrections for signed partial folds. These counts depend on this schedule and output convention. They do not establish a universal lower bound on reduction instructions.

For the complete Bear transform put $L=\log_2 N$. The first three stages skip unity at stride one and cost $N$ product REDCs total. The eager and radix-4 schedules each use $(L-1)N/2$ including that prefix. The radix-8 schedule replaces $3N/2$ REDCs by $N$ for each full three-layer group. Thus the radix-8 totals are $4N$, $5.5N$ and $6N$ for $L=12,16,18$, compared with $5.5N$, $7.5N$ and $8.5N$. The corresponding savings are $3/11$, $4/15$ and $5/17$. For M2 the table counts complete fused groups. A remaining centered radix-2 stage uses two folds on each component of each output, eight individual folds per pair instead of the eager four.

## Forward transforms for ML-KEM and ML-DSA

Both SIMD variants and the scalar oracle accept one or more ordinary arrays of 256 canonical 32-bit coefficients. Input and output are disjoint. Both SIMD paths include the same packing, permutations and unpacking. All table indices, branches and loop limits depend only on public parameters. No timing or side-channel certification follows from this property.

For each half-length from 128 down by factors of two, traverse blocks left to right and use the next twiddle $z_k=g^{\operatorname{rev}_b(k)}\bmod q$ starting at $k=1$. The butterfly outputs $a+z_k x,a-z_k x$ modulo $q$.

* [FIPS 203, Algorithm 9](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=35) uses $(q,g,b)=(3329,17,7)$ and stops at half-length 2. Pair $i$ contains the even and odd coefficient polynomials evaluated at $17^{2\operatorname{rev}_7(i)+1}$. The power of two dividing $q-1$ is exactly 256, so this is the incomplete transform.
* [FIPS 204, Algorithm 41](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf#page=53) uses $(8380417,1753,8)$ and continues through half-length 1. Output $i$ evaluates the full polynomial at $1753^{2\operatorname{rev}_8(i)+1}$.

Root generation uses modular squaring, with products at most $8380416^2=70231372333056<2^{46}$. Scalar butterfly products satisfy the same bound. Scalar sums and biased differences are below $2q$. Only plan creation uses a 128-bit temporary for the 75-bit numerator $w2^{52}$.

### ML-KEM on 32 signed 16-bit lanes

Take $R=65536$, $q^{-1}\bmod R=62209$, $c=\operatorname{center}_q(zR)$, $s=cq^{-1}\bmod R$. The plan's shift is at most 218103808 and its unsigned product to prepare $s$ is at most $65535\cdot62209=4076866815<2^{32}$. For each $x$, take $y$ as the signed low 16 bits of $xs$. Then
$$
t=\frac{xc-yq}{R}
=\left\lfloor\frac{xc}{R}\right\rfloor-
\left\lfloor\frac{yq}{R}\right\rfloor
\equiv xz\pmod q.
$$
The equal low limbs cancel, including when either signed product is negative. Signed high products and a low product implement this identity exactly. The low selection implements reduction modulo $R$ by design. Even the signed interpretation of the underlying $xs$ product has magnitude at most $14508\cdot32768<2^{29}$.

The eager path adds $q$ if $t<0$, then canonicalizes $a\pm t$ via unsigned minima. The lazy path keeps both signs for seven layers. For $|a|,|x|\le M$, $|c|\le1664$, $|y|\le32768$, put
$$
T=\left\lfloor\frac{1664M+32768q}{65536}\right\rfloor,
\qquad M'=M+T.
$$
Starting at $M=3328$ yields $T=(1749,1793,1838,1885,1933,1982,2032)$ and $M'=(5077,6870,8708,10593,12526,14508,16540)$. Thus $|xc-yq|\le133225984<2^{27}$. The signed output has a certified margin $\log_2(32768/16540)\approx0.9863$ bits. The exact reachable extrema below are tighter.

For final $h=\lfloor20159x/2^{26}\rfloor$, the product magnitude is at most 333429860 and $h\in[-5,4]$. Since $20159q-2^{26}=447$ and $16540\cdot447<2^{26}$, the quotient differs from $x/q$ before flooring by strictly less than $1/q$. The floor can be one low at negative multiples of $q$. In all cases $|hq|\le16645$ and $r=x-hq\in[0,q]$. Unsigned $\min(r,(r-q)\bmod 2^{16})$ produces the unique canonical output. Wrapped candidates in unsigned minimum operations only select the correct sign. The first three layers operate across registers, the final four keep each new dword permutation until one inverse permutation restores pair order.

### ML-DSA on eight IFMA52 lanes

Put $R=2^{52}$, $\mu=\lfloor R/q\rfloor=537395648$, $\rho=R-q\mu=3145280$. Write $S(x,w)=xw-q\lfloor x\lfloor wR/q\rfloor/R\rfloor$ and $B(A)=A-q\lfloor A\mu/R\rfloor$. The identity
$$
S(x,w)=q\left\{x\lfloor wR/q\rfloor/R\right\}+x(wR\bmod q)/R
$$
bounds $S$ in $[0,q]$ whenever $x(q-1)<R$. Here braces denote fractional part. With $x<q$ and nonzero $w$, $S=q$ is impossible because $q$ prime implies $x=0$ in that case. The eager code therefore needs only the two output corrections per butterfly. Likewise $B(A)=q\{A\mu/R\}+A\rho/R$ lies in $[0,2q)$ for $0\le A<R$, and in $[0,q]$ if $A\rho<R$.

For adjacent levels use parent $z=z_k$, children $u=z_{2k},v=z_{2k+1}$ and four inputs $a,b,c,d$ at successive quarter strides. The eager path runs four butterflies. The fused path computes
$$
T=S(c,z),\quad U=B(bu+d(zu\bmod q)),\quad
V=B(bv+d(-zv\bmod q)),\quad L=a+T,\quad H=a+q-T.
$$
The four outputs are $L+U,L+2q-U,H+V,H+2q-V$. Expanding $u(b+zd)$ and $v(b-zd)$ gives exactly the ordinary two layers. If all inputs lie in $[0,M]$, then $L,H\in[0,M+q]$, and every result including the temporary biased sum lies in $[0,M+3q]$.

| Pair of levels | Input cap $M$ | Dot cap $2M(q-1)$ | Output cap |
|---|---:|---:|---:|
| 1, 2 | 8380416 | 140462744666112 | 33521667 |
| 3, 4 | 33521667 | 561851028946944 | 58662918 |
| 5, 6 | 58662918 | 983239313227776 | 83804169 |
| 7, 8 | 83804169 | 1404627597508608 | 108945420 |

Every dot, partial dot, single product and quotient times $q$ is below $R$. The largest certified dot leaves $\log_2(2^{52}/1404627597508608)\approx1.681$ bits in the IFMA limb, or 12.681 bits to the signed 64-bit boundary. The quotient estimates deliberately take the high limb of a $52\times52$ product with zero addend. No full such product is stored in one lane. The final $108945420\rho=342663850617600<R$ allows $B$ followed by one unsigned minimum. The eager sums and biased differences stay below $2q$ except for explicitly wrapped unsigned minimum candidates.

### Exact reachable extrema

The following bounds use all possible independent canonical inputs. Each row gives the global minimum and maximum over lanes and inputs. The last column refers to the lazy values before final canonicalization. The integer interval proof below reproduces every row.

| ML-KEM layer | $xc$ | $t$ | Outputs |
|---|---:|---:|---:|
| 1 | −2522624 … 0 | −1702 … 1650 | −1702 … 5030 |
| 2 | −7630510 … 2503050 | −1767 … 1696 | −3417 … 6797 |
| 3 | −5047833 … 9916506 | −1727 … 1810 | −5191 … 8478 |
| 4 | −12496572 … 13331958 | −1843 … 1859 | −6952 … 10321 |
| 5 | −16127334 … 14894928 | −1903 … 1885 | −8837 … 12140 |
| 6 | −19228312 … 17584854 | −1948 … 1923 | −10691 … 14022 |
| 7 | −22816227 … 22827816 | −2000 … 1998 | −12670 … 16006 |

ML-DSA global minima in this table are all zero.

| ML-DSA layer pair | $cz$ max | $T$ max | Raw dot max | $U,V$ max | Output max |
|---|---:|---:|---:|---:|---:|
| 1, 2 | 40294665928704 | 8380416 | 63080396881920 | 8424466 | 33521667 |
| 3, 4 | 184258239807206 | 8380417 | 381655804739688 | 8646954 | 58647266 |
| 5, 6 | 465697289898120 | 8380417 | 648963257282778 | 8833643 | 83718420 |
| 7, 8 | 663105614941308 | 8380417 | 1322904156990180 | 9304310 | 108846386 |

At any block, equal-position inputs of the next butterfly depend on disjoint sets of original coefficients. Each has the same reachable integer interval $[l,h]$ by induction on the transform tree. For ML-KEM, enumerate the one-dimensional image of every integer in that interval under the fixed twiddle. Intervals shifted by each image value cover their convex hull whenever consecutive shifts differ by at most the interval length. The proof checks that condition for every block. This also proves attainability of both endpoints, which interval upper bounds alone would leave open.

For ML-DSA, any interval of length at least $q$ contains all residues. Thus $T$ ranges over all nonzero residues, with 0 added when $l=0$ and $q$ added when $h\ge q$. The first sum and biased difference yield contiguous intervals of length at least $2q-1$. Since each reduced dot lies in $[0,2q-1]$, the same overlap argument applies. To decide whether $r$ is attainable as a reduced dot, solve
$$
A=wx+vy=r+qj,\qquad 0\le r\mu-j\rho<R,\qquad x,y\in[l,h].
$$
The second inequality is equivalent to $j=\lfloor A\mu/R\rfloor$. Divisibility by $g=\gcd(w,v)$ restricts $j$ to a progression modulo $g$. For each such $j$, divide by $g$, solve the linear congruence for $x$ modulo $v/g$, and intersect with the exact interval imposed by $y$. Searching inward from the proved bounds on $r$ finds both extrema. This uses integer arithmetic alone.

Run this supplemental derivation independently of the binary. The enclosed program does no random sampling and uses no source files or imports from the implementation.

~~~sh
export CUDA_VISIBLE_DEVICES=""
for flags in '-I -B' '-I -O -B' '-I -B -W error'
do
    sed -n '/^~~~python$/,/^~~~$/p' PQC_notes.md | sed '1d;$d' | taskset -c 3 python3 $flags -
done
~~~

~~~python
from math import gcd

def require(ok):
    if not ok:
        raise ArithmeticError("interval proof failed")

def root(k, bits, p, g):
    return pow(g, int(f"{k:0{bits}b}"[::-1], 2), p)

def extrema(values):
    return min(values), max(values)

def output_bounds(blocks):
    return min(x for x, _ in blocks), max(y for _, y in blocks)

q = 3329
blocks = [(0, q-1)]
for level in range(7):
    nxt, products, residues = [], [], []
    for i, (l, h) in enumerate(blocks):
        z = root(2**level+i, 7, q, 17)
        c = (65536*z+1664) % q - 1664
        products.extend((l*c, h*c))
        image = sorted({(x*c-q*((x*c*62209+32768) % 65536-32768))//65536
                        for x in range(l, h+1)})
        require(all(b-a <= h-l+1 for a, b in zip(image, image[1:])))
        u, v = image[0], image[-1]
        residues.extend((u, v))
        nxt.extend([(l+u, h+v), (l-v, h-u)])
    blocks = nxt
    print("K", level+1, extrema(products), extrema(residues), output_bounds(blocks))
require(output_bounds(blocks) == (-12670, 16006))

q = 8380417
R = 1 << 52
mu, rho = divmod(R, q)

def dot_bounds(w, v, l, h):
    amin, amax = l*(w+v), h*(w+v)
    require(amax < R)
    g = gcd(w, v)
    a, b = w//g, v//g
    gi, ai = pow(q, -1, g), pow(a, -1, b)
    lo = -(-amin*rho//R)
    hi = (amax*rho + q*(R-1))//R
    def feasible(r):
        start = max(-((r-amin)//q), -((R-1-r*mu)//rho))
        end = min((amax-r)//q, r*mu//rho)
        for j in range(start+(-r*gi-start) % g, end+1, g):
            n = (r+q*j)//g
            low = max(l, -((b*h-n)//a))
            high = min(h, (n-b*l)//a)
            if low+(n*ai-low) % b <= high:
                return True
        return False
    return (next(r for r in range(lo, hi+1) if feasible(r)),
            next(r for r in range(hi, lo-1, -1) if feasible(r)))

blocks = [(0, q-1)]
for level in range(4):
    nxt, products, singles, dots, residues = [], [], [], [], []
    for i, (l, h) in enumerate(blocks):
        k = 4**level+i
        z, u, v = (root(j, 8, q, 1753) for j in (k, 2*k, 2*k+1))
        zu, nv = z*u % q, -z*v % q
        require(l >= 0 and h-l+1 >= q and h*(q-1) < R)
        r, s = int(l > 0), q-int(h < q)
        x, y = l+r, h+s
        a, b = l+q-s, h+q-r
        require(min(y-x, b-a)+1 >= 2*q-1)
        e, f = dot_bounds(u, zu, l, h)
        g, j = dot_bounds(v, nv, l, h)
        nxt.extend([(x+e, y+f), (x+2*q-f, y+2*q-e),
                    (a+g, b+j), (a+2*q-j, b+2*q-g)])
        dots.extend((l*(u+zu), l*(v+nv), h*(u+zu), h*(v+nv)))
        products.extend((l*z, h*z))
        residues.extend((e, f, g, j))
        singles.extend((r, s))
    blocks = nxt
    print("D", level+1, extrema(products), extrema(singles),
          extrema(dots), extrema(residues), output_bounds(blocks))
require(output_bounds(blocks) == (0, 108846386))
~~~

### Operation counts and related work

Count one modular result per product or dot reduction, one per separate sum or difference normalization, and one per final coefficient normalization. Corrections inside those reductions are included in their cost. Instruction counts are reported separately.

| Transform | Eager product reductions | Eager output corrections | Lazy product or dot reductions | Lazy final normalizations | Total reduction sites saved |
|---|---:|---:|---:|---:|---:|
| ML-KEM | 896 | 1792 | 896 | 256 | 1536/2688 = 4/7 |
| ML-DSA | 1024 | 2048 | 768 | 256 | 2048/3072 = 2/3 |

For **product reductions alone** the savings are 0% and 25%, respectively. The delayed ML-DSA path exchanges four scalar twiddle products for five per four-input group. Both need fully counted lane arithmetic. Each eager group takes 12 IFMA instructions per vector of groups and each delayed group takes 11. The final Barrett pass adds 64 IFMA instructions per transform, so total IFMA instructions rise from 384 to 416. Potential speedups come from fewer dependent corrections and more independent chains. The Kyber product sequence stays intact while the add/subtract chains shorten. Exact port occupancy needs counters or an appropriate calibrated model.

[Seiler's 2018 AVX2 work](https://crypto.ethz.ch/publications/Seiler18.html) establishes integer Montgomery arithmetic for NTTs. [Improved Plantard arithmetic](https://ji-peng.com/uploads/tches2022/paper.pdf) demonstrates signed range expansion and different lazy schedules for Kyber and NTTRU on Cortex-M4. An [ISCAS implementation](https://epapers2.org/iscas2025/ESR/paper_details.php?paper_id=2172) covers both Kyber and Dilithium in hardware. These are N0 precedents. Here the concrete IFMA two-term grouping and interval certificates are N1 implementation work. There is no N2 priority claim or direct benchmark against those projects.

## Plonky3 source audit

The comparison uses [Plonky3 commit 0d803737b6](https://github.com/Plonky3/Plonky3/commit/0d803737b681774186cd283b1fd2d8e493655c82), whose [workspace manifest](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/Cargo.toml#L177-L183) declares version 0.8.0. The ratios in this report compare local C++ implementations. This source review supplies no Rust timings. **N0** denotes an established method, **N1** a local implementation choice. The audit supports no **N2** claim of a new research result.

* **BabyBear and KoalaBear, N0.** [p3-baby-bear](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/baby-bear/src/baby_bear.rs#L67-L75) sets the quartic constant to 11. [p3-koala-bear](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/koala-bear/src/koala_bear.rs#L93-L104) sets it to 3 and implements that scale with doubling and addition. The [shared extension dispatch](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/monty-31/src/extension.rs#L22-L37) selects a [specialized quartic product](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/monty-31/src/x86_64_avx512/packing.rs#L1588-L1697) that precomputes three scaled coefficients of the second input and sums four products per coordinate before Montgomery reduction. Even in that AVX-512 module, this particular routine uses 256-bit intrinsics across the four coordinates of one product. Plonky3 also supplies a [four-term AVX-512 dot](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/monty-31/src/x86_64_avx512/packing.rs#L1020-L1128) over canonical representatives. It conditionally subtracts $2^{32}p$ from the full dot via its upper word. **N1** in `bear.hpp` is the particular combination of eight independent products per vector, centered words and a dyadic quotient that leaves an exact, potentially noncanonical representative of the scale. Delaying the four products is already established.
* **Packed extension arithmetic, N0.** The [packed binomial product](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/field/src/extension/packed_binomial_extension.rs#L399-L413) calls the [degree-specific dispatcher](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/field/src/extension/binomial_extension.rs#L589-L600). Its [generic quartic formula](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/field/src/extension/binomial_extension.rs#L774-L821) first contracts the wrapped diagonals for coordinates zero and one and uses length-four dots for coordinates two and three. Thus scalar extension and packed extension are distinct comparison targets. A per-product Montgomery baseline alone cannot establish an improvement over either upstream path.
* **Mersenne31, N0.** [p3-mersenne-31](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/mersenne-31/src/extension.rs#L50-L94) uses the same $Y^2=2+i$ tower and addition-only scale $(u,v)\mapsto(2u-v,u+2v)$. Its [AVX-512 dot](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/mersenne-31/src/x86_64_avx512/packing.rs#L482-L528) separates odd and even words, folds after four products if more terms remain and finishes with two Mersenne folds. **N1** in `wide.hpp` is the signed tower expansion with the $2^{32}p$ bias, its corner bound and strict canonical output.
* **Goldilocks, N0.** [p3-goldilocks extensions](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/goldilocks/src/extension.rs#L10-L78) use the same $X^2-7$ quadratic and a cubic defined by $X^3-X-1$. The $X^3-7$ basis here requires a field isomorphism for cubic coefficient interchange. Upstream [AVX-512 multiplication](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/goldilocks/src/x86_64_avx512/packing.rs#L509-L550) uses four 32-bit partial products. Its [delayed dot and reduction](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/goldilocks/src/x86_64_avx512/packing.rs#L579-L650) already retains carries across two through six full-width products and uses $2^{96}\equiv-1$. **N1** here is the weighted, three-accumulator IFMA schedule in radix $2^{52}$ and the biased $2^{104}\equiv-256$ finish.
* **Inversion and folding, N0.** Plonky3's [batch inversion](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/field/src/batch_inverse.rs#L11-L65) uses prefix products, four chains and 1,024-element chunks, with a nonzero input contract. The local kernel uses four eight-lane vectors per chunk and masks zeros to return zero. The [arity-four FRI row](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/fri/src/two_adic_pcs.rs#L163-L206) uses inverse FFT and Horner evaluation with an extension-valued challenge available. Here the challenge is in the base field, and the interpolation weights become a single dot. The preweighted and weight-generation-inclusive costs answer different timing questions.
* **Transforms, N0.** The [recursive Monty DFT](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/monty-31/src/dft/mod.rs#L54-L75) uses forward decimation in frequency with a [packed radix-16 tail](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/monty-31/src/dft/forward.rs#L229-L259). The Mersenne31 comparison needs particular care. Plonky3's [circle FFT tests](https://github.com/Plonky3/Plonky3/blob/0d803737b681774186cd283b1fd2d8e493655c82/circle/src/cfft.rs#L574-L631) evaluate a circle basis over Mersenne31. The local multiplicative DFT over its quadratic extension uses another domain and coefficient representation. Direct throughput ratios would require matching the transform, ordering, layout, canonicalization and setup conventions first.

## Further prior art and novelty boundaries

* **N0, lazy butterflies.** [Harvey, Faster arithmetic for number-theoretic transforms, Algorithm 3](https://arxiv.org/pdf/1205.2926#page=5) proves the redundant interval $[0,2p)$ for a modified Shoup DIF butterfly with $p<2^w/4$. At $w=32$ the two Bear primes and M31 exceed that threshold. The Python check evaluates the published input and output contract at $w=64$. The native kernels use wider accumulators with tighter centered inputs. The prime-field schedules and bounds here are N1.
* **N0, signed Montgomery.** [Seiler, Faster AVX2 optimized NTT multiplication](https://crypto.ethz.ch/publications/files/Seiler18.pdf) uses integer vector arithmetic and absorbs Montgomery factors into twiddle tables. The signed low-word/high-word identity underlies the present Kyber code. Retaining the short-stage permutations and certifying the exact reachable ranges on this AVX-512 layout are N1.
* **N0, Plantard.** [Huang et al., Algorithm 10](https://cetinkayakoc.net/docs/r21.pdf#page=9) use a signed double-word modular inverse and a biased high product. For a word radix $B$ their multiplication carries the factor $-B^{-2}$, where signed Montgomery carries $B^{-1}$. The verifier absorbs $-B^2$ or $B$ into the known factor and checks both identities against direct multiplication at the boundary points for both PQC moduli. The test uses word sizes 16 and 32, with bias exponents 3 and 8. [Work on Kyber](https://arxiv.org/abs/2309.00440) and [work on small-polynomial Dilithium products](https://junhaohuang.github.io/assets/paper/TCHES2024_2.pdf) study other targets and arithmetic schedules. Here the ML-DSA kernel uses IFMA52 Shoup and Barrett, and the ML-KEM kernel uses signed Montgomery. No timing against an upstream Plantard or Seiler implementation is claimed.
* **N1, engineering.** The combination of centered bounds, generated interpolation weights, exact low-word cancellation, IFMA accumulation, host counter measurements and the independent executable test suite is the deliverable. No search here establishes priority. **N2 is unclaimed.** The performance ratios apply to the named local baselines only.

## Cross-pollination and proposed PR stages

### Verified bridges

The Bear primes have product $P=4289678649214369793<2^{63}$. For residues $u,v$, take
$$
t=u+p_B((v-u)p_B^{-1}\bmod p_K).
$$
Subtract $P$ if $t>P/2$. The result is the unique signed lift for any exact answer with $2|z|<P$. A length-$m$ integer dot with entry bounds $A,B$ therefore needs $2mAB<P$. The field accumulation bound and this reconstruction bound must both hold. For a CRT matrix tile, four products at $A=B=2^{28}$ have magnitude at most $2^{58}$. The native two-prime dot interface and this lift matched exact Python arithmetic for 4096 rows, including both extreme signs.

For $N=4096$ and signed 16-bit inputs the cyclic convolution bound is $N·32768^2=2^{42}$. The same lift is unique. The integration check sends both operands through each native forward transform, multiplies pointwise in Python, runs another forward transform and reads the reversed index scaled by $N^{-1}$. Orthogonality proves this inverse. Every coefficient matched a separate direct convolution with 133 nonzero taps. This is a functional check with an untimed Python middle step.

In the [local kernels track](https://github.com/Moissanite-Labs/kernels/tree/bd079573ad6e7d5f832dd44f51dc4f215f763030/cpu/avx512) the A16 path biases signed nibbles for unsigned-by-signed VNNI. Here the structural connection is an exact change of representative with a bounded correction. For $w∈[-8,7]$, $x∈[-127,127]$, $(w+8)x-8x=wx$. The 4080 possible pairs were checked. A group of 32 has raw magnitude at most 60,960 and corrected magnitude at most 32,512. This operation uses ordinary integer arithmetic. Importing the prime-field reduction into a low-bit decoder would require a separate reason, such as a range-certified CRT dot. The bounds do not imply anything about quantization error before integer encoding.

### Staging blueprint

1. **Foundation-0/math0, arithmetic certificate.** The local checkout at `bb2f250e2ebd0c4d0298f21e966a91a6d15c0ad6` contains [algebra certificates](https://github.com/Foundation-0/math0/tree/bb2f250e2ebd0c4d0298f21e966a91a6d15c0ad6/certs/algebra) and a prior NTT-related study under `studies/track-s23b-jones-cs-poincare-ntt-sigma`. Propose `certs/algebra/delayed-field-accumulation/` with a pure-integer bounds entry point, factor witnesses, the quotient-cell endpoint derivation, CRT identities and adversarial fixtures. Keep its mathematical checks runnable without x86 or a native executable. Include mutations that change $β$, omit the temporary shift by eight, break an odd-frequency exponent or allow an extra signed dot term. Require failed checks for the mutations.
2. **Moissanite-Labs/kernels, ABI and oracle.** At checkout `bd079573ad6e7d5f832dd44f51dc4f215f763030`, stage a proposed `include/field_kernels.h`, portable scalar functions and `tests/test_field_kernels.py`. Specify coefficient order, centered versus canonical values, zero inversion convention, plan ownership, stride and nonaliasing. Include tail handling and CPU-feature dispatch before making the interface public. Keep the reference implementation available on non-AVX-512 hosts.
3. **Moissanite-Labs/kernels, SIMD.** Start under `cpu/avx512/` with Bear dots and quartics, followed by the two wide quartics. Submit NTT, FRI and the PQC schedules as separately reviewable changes. Use the exact wire fixtures and UBSan checks at every stage. For production PQC integration, add official known-answer tests on the enclosing scheme and a dedicated constant-time review. This study checks forward polynomial arithmetic.
4. **Measurements and adoption.** Put the integer samples and CPU metadata in `receipts/` with an independent aggregation check under `verify/`. Compare identical basis, batch size, layout, input range and plan reuse to a pinned upstream build before asserting a project-level improvement. Evaluate several CPU families. Keep ordinary G1 and Karatsuba M2 as controls. Keep policy choices separate from the mathematical certificate.

These are proposed changes. Neither external checkout was edited and no pull request was opened.

## Complete primary benchmark tables

BB, KB, G and M denote BabyBear, KoalaBear, Goldilocks and Mersenne31. The degree suffix counts base-field coefficients. Each multiplication, inversion, dot of length four or fold of four inputs counts as one operation. The NTT rows give **per input point** costs for a complete transform including permutations. Multiply by $N$ for ns or cycles per transform, and divide the point rate by $N$ for transforms/s. M2 counts a complex point as one. Each Kyber and Dilithium operation is an entire transform, measured in batches of 128. FRI shows the input size $N$ and counts $N/4$ outputs. The last BB4 rows vary the working set.

The standard baseline reduces each product in the chosen representation, uses canonical radix 2 for the large NTTs and eager output corrections for PQC. For inversion, standard means individual SIMD Fermat inversion, chain means a single eight-lane prefix chain group, and batch means four groups. Rank7 is interpolation and kara is a reduced cross-term or recursive Karatsuba schedule. The scalar path serves as an exact oracle. Times include the harness call boundary, with no subtraction of estimated loop cost.

| Workload | N or batch | Variant | ns/op | Q1–Q3 ns | M op/s | Core cycles/op | TSC/op | vs standard |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| BB2 | 8192 | standard | 1.2420 | 1.2318–1.2543 | 805.158 | 4.833 | 3.100 | 1.0000× |
| BB2 | 8192 | delayed | 0.7144 | 0.6987–0.7169 | 1399.847 | 2.771 | 1.783 | 1.7386× |
| BB2 | 8192 | kara | 1.4164 | 1.4048–1.4248 | 706.002 | 5.502 | 3.535 | 0.8768× |
| BB2 | 8192 | scalar | 39.3040 | 38.8763–39.5698 | 25.443 | 150.989 | 98.100 | 0.0316× |
| BB4 | 8192 | standard | 4.5131 | 4.5031–4.5471 | 221.576 | 17.483 | 11.264 | 1.0000× |
| BB4 | 8192 | delayed | 1.6316 | 1.6251–1.6398 | 612.902 | 6.329 | 4.072 | 2.7661× |
| BB4 | 8192 | kara | 4.8945 | 4.8824–4.9561 | 204.312 | 18.972 | 12.216 | 0.9221× |
| BB4 | 8192 | rank7 | 5.5825 | 5.5681–5.6246 | 179.131 | 21.538 | 13.933 | 0.8084× |
| BB4 | 8192 | scalar | 97.5997 | 97.0421–99.1943 | 10.246 | 376.441 | 243.601 | 0.0462× |
| BB-dot | 8192 | standard | 1.1602 | 1.1539–1.1774 | 861.909 | 4.346 | 2.896 | 1.0000× |
| BB-dot | 8192 | delayed | 0.4718 | 0.4702–0.4874 | 2119.517 | 1.772 | 1.178 | 2.4591× |
| BB-dot | 8192 | scalar | 9.4843 | 9.3439–10.3213 | 105.438 | 35.536 | 23.672 | 0.1223× |
| BB-inv | 8192 | standard | 40.8429 | 38.0275–42.8829 | 24.484 | 157.771 | 101.940 | 1.0000× |
| BB-inv | 8192 | batch | 1.9915 | 1.8441–2.0554 | 502.134 | 7.538 | 4.971 | 20.5086× |
| BB-inv | 8192 | chain | 2.0635 | 1.9004–2.1905 | 484.620 | 7.929 | 5.150 | 19.7933× |
| BB-inv | 8192 | scalar | 124.0151 | 112.2435–127.5702 | 8.064 | 469.648 | 309.524 | 0.3293× |
| KB2 | 8192 | standard | 1.3123 | 1.2842–1.3172 | 762.000 | 4.839 | 3.275 | 1.0000× |
| KB2 | 8192 | delayed | 0.7307 | 0.7165–0.7356 | 1368.499 | 2.711 | 1.824 | 1.7959× |
| KB2 | 8192 | kara | 1.4942 | 1.4676–1.5042 | 669.256 | 5.527 | 3.729 | 0.8783× |
| KB2 | 8192 | scalar | 42.4543 | 41.5411–42.5736 | 23.555 | 156.565 | 105.962 | 0.0309× |
| KB4 | 8192 | standard | 4.7961 | 4.7783–4.9092 | 208.503 | 18.055 | 11.971 | 1.0000× |
| KB4 | 8192 | delayed | 2.0994 | 2.0837–2.1223 | 476.324 | 7.852 | 5.240 | 2.2845× |
| KB4 | 8192 | kara | 5.4266 | 5.3701–5.5215 | 184.277 | 20.305 | 13.544 | 0.8838× |
| KB4 | 8192 | rank7 | 6.0735 | 5.9505–6.1665 | 164.649 | 22.566 | 15.159 | 0.7897× |
| KB4 | 8192 | scalar | 97.7300 | 96.7183–99.2391 | 10.232 | 365.221 | 243.924 | 0.0491× |
| KB-dot | 8192 | standard | 1.2277 | 1.2140–1.2376 | 814.520 | 4.348 | 3.064 | 1.0000× |
| KB-dot | 8192 | delayed | 0.4943 | 0.4833–0.4957 | 2023.219 | 1.750 | 1.234 | 2.4839× |
| KB-dot | 8192 | scalar | 9.4274 | 9.2886–9.8223 | 106.073 | 33.660 | 23.530 | 0.1302× |
| KB-inv | 8192 | standard | 39.3559 | 38.8846–41.7194 | 25.409 | 158.647 | 98.230 | 1.0000× |
| KB-inv | 8192 | batch | 1.8952 | 1.8466–2.0425 | 527.659 | 7.528 | 4.730 | 20.7665× |
| KB-inv | 8192 | chain | 1.9773 | 1.9533–2.1042 | 505.734 | 7.957 | 4.935 | 19.9036× |
| KB-inv | 8192 | scalar | 125.2614 | 124.0771–133.7983 | 7.983 | 505.980 | 312.636 | 0.3142× |
| G1 | 8192 | standard | 0.5388 | 0.5367–0.5400 | 1855.859 | 2.089 | 1.345 | 1.0000× |
| G1 | 8192 | delayed | 0.5882 | 0.5824–0.5953 | 1700.246 | 2.302 | 1.468 | 0.9162× |
| G1 | 8192 | scalar | 2.5775 | 2.5293–2.5855 | 387.967 | 10.018 | 6.433 | 0.2090× |
| G2 | 8192 | standard | 2.4802 | 2.4613–2.4902 | 403.193 | 9.638 | 6.190 | 1.0000× |
| G2 | 8192 | delayed | 1.6357 | 1.6300–1.6440 | 611.360 | 6.345 | 4.083 | 1.5163× |
| G2 | 8192 | kara | 2.2181 | 2.2100–2.2477 | 450.828 | 8.618 | 5.536 | 1.1181× |
| G2 | 8192 | scalar | 15.5143 | 15.4667–15.7333 | 64.457 | 60.168 | 38.723 | 0.1599× |
| G3 | 8192 | standard | 5.3213 | 5.2781–5.3588 | 187.925 | 20.092 | 13.281 | 1.0000× |
| G3 | 8192 | delayed | 3.1998 | 3.1842–3.2230 | 312.518 | 12.107 | 7.986 | 1.6630× |
| G3 | 8192 | kara | 4.6834 | 4.5550–4.7666 | 213.520 | 17.679 | 11.689 | 1.1362× |
| G3 | 8192 | scalar | 40.8328 | 40.2356–41.3676 | 24.490 | 151.402 | 101.916 | 0.1303× |
| G4 | 8192 | standard | 9.0230 | 8.9454–9.1178 | 110.828 | 34.765 | 22.520 | 1.0000× |
| G4 | 8192 | delayed | 5.0522 | 5.0407–5.0833 | 197.934 | 19.541 | 12.610 | 1.7860× |
| G4 | 8192 | kara | 7.1495 | 7.0829–7.2323 | 139.869 | 27.658 | 17.844 | 1.2620× |
| G4 | 8192 | scalar | 73.9943 | 72.8744–74.4974 | 13.515 | 281.378 | 184.683 | 0.1219× |
| M1 | 8192 | standard | 0.2284 | 0.2259–0.2331 | 4379.103 | 0.878 | 0.570 | 1.0000× |
| M1 | 8192 | delayed | 0.2284 | 0.2263–0.2402 | 4377.773 | 0.877 | 0.570 | 0.9997× |
| M1 | 8192 | scalar | 2.2395 | 2.1688–2.2841 | 446.536 | 8.414 | 5.589 | 0.1020× |
| M2 | 8192 | standard | 0.9874 | 0.9828–0.9992 | 1012.710 | 3.900 | 2.465 | 1.0000× |
| M2 | 8192 | delayed | 1.0768 | 1.0657–1.0856 | 928.701 | 4.240 | 2.687 | 0.9170× |
| M2 | 8192 | kara | 0.7529 | 0.7397–0.7627 | 1328.215 | 2.991 | 1.879 | 1.3115× |
| M2 | 8192 | scalar | 9.7772 | 9.6642–10.1935 | 102.279 | 38.532 | 24.403 | 0.1010× |
| M4 | 8192 | standard | 3.6455 | 3.3593–3.7585 | 274.314 | 14.034 | 9.096 | 1.0000× |
| M4 | 8192 | delayed | 2.2937 | 2.1664–2.4309 | 435.970 | 8.428 | 5.725 | 1.5893× |
| M4 | 8192 | kara | 3.8654 | 3.4513–4.0584 | 258.704 | 14.702 | 9.647 | 0.9431× |
| M4 | 8192 | scalar | 70.5242 | 68.0299–76.8099 | 14.180 | 273.174 | 176.021 | 0.0517× |
| BB-fold | 4096 | standard | 1.2817 | 1.2594–1.3116 | 780.233 | 4.816 | 3.199 | 1.0000× |
| BB-fold | 4096 | delayed | 0.5157 | 0.4843–0.5553 | 1939.039 | 1.911 | 1.287 | 2.4852× |
| BB-fold | 4096 | scalar | 5.9508 | 5.3886–6.6464 | 168.046 | 22.247 | 14.853 | 0.2154× |
| BB-fold | 65536 | standard | 1.2822 | 1.2613–1.3014 | 779.936 | 4.758 | 3.200 | 1.0000× |
| BB-fold | 65536 | delayed | 0.5471 | 0.5350–0.5680 | 1827.808 | 2.058 | 1.366 | 2.3435× |
| BB-fold | 65536 | scalar | 13.0503 | 12.9394–13.1803 | 76.627 | 48.571 | 32.573 | 0.0982× |
| BB-fold | 262144 | standard | 1.2603 | 1.2517–1.2723 | 793.447 | 4.949 | 3.146 | 1.0000× |
| BB-fold | 262144 | delayed | 0.7858 | 0.7810–0.7981 | 1272.529 | 3.042 | 1.960 | 1.6038× |
| BB-fold | 262144 | scalar | 13.5197 | 13.4844–13.5676 | 73.966 | 52.458 | 33.744 | 0.0932× |
| BB-full | 4096 | standard | 2.7654 | 2.7449–2.7783 | 361.607 | 10.782 | 6.902 | 1.0000× |
| BB-full | 4096 | delayed | 1.9323 | 1.9166–1.9573 | 517.519 | 7.618 | 4.823 | 1.4312× |
| BB-full | 4096 | scalar | 27.1382 | 26.7700–27.3495 | 36.848 | 105.859 | 67.735 | 0.1019× |
| BB-full | 65536 | standard | 2.8041 | 2.7572–2.8454 | 356.624 | 10.935 | 6.999 | 1.0000× |
| BB-full | 65536 | delayed | 1.9632 | 1.9229–1.9729 | 509.373 | 7.638 | 4.900 | 1.4283× |
| BB-full | 65536 | scalar | 42.6696 | 42.1162–43.0037 | 23.436 | 164.515 | 106.498 | 0.0657× |
| BB-full | 262144 | standard | 3.1362 | 3.0841–3.1704 | 318.855 | 11.634 | 7.828 | 1.0000× |
| BB-full | 262144 | delayed | 2.2726 | 2.2255–2.2890 | 440.028 | 8.401 | 5.672 | 1.3800× |
| BB-full | 262144 | scalar | 45.9886 | 45.5387–46.1975 | 21.745 | 172.441 | 114.785 | 0.0682× |
| KB-fold | 4096 | standard | 1.2540 | 1.2428–1.3006 | 797.465 | 4.494 | 3.130 | 1.0000× |
| KB-fold | 4096 | delayed | 0.4973 | 0.4809–0.5247 | 2010.727 | 1.793 | 1.241 | 2.5214× |
| KB-fold | 4096 | scalar | 5.3637 | 5.3439–5.4260 | 186.439 | 19.259 | 13.387 | 0.2338× |
| KB-fold | 65536 | standard | 1.3145 | 1.2986–1.5114 | 760.760 | 4.804 | 3.281 | 1.0000× |
| KB-fold | 65536 | delayed | 0.6447 | 0.5244–0.7515 | 1551.167 | 2.415 | 1.609 | 2.0390× |
| KB-fold | 65536 | scalar | 13.7104 | 13.3988–18.1904 | 72.937 | 50.381 | 34.220 | 0.0959× |
| KB-fold | 262144 | standard | 1.4571 | 1.3977–1.4794 | 686.312 | 5.351 | 3.635 | 1.0000× |
| KB-fold | 262144 | delayed | 0.8637 | 0.8418–0.9194 | 1157.873 | 3.245 | 2.155 | 1.6871× |
| KB-fold | 262144 | scalar | 15.1936 | 15.0420–15.4204 | 65.817 | 56.965 | 37.921 | 0.0959× |
| KB-full | 4096 | standard | 2.8565 | 2.7653–3.1043 | 350.074 | 10.816 | 7.129 | 1.0000× |
| KB-full | 4096 | delayed | 2.0543 | 1.9738–2.1780 | 486.787 | 7.856 | 5.125 | 1.3905× |
| KB-full | 4096 | scalar | 35.0851 | 33.7211–44.5785 | 28.502 | 129.938 | 87.570 | 0.0814× |
| KB-full | 65536 | standard | 2.7747 | 2.7182–2.8150 | 360.393 | 10.808 | 6.926 | 1.0000× |
| KB-full | 65536 | delayed | 1.9543 | 1.9325–1.9684 | 511.688 | 7.678 | 4.878 | 1.4198× |
| KB-full | 65536 | scalar | 48.0833 | 47.0657–48.4327 | 20.797 | 187.522 | 120.013 | 0.0577× |
| KB-full | 262144 | standard | 3.0335 | 2.9758–3.0538 | 329.651 | 11.889 | 7.571 | 1.0000× |
| KB-full | 262144 | delayed | 2.1386 | 2.1058–2.2062 | 467.592 | 8.456 | 5.337 | 1.4184× |
| KB-full | 262144 | scalar | 50.7767 | 49.9202–51.2401 | 19.694 | 196.607 | 126.735 | 0.0597× |
| BB-NTT | 4096 | standard | 3.9657 | 3.9205–4.0434 | 252.161 | 15.860 | 9.898 | 1.0000× |
| BB-NTT | 4096 | r4 | 3.7219 | 3.6742–3.7545 | 268.679 | 14.997 | 9.290 | 1.0655× |
| BB-NTT | 4096 | r8 | 3.5610 | 3.5017–3.5841 | 280.822 | 14.234 | 8.888 | 1.1137× |
| BB-NTT | 4096 | scalar | 66.4060 | 66.1261–67.2024 | 15.059 | 267.379 | 165.744 | 0.0597× |
| BB-NTT | 65536 | standard | 4.7159 | 4.6921–4.7290 | 212.049 | 19.278 | 11.770 | 1.0000× |
| BB-NTT | 65536 | r4 | 4.3188 | 4.2693–4.3427 | 231.544 | 17.582 | 10.779 | 1.0919× |
| BB-NTT | 65536 | r8 | 4.5175 | 4.4664–4.6159 | 221.363 | 18.419 | 11.275 | 1.0439× |
| BB-NTT | 65536 | scalar | 88.4990 | 87.4592–89.2949 | 11.300 | 358.556 | 220.891 | 0.0533× |
| BB-NTT | 262144 | standard | 6.2183 | 5.8300–6.5239 | 160.815 | 25.952 | 15.516 | 1.0000× |
| BB-NTT | 262144 | r4 | 6.0090 | 5.7477–6.3448 | 166.417 | 24.336 | 14.996 | 1.0348× |
| BB-NTT | 262144 | r8 | 6.4049 | 6.0845–6.4675 | 156.132 | 26.436 | 15.984 | 0.9709× |
| BB-NTT | 262144 | scalar | 99.0088 | 97.8994–101.1277 | 10.100 | 415.682 | 247.123 | 0.0628× |
| KB-NTT | 4096 | standard | 3.8820 | 3.8783–3.8850 | 257.600 | 15.854 | 9.689 | 1.0000× |
| KB-NTT | 4096 | r4 | 3.6504 | 3.6473–3.6668 | 273.941 | 14.899 | 9.111 | 1.0634× |
| KB-NTT | 4096 | r8 | 3.4965 | 3.4954–3.5109 | 286.003 | 14.272 | 8.727 | 1.1103× |
| KB-NTT | 4096 | scalar | 65.4991 | 65.4815–65.5702 | 15.267 | 267.377 | 163.481 | 0.0593× |
| KB-NTT | 65536 | standard | 4.5087 | 4.4589–4.5518 | 221.795 | 19.066 | 11.253 | 1.0000× |
| KB-NTT | 65536 | r4 | 4.1072 | 4.0915–4.1743 | 243.477 | 17.489 | 10.251 | 1.0978× |
| KB-NTT | 65536 | r8 | 4.3223 | 4.2534–4.3278 | 231.356 | 18.099 | 10.788 | 1.0431× |
| KB-NTT | 65536 | scalar | 84.2416 | 84.0145–84.7832 | 11.871 | 356.919 | 210.264 | 0.0535× |
| KB-NTT | 262144 | standard | 6.5333 | 5.8757–6.7082 | 153.063 | 28.188 | 16.304 | 1.0000× |
| KB-NTT | 262144 | r4 | 5.8970 | 5.5192–6.2043 | 169.577 | 25.228 | 14.718 | 1.1079× |
| KB-NTT | 262144 | r8 | 6.5134 | 6.1521–6.7753 | 153.529 | 26.931 | 16.249 | 1.0030× |
| KB-NTT | 262144 | scalar | 99.8281 | 99.2702–100.8360 | 10.017 | 420.851 | 249.160 | 0.0654× |
| M2-NTT | 4096 | standard | 6.9448 | 6.9106–7.0440 | 143.993 | 28.154 | 17.334 | 1.0000× |
| M2-NTT | 4096 | r4 | 6.0141 | 5.9573–6.0427 | 166.276 | 24.182 | 15.011 | 1.1548× |
| M2-NTT | 4096 | r8 | 5.0693 | 4.9990–5.1051 | 197.264 | 20.405 | 12.653 | 1.3700× |
| M2-NTT | 4096 | scalar | 67.0809 | 66.2274–67.2839 | 14.907 | 267.865 | 167.429 | 0.1035× |
| M2-NTT | 65536 | standard | 9.4343 | 9.3608–9.6301 | 105.996 | 39.792 | 23.537 | 1.0000× |
| M2-NTT | 65536 | r4 | 7.7982 | 7.6578–7.8769 | 128.234 | 32.580 | 19.463 | 1.2098× |
| M2-NTT | 65536 | r8 | 6.9774 | 6.9461–7.1535 | 143.319 | 29.153 | 17.414 | 1.3521× |
| M2-NTT | 65536 | scalar | 86.0798 | 84.7716–86.6719 | 11.617 | 360.452 | 214.852 | 0.1096× |
| M2-NTT | 262144 | standard | 16.0643 | 14.9854–17.1358 | 62.250 | 66.734 | 40.082 | 1.0000× |
| M2-NTT | 262144 | r4 | 14.9534 | 13.4222–18.3563 | 66.874 | 64.530 | 37.314 | 1.0743× |
| M2-NTT | 262144 | r8 | 13.9229 | 12.0495–17.5860 | 71.824 | 58.054 | 34.738 | 1.1538× |
| M2-NTT | 262144 | scalar | 102.2291 | 99.0295–103.8393 | 9.782 | 426.607 | 255.150 | 0.1571× |
| Kyber | 256 | standard | 89.8292 | 88.6029–90.4964 | 11.132 | 348.536 | 224.206 | 1.0000× |
| Kyber | 256 | delayed | 68.1800 | 67.9230–68.5118 | 14.667 | 263.489 | 170.169 | 1.3175× |
| Kyber | 256 | scalar | 5090.0703 | 5018.0664–5123.8477 | 0.196 | 19743.551 | 12704.293 | 0.0176× |
| Dilithium | 256 | standard | 341.1487 | 316.2171–359.6542 | 2.931 | 1202.100 | 851.449 | 1.0000× |
| Dilithium | 256 | delayed | 293.6134 | 223.4918–301.8792 | 3.406 | 1087.471 | 732.628 | 1.1619× |
| Dilithium | 256 | scalar | 6018.3594 | 5996.3398–6234.0469 | 0.166 | 22580.145 | 15020.875 | 0.0567× |
| BB4 | 256 | standard | 4.6007 | 4.4875–4.6519 | 217.358 | 17.465 | 11.482 | 1.0000× |
| BB4 | 256 | delayed | 1.6141 | 1.6122–1.6371 | 619.523 | 6.242 | 4.029 | 2.8502× |
| BB4 | 256 | kara | 4.8064 | 4.7484–4.8187 | 208.056 | 18.399 | 11.996 | 0.9572× |
| BB4 | 256 | rank7 | 5.5899 | 5.5404–5.6059 | 178.893 | 21.423 | 13.952 | 0.8230× |
| BB4 | 256 | scalar | 46.1875 | 45.6054–46.8783 | 21.651 | 174.840 | 115.281 | 0.0996× |
| BB4 | 1024 | standard | 4.5826 | 4.5564–4.6215 | 218.218 | 17.434 | 11.438 | 1.0000× |
| BB4 | 1024 | delayed | 1.6396 | 1.6203–1.6492 | 609.908 | 6.237 | 4.092 | 2.7949× |
| BB4 | 1024 | kara | 4.9147 | 4.8151–4.9323 | 203.472 | 18.653 | 12.267 | 0.9324× |
| BB4 | 1024 | rank7 | 5.6735 | 5.5441–5.6800 | 176.258 | 21.492 | 14.161 | 0.8077× |
| BB4 | 1024 | scalar | 52.9323 | 51.4825–54.1043 | 18.892 | 200.046 | 132.115 | 0.0866× |
| BB4 | 32768 | standard | 4.7568 | 4.7227–4.7742 | 210.225 | 18.796 | 11.872 | 1.0000× |
| BB4 | 32768 | delayed | 2.2788 | 2.2479–2.2951 | 438.834 | 8.902 | 5.687 | 2.0875× |
| BB4 | 32768 | kara | 5.3217 | 5.2721–5.3683 | 187.910 | 20.969 | 13.282 | 0.8939× |
| BB4 | 32768 | rank7 | 6.0073 | 5.9581–6.0383 | 166.463 | 23.653 | 14.993 | 0.7918× |
| BB4 | 32768 | scalar | 104.5677 | 103.8695–105.1853 | 9.563 | 408.383 | 260.994 | 0.0455× |
| BB4 | 262144 | standard | 4.9006 | 4.7964–4.9307 | 204.058 | 20.507 | 12.219 | 1.0000× |
| BB4 | 262144 | delayed | 2.9644 | 2.9100–3.1757 | 337.331 | 12.307 | 7.397 | 1.6531× |
| BB4 | 262144 | kara | 5.6919 | 5.6157–5.7701 | 175.687 | 23.272 | 14.206 | 0.8610× |
| BB4 | 262144 | rank7 | 5.8869 | 5.7820–6.0384 | 169.870 | 24.331 | 14.690 | 0.8325× |
| BB4 | 262144 | scalar | 96.1546 | 95.8546–97.4018 | 10.400 | 402.347 | 239.994 | 0.0510× |
| BB4 | 1048576 | standard | 4.9388 | 4.7867–5.1877 | 202.479 | 19.565 | 12.326 | 1.0000× |
| BB4 | 1048576 | delayed | 3.2513 | 3.1446–3.3383 | 307.570 | 12.951 | 8.114 | 1.5190× |
| BB4 | 1048576 | kara | 5.2282 | 4.9297–5.6908 | 191.271 | 20.685 | 13.047 | 0.9447× |
| BB4 | 1048576 | rank7 | 5.7962 | 5.7217–6.3477 | 172.527 | 23.446 | 14.466 | 0.8521× |
| BB4 | 1048576 | scalar | 95.5060 | 93.0678–97.9383 | 10.471 | 394.296 | 238.381 | 0.0517× |

## Reproduction and integrity

The delivered `SHA256SUMS` covers the report, source, helper scripts, binaries, notes, verification receipts, counter scans and all recorded benchmark data. The self-referential manifest and the pre-existing, actively written launcher log `astra_ultra_door36.log` are excluded. Check the supplied files before recompiling. The commands below copy the sealed inputs into a fresh directory to preserve the original receipts. Run from the report directory on a compatible Linux host. The timing harness requires access to user-mode hardware events and uses Tiger Lake raw event codes. The arithmetic verifier needs no PMU permission.

~~~bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES=""
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
sha256sum --check SHA256SUMS
repro=$(mktemp -d "$PWD/reproduce.XXXXXXXX")
cp Makefile *.hpp driver.cpp *.py *.sh "$repro/"
cd "$repro"
bash host_check.sh > host.txt
taskset -c 3 python3 -I -B run_checked.py make -j1 door36 door36-control > build.log 2>&1
python3 -I -B inspect_asm.py > instructions.csv
bash measure.sh
python3 -I -B summarize.py raw
taskset -c 3 nice -n 8 python3 -I -B run_checked.py make verify > r4.log 2>&1
cat r4.log
tail -2 verify.txt
taskset -c 3 python3 -I -B run_checked.py bash sanitize.sh > sanitizer.log
taskset -c 3 python3 -I -B run_checked.py python3 -I -B -W error stress_pqc.py > stress.log
taskset -c 3 python3 -I -B bridge.py > bridge.txt
taskset -c 3 python3 -I -O -B bridge.py | cmp - bridge.txt
taskset -c 3 python3 -I -B -W error bridge.py | cmp - bridge.txt
taskset -c 10 ./door36-control --bench > control.csv 2> control.log
python3 -I -B summarize.py control
sha256sum door36 door36-control verify*.txt
~~~

`make verify` runs the following sequential checks. Change CPU 3 using `make verify CPU=7` if needed. The benchmark script selects a low-utilization sibling pair dynamically. To reproduce the exact CPU 7 pin, use `make bench CPU=7` and then rerun the summarizer. Repeated wall times, counter measurements and load averages will vary.

~~~bash
taskset -c 3 python3 -I -B verify_door36_exact.py > verify.txt
taskset -c 3 python3 -I -O -B verify_door36_exact.py > verify-opt.txt
taskset -c 3 python3 -I -B -W error verify_door36_exact.py > verify-werror.txt
cmp verify.txt verify-opt.txt
cmp verify.txt verify-werror.txt
~~~

To recompute the aggregate tables from the delivered measurements, run `python3 -I -B summarize.py raw` in a copy of the original directory. Substitute `loaded`, `control` and `busy` to reproduce the other metrics CSVs. The file `instructions.csv` comes from the primary build, and `control-instructions.csv` from the compiler-choice build. The control's R4 receipt predates the additional prior-art comparisons and has the same numerical wire transcript. The separate hardware logs preserve calibration variability. The first busy run records CPU and compiler only.

### Exact integer range ledger

The following is the numeric certificate from the verifier. For $[l,h]$ let $U=\max(|l|,|h|)$. The strict test is $U<2^b$, the integer slack is $2^b-U$, the exact whole-bit margin is $b-\operatorname{bitlength}(U)$ and the fractional margin to the excluded endpoint for $U>0$ is $\log_2(2^b/U)$. Thus the printed integers specify an exact margin even when fewer than one full bit remains. Upper envelopes may be conservative where operands are correlated. Exact attainable extrema are identified separately. The printed 127- and 128-bit bounds are for scalar temporaries. Full-word wraps in carry masks, intentional low-limb extraction and high-half instructions are modeled by their limb identities. A blanket signed 64-bit bound on all mathematical Goldilocks values would be false.

~~~text
Lucas prime 2013265921 witness 31
Lucas prime 2130706433 witness 3
Lucas prime 2147483647 witness 7
Lucas prime 18446744069414584321 witness 7
Lucas prime 3329 witness 3
Lucas prime 8380417 witness 10
integer scales 3,7,11 shift/add costs 2,2,4 (shifts 1..8)
Bear 2013265921 11
centered add/sub [-2013265920,2013265920] <2^31 spare_bits=0 slack=134217728
centered product [-1013309916158361600,1013309916158361600] <2^63 spare_bits=3 slack=8210062120696414208
scale biased numerator [-13153337344,13153337344] <2^63 spare_bits=29 slack=9223372023701438464
scale raw and quotient times p [-12079595526,12079595526] <2^63 spare_bits=29 slack=9223372024775180282
twist exact [-1252698797,1252698797] <2^31 spare_bits=0 slack=894784851
signed m*p or low-limb inverse multiply [-4323455644423159808,4323455644423159808] <2^63 spare_bits=1 slack=4899916392431616000
unsigned m*p [0,8646911286833053695] <2^64 spare_bits=1 slack=9799832786876497921
ext2 t0 [-2274317814170910720,2274317814170910720] <2^63 spare_bits=2 slack=6949054222683865088
ext2 numerator0 [-6597773458594070528,6597773458594070528] <2^63 spare_bits=0 slack=2625598578260705280
ext2 t1 [-2026619832316723200,2026619832316723200] <2^63 spare_bits=2 slack=7196752204538052608
ext2 numerator1 [-6350075476739883008,6350075476739883008] <2^63 spare_bits=0 slack=2873296560114892800
ext4 t0 [-4796333610196008960,4796333610196008960] <2^63 spare_bits=0 slack=4427038426658766848
ext4 numerator0 [-9119789254619168768,9119789254619168768] <2^63 spare_bits=0 slack=103582782235607040
ext4 t1 [-4548635628341821440,4548635628341821440] <2^63 spare_bits=1 slack=4674736408512954368
ext4 numerator1 [-8872091272764981248,8872091272764981248] <2^63 spare_bits=0 slack=351280764089794560
ext4 t2 [-4300937646487633920,4300937646487633920] <2^63 spare_bits=1 slack=4922434390367141888
ext4 numerator2 [-8624393290910793728,8624393290910793728] <2^63 spare_bits=0 slack=598978745943982080
ext4 t3 [-4053239664633446400,4053239664633446400] <2^63 spare_bits=1 slack=5170132372221329408
ext4 numerator3 [-8376695309056606208,8376695309056606208] <2^63 spare_bits=0 slack=846676727798169600
dot4 / FRI / final r4 numerator [-8376695309056606208,8376695309056606208] <2^63 spare_bits=0 slack=846676727798169600
domain setup [0,8646911282538086400] <2^64 spare_bits=1 slack=9799832791171465216
CRT build [0,4053239674699776000] <2^64 spare_bits=2 slack=14393504399009775616
scalar exact before remainder [-69362118900389348898766848000,69362118900389348898766848000] <2^127 spare_bits=31 slack=170141183391107112831297954817117257728
r2 canonical product [0,4053239664633446400] <2^64 spare_bits=2 slack=14393504409076105216
r2 pre-shift difference [-8646911286833053695,4053239664633446400] <2^63 spare_bits=0 slack=576460750021722113
matrix2 numerator before split [-2026619832316723200,2026619832316723200] <2^63 spare_bits=2 slack=7196752204538052608
matrix2 quotient [-2485125120,471859200] <2^63 spare_bits=31 slack=9223372034369650688
matrix4 numerator before split [-4053239664633446400,4053239664633446400] <2^63 spare_bits=1 slack=5170132372221329408
matrix4 quotient [-2956984320,943718400] <2^63 spare_bits=31 slack=9223372033897791488
matrix7 numerator before split [-7093169413108531200,7093169413108531200] <2^63 spare_bits=0 slack=2130202623746244608
matrix7 quotient [-2658140160,2658140161] <2^63 spare_bits=31 slack=9223372034196635647
matrix8 numerator before split [-8106479329266892800,8106479329266892800] <2^63 spare_bits=0 slack=1116892707587883008
matrix8 quotient [-2894069760,2894069761] <2^63 spare_bits=31 slack=9223372033960706047
Bear 2130706433 3
centered add/sub [-2130706432,2130706432] <2^31 spare_bits=0 slack=16777216
centered product [-1134977474841542656,1134977474841542656] <2^63 spare_bits=3 slack=8088394562013233152
scale biased numerator [-4269801472,4269801472] <2^63 spare_bits=31 slack=9223372032584974336
scale raw and quotient times p [-3196059648,3196059648] <2^63 spare_bits=31 slack=9223372033658716160
twist exact [-1073741823,1073741823] <2^31 spare_bits=1 slack=1073741825
signed m*p or low-limb inverse multiply [-4575657223555907584,4575657223555907584] <2^63 spare_bits=1 slack=4647714813298868224
unsigned m*p [0,9151314444981108735] <2^64 spare_bits=1 slack=9295429628728442881
ext2 t0 [-2278891779128295424,2278891779128295424] <2^63 spare_bits=2 slack=6944480257726480384
ext2 numerator0 [-6854549002684203008,6854549002684203008] <2^63 spare_bits=0 slack=2368823034170572800
ext2 t1 [-2269954949683085312,2269954949683085312] <2^63 spare_bits=2 slack=6953417087171690496
ext2 numerator1 [-6845612173238992896,6845612173238992896] <2^63 spare_bits=0 slack=2377759863615782912
ext4 t0 [-4566720387701800960,4566720387701800960] <2^63 spare_bits=1 slack=4656651649152974848
ext4 numerator0 [-9142377611257708544,9142377611257708544] <2^63 spare_bits=0 slack=80994425597067264
ext4 t1 [-4557783558256590848,4557783558256590848] <2^63 spare_bits=1 slack=4665588478598184960
ext4 numerator1 [-9133440781812498432,9133440781812498432] <2^63 spare_bits=0 slack=89931255042277376
ext4 t2 [-4548846728811380736,4548846728811380736] <2^63 spare_bits=1 slack=4674525308043395072
ext4 numerator2 [-9124503952367288320,9124503952367288320] <2^63 spare_bits=0 slack=98868084487487488
ext4 t3 [-4539909899366170624,4539909899366170624] <2^63 spare_bits=1 slack=4683462137488605184
ext4 numerator3 [-9115567122922078208,9115567122922078208] <2^63 spare_bits=0 slack=107804913932697600
dot4 / FRI / final r4 numerator [-9115567122922078208,9115567122922078208] <2^63 spare_bits=0 slack=107804913932697600
domain setup [0,9151314440686141440] <2^64 spare_bits=1 slack=9295429633023410176
CRT build [0,4539909910019702784] <2^64 spare_bits=2 slack=13906834163689848832
scalar exact before remainder [-24183038058199931179415633920,24183038058199931179415633920] <2^127 spare_bits=32 slack=170141183436286193673487372536468471808
r2 canonical product [0,4539909899366170624] <2^64 spare_bits=2 slack=13906834174343380992
r2 pre-shift difference [-9151314444981108735,4539909899366170624] <2^63 spare_bits=0 slack=72057591873667073
matrix2 numerator before split [-2269954949683085312,2269954949683085312] <2^63 spare_bits=2 slack=6953417087171690496
matrix2 quotient [-2659221504,528515072] <2^63 spare_bits=31 slack=9223372034195554304
matrix4 numerator before split [-4539909899366170624,4539909899366170624] <2^63 spare_bits=1 slack=4683462137488605184
matrix4 quotient [-3187736576,1057030144] <2^63 spare_bits=31 slack=9223372033667039232
matrix7 numerator before split [-7944842323890798592,7944842323890798592] <2^63 spare_bits=0 slack=1278529712963977216
matrix7 quotient [-2915155968,2915155969] <2^63 spare_bits=31 slack=9223372033939619839
matrix8 numerator before split [-9079819798732341248,9079819798732341248] <2^63 spare_bits=0 slack=143552238122434560
matrix8 quotient [-3179413504,3179413505] <2^63 spare_bits=31 slack=9223372033675362303
Gold scalar product [0,340282366762482138453292676318389862400] <2^128 spare_bits=0 slack=158456325010081931113378349056
Gold scalar update [0,147573952555316674560] <2^128 spare_bits=61 slack=340282366920938463315800654876451536896
Gold aa [0,18446744065119617025] <2^64 spare_bits=0 slack=8589934591
Gold bb [0,18446744069414584319] <2^64 spare_bits=0 slack=4294967297
Gold cc [0,18446744069414584320] <2^64 spare_bits=0 slack=4294967296
Gold hi [0,18446744065119617025] <2^64 spare_bits=0 slack=8589934591
Gold low word [0,18446744073709551615] <2^64 spare_bits=0 slack=1
Gold1 lo inc shift [0,4503599627370495] <2^64 spare_bits=12 slack=18442240474082181121
Gold1 mid inc shift [0,13510798882111485] <2^64 spare_bits=10 slack=18433233274827440131
Gold1 hi inc shift [0,16777213] <2^64 spare_bits=40 slack=18446744073692774403
Gold1 r [-65536,3298534817791] <2^63 spare_bits=21 slack=9223368738319958017
Gold1 subtrahend [0,8589933823] <2^64 spare_bits=31 slack=18446744065119617793
Gold1 corrected v [281466386710530,4785078898982911] <2^64 spare_bits=11 slack=18441958994810568705
Gold2 lo inc shift [0,36028797018963960] <2^64 spare_bits=9 slack=18410715276690587656
Gold2 mid inc shift [0,108086391056891880] <2^64 spare_bits=7 slack=18338657682652659736
Gold2 hi inc shift [0,134217704] <2^64 spare_bits=37 slack=18446744073575333912
Gold2 r [-65536,26388279001087] <2^63 spare_bits=18 slack=9223345648575774721
Gold2 subtrahend [0,38654699519] <2^64 spare_bits=28 slack=18446744035054852097
Gold2 corrected v [281436321939458,36310276290576376] <2^64 spare_bits=8 slack=18410433797418975240
Gold3 lo inc shift [0,72057594037927920] <2^64 spare_bits=8 slack=18374686479671623696
Gold3 mid inc shift [0,216172782113783760] <2^64 spare_bits=6 slack=18230571291595767856
Gold3 hi inc shift [0,268435408] <2^64 spare_bits=36 slack=18446744073441116208
Gold3 r [-65536,49478023184383] <2^63 spare_bits=17 slack=9223322558831591425
Gold3 subtrahend [0,68719465215] <2^64 spare_bits=28 slack=18446744004990086401
Gold3 corrected v [281406257168386,67835473682169841] <2^64 spare_bits=8 slack=18378908600027381775
Gold4 lo inc shift [0,108086391056891880] <2^64 spare_bits=7 slack=18338657682652659736
Gold4 mid inc shift [0,324259173170675640] <2^64 spare_bits=5 slack=18122484900538875976
Gold4 hi inc shift [0,402653112] <2^64 spare_bits=35 slack=18446744073306898504
Gold4 r [-65536,72567767367679] <2^63 spare_bits=16 slack=9223299469087408129
Gold4 subtrahend [0,98784230911] <2^64 spare_bits=27 slack=18446743974925320705
Gold4 corrected v [281376192397314,99360671073763306] <2^64 spare_bits=7 slack=18347383402635788310
M31 mul [0,4611686009837453316] <2^64 spare_bits=2 slack=13835058063872098300
M2 real [2147483646,9223372021822390278] <2^63 spare_bits=0 slack=15032385530
M2 imag [0,9223372019674906632] <2^64 spare_bits=1 slack=9223372054034644984
M4 cross [-2305843004918726658,2305843004918726658] <2^63 spare_bits=2 slack=6917529031936049150
M4 real/imag [-6917529014756179974,6917529014756179974] <2^63 spare_bits=0 slack=2305843022098595834
M4 high pair [-4611686009837453316,4611686009837453316] <2^63 spare_bits=1 slack=4611686027017322492
M4 unsigned bias [2305843017803628538,16140901047315988486] <2^64 spare_bits=0 slack=2305843026393563130
M fold1 [0,9663676407] <2^64 spare_bits=30 slack=18446744064045875209
M fold2 [0,2147483651] <2^64 spare_bits=32 slack=18446744071562067965
NTT scalar complex products and bias [0,9223372028264841218] <2^63 spare_bits=0 slack=8589934590
M NTT r4 terms or half r8 [-9223372019674906632,9223372019674906632] <2^63 spare_bits=0 slack=17179869176
M signed first fold [-4294967289,6442450935] <2^63 spare_bits=30 slack=9223372030412324873
M gamma8 combine [-422218906927095,422218906927095] <2^63 spare_bits=14 slack=9222949817947848713
M finish1 [-196611,2147680257] <2^63 spare_bits=31 slack=9223372034707095551
M finish2 [-1,2147483648] <2^63 spare_bits=31 slack=9223372034707292160
M finish1 [-4294967289,6442450935] <2^63 spare_bits=30 slack=9223372030412324873
M finish2 [-2,2147483649] <2^63 spare_bits=31 slack=9223372034707292159
K plan [0,4076866815] <2^32 spare_bits=0 slack=218100481
K y*p [-109084672,109084672] <2^31 spare_bits=4 slack=2038398976
K signed low product 0 [-109051904,109051904] <2^31 spare_bits=4 slack=2038431744
K numerator 0 [-114622464,114622464] <2^31 spare_bits=4 slack=2032861184
K output 0 [-5077,5077] <2^15 spare_bits=2 slack=27691
K signed low product 1 [-166363136,166363136] <2^31 spare_bits=3 slack=1981120512
K numerator 1 [-117532800,117532800] <2^31 spare_bits=4 slack=2029950848
K output 1 [-6870,6870] <2^15 spare_bits=2 slack=25898
K signed low product 2 [-225116160,225116160] <2^31 spare_bits=3 slack=1922367488
K numerator 2 [-120516352,120516352] <2^31 spare_bits=4 slack=2026967296
K output 2 [-8708,8708] <2^15 spare_bits=1 slack=24060
K signed low product 3 [-285343744,285343744] <2^31 spare_bits=2 slack=1862139904
K numerator 3 [-123574784,123574784] <2^31 spare_bits=4 slack=2023908864
K output 3 [-10593,10593] <2^15 spare_bits=1 slack=22175
K signed low product 4 [-347111424,347111424] <2^31 spare_bits=2 slack=1800372224
K numerator 4 [-126711424,126711424] <2^31 spare_bits=4 slack=2020772224
K output 4 [-12526,12526] <2^15 spare_bits=1 slack=20242
K signed low product 5 [-410451968,410451968] <2^31 spare_bits=2 slack=1737031680
K numerator 5 [-129927936,129927936] <2^31 spare_bits=4 slack=2017555712
K output 5 [-14508,14508] <2^15 spare_bits=1 slack=18260
K signed low product 6 [-475398144,475398144] <2^31 spare_bits=2 slack=1672085504
K numerator 6 [-133225984,133225984] <2^31 spare_bits=4 slack=2014257664
K output 6 [-16540,16540] <2^15 spare_bits=0 slack=16228
K final product [-333429860,333429860] <2^31 spare_bits=2 slack=1814053788
K final correction [-16645,16645] <2^15 spare_bits=0 slack=16123
D Shoup setup [0,37742038374809742606336] <2^128 spare_bits=53 slack=340282366920938425721336232622025605120
D dot and quotient*p 0 [0,140462744666112] <2^52 spare_bits=5 slack=4363136882704384
D high-limb quotient 0 [0,16760829] <2^52 spare_bits=28 slack=4503599610609667
D lazy 0 [0,33521667] <2^52 spare_bits=27 slack=4503599593848829
D dot and quotient*p 1 [0,561851028946944] <2^52 spare_bits=3 slack=3941748598423552
D high-limb quotient 1 [0,67043325] <2^52 spare_bits=26 slack=4503599560327171
D lazy 1 [0,58662918] <2^52 spare_bits=26 slack=4503599568707578
D dot and quotient*p 2 [0,983239313227776] <2^52 spare_bits=2 slack=3520360314142720
D high-limb quotient 2 [0,117325821] <2^52 spare_bits=25 slack=4503599510044675
D lazy 2 [0,83804169] <2^52 spare_bits=25 slack=4503599543566327
D dot and quotient*p 3 [0,1404627597508608] <2^52 spare_bits=1 slack=3098972029861888
D high-limb quotient 3 [0,167608317] <2^52 spare_bits=24 slack=4503599459762179
D lazy 3 [0,108945420] <2^52 spare_bits=25 slack=4503599518425076
D Barrett residual [0,16760833] <2^52 spare_bits=28 slack=4503599610609663
K 1 (-2522624, 0) (-1702, 1650) (-1702, 5030)
K 2 (-7630510, 2503050) (-1767, 1696) (-3417, 6797)
K 3 (-5047833, 9916506) (-1727, 1810) (-5191, 8478)
K 4 (-12496572, 13331958) (-1843, 1859) (-6952, 10321)
K 5 (-16127334, 14894928) (-1903, 1885) (-8837, 12140)
K 6 (-19228312, 17584854) (-1948, 1923) (-10691, 14022)
K 7 (-22816227, 22827816) (-2000, 1998) (-12670, 16006)
D 1 (0, 40294665928704) (0, 8380416) (0, 63080396881920) (0, 8424466) (0, 33521667)
D 2 (0, 184258239807206) (0, 8380417) (0, 381655804739688) (0, 8646954) (0, 58647266)
D 3 (0, 465697289898120) (0, 8380417) (0, 648963257282778) (0, 8833643) (0, 83718420)
D 4 (0, 663105614941308) (0, 8380417) (0, 1322904156990180) (0, 9304310) (0, 108846386)
N0 Seiler / improved Plantard on both q, scaling agreement. N1 native schedules.
N0 Harvey redundant Shoup range at word size 64, inapplicable directly at 32 bits.
N0 Plonky3 p3-baby-bear and p3-koala-bear use the same quartics and delayed dots.
N0 p3-mersenne-31 tower agrees. N0 p3-goldilocks quadratic agrees, cubic basis differs.
N1 centered twist and IFMA schedules. No N2 or upstream timing claim.
~~~
