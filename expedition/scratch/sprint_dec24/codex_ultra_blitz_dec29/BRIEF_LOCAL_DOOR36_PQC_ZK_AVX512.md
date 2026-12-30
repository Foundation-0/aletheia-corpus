# Door 36: Exact Delayed-Reduction Extension-Field & SIMD NTT/FRI Kernel Multiplier for PQC and ZK-STARKs

## Objective
Design, algebraically prove, and benchmark on native host CPU SIMD hardware a **zero-approximation, exact-arithmetic compute multiplier** for modern post-quantum cryptography (ML-KEM / Kyber $q=3329$, ML-DSA / Dilithium $q=8380417$) and ZK-STARK / FRI prime-field & extension-field arithmetic:
- **Goldilocks:** $p = 2^{64} - 2^{32} + 1$ and $\mathbb{F}_{p^2}, \mathbb{F}_{p^3}$
- **BabyBear:** $p = 15 \cdot 2^{27} + 1$ and quartic extension $\mathbb{F}_{p^4} = \mathbb{F}_p[X]/(X^4 - 11)$
- **KoalaBear:** $p = 127 \cdot 2^{24} + 1$ and quartic extension $\mathbb{F}_{p^4} = \mathbb{F}_p[X]/(X^4 - 3)$
- **Mersenne31:** $p = 2^{31} - 1$ and quadratic/quartic tower $\mathbb{F}_{p^2}[Y]/(Y^2 - (2+i))$

Your mission is to achieve a **genuinely faster, bit-exact, formally bounded SIMD compute kernel** (surpassing naive and standard schoolbook/Karatsuba/Montgomery-per-product implementations) by unifying:
1. **Optimal Algebraic Multiplication Schemes over $\mathbb{F}_{p^4}$ and $\mathbb{F}_{p^2}$** (Toom-Cook / Karatsuba / Lagrange-CRT / Winograd with minimal non-scalar multiplications AND minimal signed-additions/shifts for the specific irreducible binomial $X^4 - \beta$ where $\beta \in \{3, 11, 7\}$).
2. **Exact Delayed-Reduction / Lazy-Accumulation Bounds:** Prove exact worst-case integer upper/lower bounds on intermediate accumulators (for `uint64_t` / `int64_t` / `__m256i` / `__m512i` lanes) so multiple products and butterfly stages accumulate BEFORE a single vectorized Montgomery/Barrett/Solinas/Plantard reduction, eliminating 50%-75% of modular reductions in both quartic extension multiplication and multi-layer radix-4/radix-8 NTT butterflies AND FRI folding!
3. **Zero-Branch Native Host SIMD C/C++ Implementation + Benchmark:**
   - First inspect this host's exact CPU flags (`lscpu` / `/proc/cpuinfo` — check AVX2, FMA, AVX-512F/IFMA/VL, BMI2, ADX).
   - Implement clean, portable C11/C++20 kernels with:
     - Reference scalar exact oracle (`uint128_t` / exact schoolbook),
     - Standard baseline SIMD (standard Montgomery/Barrett per-mul),
     - **Delayed-Reduction + Algebraic-Scheme SIMD** (for the host's highest supported ISA — AVX-512 if available, AVX2+FMA otherwise, plus clean AVX-512 codepath compiled & syntax/static-checked if compiler supports `-mavx512f` even if host only runs AVX2!).
   - Benchmark BOTH micro-ops (extension-field mul, fused mul-add dot product, batch inversion) AND end-to-end workloads (radix-4/radix-8 NTT of sizes $N = 2^{12}, 2^{16}, 2^{18}$ over BabyBear/KoalaBear/Mersenne31 + FRI degree-4 folding + Kyber/Dilithium NTT), pinned to a single core with warmup, median/IQR over repeated runs, throughput in `M ops/sec`, `cycles/op` (via `rdtsc` / `clock_gettime`), and bit-for-bit equality against exact reference on `>= 100,000` random + extremal corner-case inputs (`0`, `1`, `p-1`, max-overflow adversarial vectors!).
4. **Zero-Shared-Code Independent Exact Verification Oracle (Laws 3 & 4):**
   - Write an independent Python `int` verifier (`verify_door36_exact.py`, ZERO bare `assert`s, R4 3/3 clean under `-I -B`, `-I -O -B`, `-I -B -W error`) that:
     - Algebraically proves every intermediate bound is strictly below $2^{63}$ or $2^{64}$ (with exact safety margin in bits!) using exact interval/integer arithmetic — NOT merely sampled testing!
     - Cross-checks C binary outputs against independent exact Python `int` field arithmetic on adversarial boundary vectors (all coordinates in `{0, 1, 2, p-2, p-1, (p-1)//2}`) plus `>= 100,000` deterministic PRNG vectors.
     - Explicitly compares against published prior art (Plonky3 `p3-baby-bear` / `p3-koala-bear` / `p3-mersenne-31` / `p3-goldilocks`, Harvey's lazy butterfly, Plantard arithmetic for Kyber/Dilithium, Seiler's AVX2 NTT) with honest `N0`/`N1`/`N2` novelty tags — zero inflated claims!
5. **SOP-27 Recursive Why-Peel & Cross-Pollination:**
   - Why-peel the exact bottleneck (reduction instructions vs multiply-port throughput vs register pressure vs L1/L2 bandwidth) to certified hardware/algebraic bedrock (port utilization, exact lower bound on multiplications per quartic mul + reductions per butterfly).
   - Check structural bridges to our integer/residue compute stacks (e.g., CRT/RNS matmul, residue-free low-bit quantization, and our `Foundation-0/math0` + `Moissanite-Labs/kernels` tracks).

## Hard Operational Constraints
- **DO NOT touch the GPU (`CUDA_VISIBLE_DEVICES=""`) and DO NOT run `lake build` (NO Lean!).**
- Keep RAM usage `< 2 GiB` and respect CPU load (single-threaded pinned benchmarks so you don't distort timings or overload host).
- Zero bare `assert`s in Python verification code; pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`).
- Seal all artifacts with `SHA256SUMS`.

## Required Deliverable
Write the complete, self-contained technical report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door36_pqc_zk_avx512/DOOR36_PQC_ZK_AVX512_REPORT.md`
containing:
1. Executive summary with exact measured host benchmarks (baseline vs delayed-reduction algebraic SIMD, exact speedup ratios, `M ops/s`, `ns/op`, bit-exact verification receipts).
2. Exact algebraic formulas and certified worst-case integer overflow bounds (with exact bit margins) for every field & NTT butterfly.
3. Independent prior-art audit (`Plonky3`, Harvey, Plantard, Seiler) with honest `N0`/`N1`/`N2` tags.
4. Recursive Why-Peel to hardware/algebraic bedrock + concrete PR staging blueprint for `Moissanite-Labs/kernels` and `Foundation-0/math0`.
5. Complete reproduction commands and `SHA256SUMS`.
