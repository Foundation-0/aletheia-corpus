# Local ULTRA Frontier Brief: Door 52 — Exact Universal-Slack Delayed-Reduction AVX-512 Kernels for Poseidon2 ZK-STARK Merkle Hashing (`BabyBear`, `KoalaBear`, `Mersenne31`) & FIPS 203/204 (`ML-KEM` / `ML-DSA`) Full PolyVec + Constant-Time Decompose Pipelines

**Mode:** High-Impact Cryptography & ZK-STARK Systems Engineering (`Door 36` Wave 2 — DO NOT duplicate `Door 36`!). CPU-only (`CUDA_VISIBLE_DEVICES=""`), real native AVX-512 silicon benchmarks on this Intel Core i9-11900H (`avx512f`, `avx512dq`, `avx512bw`, `avx512vl`, `avx512ifma`, `avx512vbmi`, `avx512vnni`).

## Context & Existing Baseline (READ FIRST — DO NOT DUPLICATE!)
Inspect `../door36_pqc_zk_avx512/DOOR36_*.md` (already open in `Moissanite-Labs/kernels#86`), which covered quartic extension products (`BB4`, `KB4`, `G4`, `M4`), dot products, 4-to-1 FRI folding, and forward 256-coeff Kyber/Dilithium NTTs.
Now attack the **two biggest remaining real-world bottlenecks** in global ZK-STARK provers (Plonky3 / SP1 / RISC0 / Stwo / Valida) and NIST Post-Quantum Cryptography (FIPS 203 ML-KEM / FIPS 204 ML-DSA):

### Pillar 1 — Exact Delayed-Reduction AVX-512 Poseidon2 (`t = 16` & `t = 24`) & 16-Lane Batched Merkle Compression over `BabyBear`, `KoalaBear`, and `Mersenne31`
1. **Standard Plonky3 / Horizon-compatible parameterizations:**
   - **BabyBear** ($p = 2^{31} - 2^{27} + 1 = 2013265921$, S-box $x^7$, width $t = 16$ and $t = 24$, $R_F = 8$ external + $R_P = 13$ / $20$ internal rounds).
   - **KoalaBear** ($p = 2^{31} - 2^{24} + 1 = 2130706433$, S-box $x^3$, width $t = 16$ and $t = 24$, $R_F = 8$ external + $R_P = 20$ / $23$ internal rounds).
   - **Mersenne31** ($p = 2^{31} - 1 = 2147483647$, S-box $x^5$, width $t = 16$ and $t = 24$, $R_F = 8$ external + $R_P = 14$ / $22$ internal rounds).
   - Pin exact deterministic Plonky3-standard external MDS matrix (`M_E`: `circ(2,3,1,1)` 4×4 blocks + sum broadcast) and internal diagonal matrix (`M_I = 1 + diag(d_0, ..., d_{t-1})` using exact power-of-two / small-shift diagonals matching Plonky3's exact published constants — cite exact provenance & verify MDS/invertibility!).
2. **Algorithmic Breakthrough — Exact Universal-Slack Delayed Reduction + Register-Resident 16-Way Batching:**
   - Process 16 independent permutations in parallel across AVX-512 16×32-bit lanes (`__m512i`, keeping the entire $t=16$ state in 16 `zmm` registers with **ZERO stack spills** on `zmm0..zmm31`!).
   - Eliminate intermediate canonical reductions in the external 4×4 MDS light layer, internal state sum $\sum s_i$, round-constant additions, and Montgomery / Mersenne31 S-box chains (`x -> x^2 -> x^3 -> x^5 -> x^7`) using **provably overflow-free noncanonical signed/unsigned residue slack** (`[0, 2p)` or `[-p, p)`).
   - Build both **single-permutation latency** and **full 2-to-1 Merkle tree layer compression** (e.g. `4096 -> 2048` and `65536 -> 32768` leaves in 16-way parallel batches), comparing against:
     (a) clean scalar C reference,
     (b) eager-canonical AVX-512 baseline (same 16-way layout, standard Plonky3-style reduction after every add/sub/mul!), and
     (c) delayed-reduction register-resident AVX-512 kernel!

### Pillar 2 — Full FIPS 203 (ML-KEM / Kyber) & FIPS 204 (ML-DSA / Dilithium) End-to-End Bottleneck Kernels (Beyond Forward NTT!)
1. **Delayed-Accumulation `PolyVec` Matrix-Vector Product + Inverse NTT (FIPS 203 `ML-KEM-768` $k=3$ / `ML-KEM-1024` $k=4$, $q=3329$; FIPS 204 `ML-DSA-65` $k \times l = 6 \times 5$ / `ML-DSA-87` $8 \times 7$, $q=8380417$):**
   - In NTT domain, accumulate all $l$ polynomial pointwise/basemul products in wide 32-bit (`ML-KEM`) / 64-bit (`ML-DSA`) AVX-512 accumulators BEFORE performing a single fused Montgomery reduction (`l`-fold reduction cut!), followed by fused delayed-reduction Inverse NTT!
2. **Strictly Constant-Time AVX-512 FIPS 204 `Power2Round`, `Decompose`, `MakeHint`, `UseHint`, and `PolyChkNorm`:**
   - Exact branchless, constant-time AVX-512 vectorizations of FIPS 204 Algorithms 35–39 (`q = 8380417`, $\gamma_2 = (q-1)/88 = 95232$ and $\gamma_2 = (q-1)/32 = 261888$), proving **bit-for-bit identity across ALL $q = 8,380,417$ possible residue inputs (EXHAUSTIVE 100% DOMAIN VERIFICATION — NOT JUST SAMPLING!)** and inspecting compiled assembly (`objdump -d`) to certify **ZERO secret-dependent conditional jumps or memory lookups**!

### Pillar 3 — Universal Exact Interval-Arithmetic Proof + Exhaustive Differential Oracle + Clean Native AVX-512 Silicon Benchmarks
1. **Universal Algebraic Overflow Proof (`verify_door52_exact.py`):**
   - Prove in exact Python `int` interval arithmetic that **every single intermediate 32-bit/64-bit lane across all rounds of Poseidon2 (`t=16, 24`, all 3 fields) and all FIPS 203/204 PolyVec/INTT/Decompose operations NEVER overflows** for ANY valid input in $[0, p-1]$.
   - Run **exhaustive 100% domain verification** for ML-DSA `Power2Round`/`Decompose`/`MakeHint`/`UseHint` (all `8,380,417` inputs for both $\gamma_2$ parameters!) and ML-KEM basemul/barrett/montgomery edge cases, PLUS 10,000+ deterministic PRNG full-permutation differential tests comparing C scalar, eager AVX-512, and delayed AVX-512 bit-for-bit against exact Python `int` reference!
   - Compile ALL C11/AVX-512 code under `-O3 -std=c11 -march=native -Wall -Wextra -Werror -Wpedantic`, audit assembly via `objdump` for **zero vector register spills in the $t=16$ hot loops and zero secret-dependent branches in constant-time PQC kernels**.
   - Run **R4 3-mode parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_door52_exact.py`, byte-identical stdout saved to `R4.txt`.
2. **Real Native AVX-512 Silicon Benchmarks (Disciplined, Randomized Order, Pinned Single Core):**
   - Pin to a single logical core (`taskset -c 7` or `sched_setaffinity`), run `>= 13` randomized-order trials per kernel comparing scalar, eager-canonical AVX-512, and delayed-reduction AVX-512; report median & IQR wall time (`ns/perm`, `M perms/s`, `M hashes/s`, `ns/polyvec`), cycles/op, exact speedup ratios, and exact `objdump` instruction/spill counts.
   - **Honest Law-4 accounting:** Report ANY workload where delayed reduction does not beat eager AVX-512 (e.g., if `t=24` spills on 32 `zmm` registers vs `t=16` zero-spill, report that exact hardware wall honestly!).

## Deliverables (in current working directory)
- `DOOR52_POSEIDON2_PQC_AVX512_REPORT.md` (required `--expect` output; Law-4 honest `N0`/`N1`/`N2` tags, full benchmark tables, universal overflow proof summary, assembly spill/CT audit, clean prose — zero em dashes, zero host paths)
- C11/AVX-512 sources + `Makefile` / `build_and_bench.sh`
- `verify_door52_exact.py`, `R4.txt`, `SHA256SUMS`, `benchmarks/` JSON/CSV receipts, `STAGING.md`.
