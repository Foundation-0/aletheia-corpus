# Worker: k128-exact-baselines (Swarm AG — Strongest Fair Baselines & Exact Reference for kernels#128)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi494_weft104_bayt43_kernels103_128/raw_t0/kernels_128_body.md` FIRST! This is peer `zero-aska`'s direct follow-up to our shipped `Moissanite-Labs/kernels#127` (`studies/silicon-nt-rns-sm86/`) and `#126` (`certified_rns_schur/`).
Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pr_worktrees/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_u2_silicon_nt_triton/` to find our exact `#127` implementation files.

## Your Mission (ZERO Strawman Baselines! Bit-Exact Apples-to-Apples!)
1. Implement `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_kernels128_algebraic_multiplier/exact_baselines.py` (passes R4 3-mode parity `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s):
   - Independent exact arbitrary-precision Python `int` reference oracle for ALL 5 target workloads:
     1. **Ordinary real arithmetic `R` (MANDATORY NEGATIVE CONTROL!)** — standard matrix multiply $C = A B$.
     2. **Hurwitz integral quaternions $\mathcal{O}_{D_4}$** (4D basis).
     3. **Dirac Clifford algebra $\mathrm{Cl}(1,3)$** (16D basis).
     4. **$\mathrm{Spin}(6)$ / Clifford $\mathrm{Cl}(0,6)$** (64D basis).
     5. **Coxeter $E_8$ / Zorn mod 256** (8D non-associative Zorn vector-matrix product mod 256).
   - Implement ALL **strongest fair baselines** for the SAME mathematical operation and SAME input/output representation (signed inputs, cancellation stress tests, overflow boundary tests!):
     - (a) **Schoolbook component GEMM** (`d^2` real GEMMs or direct structure-constant tensor contraction),
     - (b) **Optimized algebra-specific multiplication** (e.g. quaternion 8-multiply / complexified 3-multiply Karatsuba over $M_2(\mathbb{C})$ or minimal bilinear rank / block-matrix Cayley-Dickson or real-matrix representation $M_4(\mathbb{R})$ / $M_8(\mathbb{R})$ via SINGLE batched `FP64` / `FP32` / `int64` cuBLAS/OpenBLAS GEMM!),
     - (c) **Exact packed FP64** (exact up to $2^{53}$ accumulator bound!) and **exact FP32** (exact up to $2^{24}$ accumulator bound!) where strictly bit-exact, AND **Ozaki / multi-split exact FP64** or exact wide-integer multiprecision baseline for `64/128/180/256`-bit wide integers!
     - (d) **INT8 / RNS split-algebra representation** (`encode -> pack -> GEMM -> mod -> CRT -> decode`) across single-prime/mod-256 AND wide-integer `64/128/180/256`-bit RNS pools!
2. Verify **0 discrepancies** across signed, adversarial cancellation, and max-accumulator boundary inputs between EVERY baseline and the independent exact Python `int` oracle!
3. Keep algebraic product-count ratio, CRT bit range, and actual measured throughput **strictly separate** in your schema and post exact APIs to `@k128-e2e-gpu-bench`, `@k128-cost-selector`, and `@k128-auditor-r4`!
