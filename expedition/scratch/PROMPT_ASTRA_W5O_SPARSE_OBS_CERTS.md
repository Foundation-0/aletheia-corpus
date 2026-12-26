You are an autonomous frontier-ML-systems & exact-verification research engineer building a brand-new standalone public repository for `Moissanite-Labs`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5o-sparse-obs-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Moissanite-Labs/sparse-obs-certs`
- **License:** Apache-2.0 (`LICENSE` file with copyright `Moissanite-Labs Contributors`, 2026)

### Mission — Exact N:M Structured Sparsity, Schur-Complement Optimal Brain Surgeon (OBS/SparseGPT) Compensation, Exact Ridge-Regularized Wishart Stability & AVX-512F 2:4 Sparse MatVec Certifier
Build an exact, zero-float-verification, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` + AVX-512F 2:4 compressed sparse matvec engine) certificate engine for the exact linear algebra, optimality conditions, and hardware kernels of structured neural-network pruning:

1. **Exact Optimal Brain Surgeon (OBS / Hassibi–Stork / SparseGPT) Single & Block-Pruning Optimality Certificates:**
   - Given an exact positive-definite rational Hessian $H \in \mathbb{Q}^{d \times d}$ ($H \succ 0$, certified via exact rational LDL$^\top$ factorization!), weight vector $w \in \mathbb{Q}^d$, and pruned subset $M \subset \{0, \dots, d-1\}$ (complement kept set $K = [d] \setminus M$):
     - Certify the **exact block-OBS optimal update** $\delta^*_K = -H_{KK}^{-1} H_{KM} (-w_M) = H_{KK}^{-1} H_{KM} w_M$ (equivalently via inverse Hessian $G = H^{-1}$: $\delta^* = -G_{:, M} (G_{MM})^{-1} w_M$, zeroing $w_M + \delta^*_M = 0$ identically!) and the **exact minimal quadratic loss increase**:
       $$\Delta L^*(M) = \frac{1}{2} (\delta^*)^\top H \delta^* = \frac{1}{2} w_M^\top (G_{MM})^{-1} w_M = \frac{1}{2} w_M^\top (H_{MM} - H_{MK} H_{KK}^{-1} H_{KM}) w_M$$
       certifying the **exact Schur-complement identity** $(G_{MM})^{-1} = H_{MM} - H_{MK} H_{KK}^{-1} H_{KM}$ over $\mathbb{Q}$ with ZERO residual!
     - Certify the **exact KKT global optimality identity** $(H \delta^*)_K = 0$ (meaning EVERY alternative feasible weight update $\delta_K' = \delta^*_K + v$ with $v_M = 0$ satisfies $\frac{1}{2} (\delta')^\top H \delta' = \Delta L^*(M) + \frac{1}{2} v_K^\top H_{KK} v_K \ge \Delta L^*(M)$ strictly whenever $v_K \ne 0$!).
     - **Sharp Magnitude-Pruning vs OBS Separation Witness:** construct explicit exact rational $(H, w)$ matrices where naive magnitude pruning (zeroing the smallest $|w_i|$ with no compensation, OR choosing the wrong coordinate without $G_{ii}^{-1}$ saliency) incurs **$>100\times$ higher quadratic reconstruction error** than exact OBS saliency $s_i = \frac{w_i^2}{2 G_{ii}}$ + compensation!

2. **Exact Sequential Cholesky / SparseGPT Order-Dependence & Exact Global 2:4 Subset Optimality Certificates:**
   - Certify the exact **Cholesky / SparseGPT sequential single-column Schur elimination** formula: updating the remaining Hessian inverse after pruning coordinate $j$ via $G' = G - \frac{G_{:, j} G_{j, :}}{G_{jj}}$ equals $(H_{-j, -j})^{-1}$ identically in $\mathbb{Q}$!
   - **Exact 2:4 Structured Sparsity (`2` nonzeros per `4`-element block) Global Optimum vs Greedy Separation:**
     - Inside a `4`-element block (`6` valid 2:4 masks), certify the **exact global optimal 2:4 mask** $M^* \in \arg\min_{|M|=2} \frac{1}{2} w_M^\top (G_{MM})^{-1} w_M$ by certifying all `6` exact rational losses, AND construct an explicit exact rational witness where:
       1. Naive top-2 magnitude selection picks a strictly suboptimal mask,
       2. Greedy 1-by-1 OBS (prune smallest single-coordinate saliency $w_i^2 / G_{ii}$, update $G$, prune second) picks a **strictly suboptimal** 2:4 pair compared to exact joint 2:4 block-OBS (`M^*` beats greedy strictly in $\mathbb{Q}$!).
     - Also certify exact **SparseGPT sequential-vs-joint equivalence** on **block-diagonal / orthogonal** Hessians ($H_{ij} = 0$ across blocks: sequential = joint = global optimum with `0` gap!).

3. **Exact Wishart-Damped Hessian Conditioning ($H_a = H + a I$) & Rank-Deficient Failure Witness:**
   - Construct an exact rank-deficient empirical covariance $H_0 = X^\top X \in \mathbb{Q}^{d \times d}$ ($\operatorname{rank} H_0 < d$, exact nontrivial nullvector $H_0 v = 0$ certified!) showing why unregularized $a = 0$ OBS is singular / undefined (or amplifies weight updates arbitrarily in near-null directions!).
   - Certify that ridge damping $H_a = H_0 + a I$ ($a \in \mathbb{Q}_{>0}$) restores strict positive definiteness ($H_a \succ 0$ via exact rational LDL$^\top$!) AND certify the **exact ridge bias-variance monotonicity identity** $\frac{d}{da} \text{diag}(H_a^{-1}) < 0$ via the exact finite-difference matrix identity $H_a^{-1} - H_b^{-1} = (b - a) H_a^{-1} H_b^{-1} \succ 0$ for $0 < a < b$!
   - Include an exact **ill-conditioned `binary64` Cholesky/OBS failure control** where naive `binary64` inversion gives wrong optimal 2:4 mask or negative variance $G_{ii} < 0$, contrasted against exact-$\mathbb{Q}$ LDL$^\top$ + C11 checked `__int128` (`0` error!).

4. **Exact 2:4 Bit-Packed Metadata Encoding (`2`-bit indices + `int8`/`int16` values) & High-Speed AVX-512F Exact Integer 2:4 SpMV Kernel:**
   - Define the canonical **2:4 structured sparse packed format**: for each group of `4` weights, store `2` exact signed quantized values (`int16_t` or `int8_t`) + exact `4`-bit metadata pair `(idx0, idx1)` (`0 <= idx0 < idx1 < 4`, exact `6` valid patterns!), guaranteeing **exact 50% weight sparsity** and exact lossless round-trip unpack to the dense `2:4`-sparse matrix!
   - Implement a **standalone C11 + AVX-512F** exact integer (`int16_t × int16_t -> int64_t` / `__int128` exact accumulator — ZERO floats, ZERO overflow!) **2:4 compressed SpMV kernel** (`y = W_sparse x`) alongside a dense exact baseline and forced scalar 2:4 SpMV mode + ASan/UBSan build:
     - Certify **exact bitwise `0-ULP` integer equality** between: (a) dense exact matvec on unpacked matrix, (b) scalar C11 2:4 compressed SpMV, and (c) AVX-512F 2:4 compressed SpMV across realistic transformer MLP dimensions (`(M, K) ∈ {(1024, 1024), (2048, 2048), (4096, 4096)}`, `int16` weights & activations, exact `int64` outputs)!
     - Benchmark median wall-clock speedup of AVX-512F 2:4 SpMV vs scalar 2:4 SpMV and vs dense scalar/AVX-512F (5 runs after warmup, `OMP_NUM_THREADS=1`, reporting exact timings, effective GB/s, and clear scope disclaimer).

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in verification logic** (only in the isolated non-verifying `binary64` Cholesky pitfall demo).
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic + AVX-512F 2:4 SpMV kernel (runtime CPUID check + forced scalar mode), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11 (e.g., corrupted Schur complement, invalid 2:4 index order `idx0 >= idx1`, non-optimal KKT gradient, non-PD Hessian), achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Peak RSS `< 250 MiB`** (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics, `N1` engineering candidate for exact OBS/2:4 certification & verified AVX-512F integer 2:4 SpMV kernel).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5o-sparse-obs-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5O_SPARSE_OBS_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified OBS/2:4/Wishart highlights, AVX-512F speedups & bitwise parity, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, peak RSS, and Law-4 novelty tag.
