You are an autonomous frontier-ML-systems & exact-verification research engineer building a brand-new standalone public repository for `Moissanite-Labs`:

- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5w-ssm-scan-certs`
- **Target GitHub Repo (local init only — DO NOT push, DO NOT create remote, DO NOT call `gh`):** `Moissanite-Labs/ssm-scan-certs`
- **License:** Apache-2.0 (`LICENSE` file with copyright `Moissanite-Labs Contributors`, 2026)

### Mission — Exact State-Space Model (SSM / Mamba-2 SSD) Parallel Prefix-Scan Monoid, Rationalized HiPPO-LegS Discretization Stability, Convolution–Recurrence Equivalence & AVX-512F Integer Scan Certifier
Build an exact, zero-float-verification, zero-external-dependency (`stdlib` Python `int`/`fractions.Fraction` + standalone C11 checked `__int128` + AVX-512F exact integer parallel-scan & chunked-SSD kernel) certificate engine for the algebraic invariants of modern linear state-space models (S4 / HiPPO / Mamba / Mamba-2 SSD):

1. **Exact Affine Prefix-Scan Monoid & Arbitrary Chunk-Partition Invariance Certificates:**
   - For arbitrary time-varying selective transitions $(a_t, b_t)$ (both scalar selective gates $a_t \in \mathbb{Q}, b_t \in \mathbb{Q}^d$ and dense $N\times N$ matrix transitions $(A_t, b_t) \in \mathbb{Q}^{N \times N} \times \mathbb{Q}^N$):
     - Certify the exact **associative composition law** $(A_2, b_2) \circ (A_1, b_1) = (A_2 A_1, A_2 b_1 + b_2)$ satisfies exact associativity $((e_3 \circ e_2) \circ e_1) = (e_3 \circ (e_2 \circ e_1))$ and identity $(I, 0)$.
     - Certify **exact 3-way equivalence** with `0` residual in $\mathbb{Q}$ across sequence lengths $L \in \{8, 16, 32, 64\}$:
       1. Sequential recurrence $h_t = A_t h_{t-1} + b_t$,
       2. Exact Blelloch / Kogge–Stone binary-tree parallel prefix scan,
       3. Arbitrary non-uniform multi-chunk scan (splitting at block sizes `B = 3, 4, 7, 8, 16`)!

2. **Exact Mamba-2 Structured State-Space Duality (SSD) Semi-Separable Matrix Equivalence Certificates:**
   - For time-varying selective scalar decay $a_t \in \mathbb{Q}$ (`0 < a_t < 1`), input projections $B_t \in \mathbb{Q}^N$, output projections $C_t \in \mathbb{Q}^N$, and inputs $x_t \in \mathbb{Q}$:
     - Define the lower-triangular **1-semi-separable matrix** $M_{ij} = \left(\prod_{k=j+1}^i a_k\right) C_i^\top B_j$ ($i \ge j$, `0` for $i < j$).
     - Certify **exact 3-way SSD equivalence** (`0` residual in $\mathbb{Q}$!):
       1. Quadratic causal attention form $y = M x$,
       2. Linear recurrent state form $h_t = a_t h_{t-1} + B_t x_t$, $y_t = C_t^\top h_t$,
       3. **Exact Chunked SSD Decomposition** (splitting sequence of length $L = Q \cdot C$ into $Q$ chunks of size $C$: exact intra-chunk quadratic masked-attention + exact chunk-state summary + exact inter-chunk scalar prefix scan + exact chunk-boundary state-to-output projection)!
     - Certify exact **unitary/orthogonal state-basis gauge invariance**: transforming $(A_t, B_t, C_t) \mapsto (S A_t S^{-1}, S B_t, (S^{-\top}) C_t)$ for exact rational invertible $S \in \mathrm{GL}(N, \mathbb{Q})$ leaves the entire input-output map $y_0, \dots, y_{L-1}$ identically invariant (`0` residual)!

3. **Exact Convolution $\leftrightarrow$ Recurrence Duality & Rationalized HiPPO-LegS Tustin/Bilinear Stability Certificates:**
   - **Time-Invariant Convolution–Recurrence Duality:** certify that for LTI SSMs $(\bar{A}, \bar{B}, C, D)$, the causal convolution $y_t = D u_t + \sum_{k=0}^t (C \bar{A}^k \bar{B}) u_{t-k}$ equals the state recurrence identically over $\mathbb{Q}$ across impulse, step, and alternating inputs up to $L = 64$.
   - **Exact Rationalized HiPPO-LegS Matrix (`N = 2, 4, 6, 8`):**
     - Standard HiPPO-LegS has $A_{nk} = -\sqrt{2n+1}\sqrt{2k+1}$ ($n > k$), $-(n+1)$ ($n = k$), $0$ ($n < k$). Via the exact diagonal similarity $D = \operatorname{diag}(\sqrt{2n+1})$, certify the **exact integer similar matrix** $\tilde{A}_{nk} = -(2n+1)$ ($n > k$), $-(n+1)$ ($n = k$), $0$ ($n < k$) has **exact spectrum** $\{-1, -2, \dots, -N\}$ (strictly Hurwitz-stable, triangular exact eigenvalues!) and satisfies the exact similarity identity on polynomial moments!
   - **Exact Bilinear (Tustin / Cayley) Discretization vs Forward-Euler Instability:**
     - Under exact rational Tustin discretization $\bar{A}_{\text{Tustin}}(\Delta) = \left(I - \frac{\Delta}{2} \tilde{A}\right)^{-1} \left(I + \frac{\Delta}{2} \tilde{A}\right) \in \mathbb{Q}^{N \times N}$:
       - Certify **unconditional discrete-time Schur stability** for EVERY positive step size $\Delta \in \{1/4, 1/2, 1, 2, 10\}$ via an **exact rational discrete Lyapunov matrix** $P \succ 0$ satisfying $P - \bar{A}^\top P \bar{A} = Q \succ 0$ (both $P$ and $Q$ verified strictly PD by exact rational LDL$^\top$!) — AND certify every eigenvalue $\lambda_k = \frac{1 - \frac{\Delta}{2}(k+1)}{1 + \frac{\Delta}{2}(k+1)} \in (-1, 1)$ strictly!
     - Contrast directly with **Forward Euler** $\bar{A}_{\text{Euler}}(\Delta) = I + \Delta \tilde{A}$ at $\Delta = 1/2$ on $N = 6$ ($\lambda_5 = 1 - 6/2 = -2$, strictly unstable $|\lambda| = 2 > 1$, certifying exponential state blowup `2^t`!), plus exact `binary32`/`bf16` sequential-vs-parallel prefix-scan rounding divergence witness!

4. **High-Speed Standalone C11 + AVX-512F Exact Fixed-Point / Integer Associative Scan & Chunked-SSD Kernel:**
   - Implement a **standalone C11 + AVX-512F** exact fixed-point integer (`int32_t`/`int64_t` with checked `__int128` / explicit overflow bounds, exact dyadic shift $2^{-s}$ decay gates — ZERO floats!) selective-scan & chunked-SSD kernel across sequence lengths **`L = 256, 1024, 4096, 16384`** and state channels **`D = 64, 128`** with runtime CPUID feature guard + forced scalar parity mode + ASan/UBSan build:
     - Certify **exact `0-bit` (`0-ULP`) integer equality** between: (a) sequential recurrence, (b) Blelloch parallel tree scan, (c) chunked SSD scan (`C = 16, 64`), and (d) AVX-512F vectorized scan!
     - Benchmark median wall-clock speedup of AVX-512F vs scalar C11 (`-O3`) and vs Python (5 runs after warmup, `OMP_NUM_THREADS=1`, reporting exact timings, Mtokens/s, logical GB/s, and clear scope disclaimer).

### Strict Engineering, Verification & Hygiene Standards
- **Zero floats anywhere in verification logic** (only in the isolated non-verifying `binary32`/`bf16` scan-drift contrast demo).
- **Zero shared verification code between Python and C11:**
  - `python/` (stdlib-only, `int`, `fractions.Fraction`, `math.gcd`; **0 bare `assert`** statements anywhere in runtime or verifier code — use explicit `if not ...: raise ValueError(...)`).
  - `c/` standalone C11 (`-std=c11 -O3 -Wall -Wextra -Werror` AND `-fsanitize=address,undefined -fno-omit-frame-pointer`) with checked `__int128` arithmetic + AVX-512F exact scan kernel (runtime CPUID check + forced scalar mode), verifying the exact same serialized canonical certificate corpus independently and producing **byte-for-byte identical verification digest** (`SHA-256`).
- **4-mode Python parity:** run full verification under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, and `python3 -I -O -B -W error` + both C11 builds (`-O3` and ASan/UBSan).
- **Adversarial Mutation & Boundary Audit:**
  - Dedicated mutation harness mutating both **certificate records** AND **source predicates/guards** across Python and C11 (e.g., breaking monoid associativity order, corrupting chunk boundary carry, breaking Lyapunov PSD pivot, flipping Euler stability sign), achieving **100% mutant kill rate** with `0` sanitizer errors.
- **Peak RSS `< 250 MiB`** (`OMP_NUM_THREADS=1 CUDA_VISIBLE_DEVICES=""`).
- **Repository Hygiene & Prose Style:**
  - Initialize clean git repo on branch `main`, write clean, grounded README (natural technical prose, NO hype/marketing fluff, NO internal sprint/track/wave IDs, NO absolute `[REDACTED_SECRET:unix_home_path]` paths anywhere in tracked files, `WEIGHTS=0`, exact Law-4 novelty tag: `N0` mathematics/systems theory, `N1` engineering candidate for exact SSM/SSD certification & verified AVX-512F integer scan kernel).
  - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
  - **DO NOT** run `gh`, **DO NOT** push, **DO NOT** touch any file outside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5w-ssm-scan-certs` except writing the final receipt.
- **Final Receipt:** Write a compact (`<= 30` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5W_SSM_SCAN_CERTS_DEC11.md` containing: repo path, commit SHA, manifest SHA-256, exact record/test counts, verified SSD/HiPPO/Tustin/Lyapunov highlights, AVX-512F speedups & `0`-bit parity, 4-mode Python + C11 byte-for-byte digest, exact mutant kill counts, peak RSS, and Law-4 novelty tag.
