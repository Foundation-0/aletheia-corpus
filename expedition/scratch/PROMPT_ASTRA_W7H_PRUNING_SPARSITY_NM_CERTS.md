# Brand-New Public Repository Task: `Moissanite-Labs/pruning-sparsity-nm-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7h-pruning-sparsity-nm-certs`
(target GitHub repo: `Moissanite-Labs/pruning-sparsity-nm-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Structured $N:M$ Sparsity (`2:4` / `1:4` / `4:8`), Exact Optimal-Brain-Surgeon / SparseGPT Hessian Compensation, Mask-Bitpack Bijections & Correlated-Channel Pruning Obstructions**:

1. **Exact-$\mathbb{Q}$ Optimal Brain Surgeon (OBS) / SparseGPT Hessian Weight-Compensation Certificates:**
   - Given an exact positive-definite calibration Hessian $H = X^\top X \in \mathbb{Q}^{d \times d}$ (verified via exact LDL$^\top$ positive pivots!) and a pruned weight index $q$ (or pruned index subset $S$), certify the exact closed-form OBS/SparseGPT optimal weight update $\delta_w = -\frac{w_q}{[H^{-1}]_{qq}} H^{-1} e_q$ (and block-Schur update $\delta_{w_{\bar{S}}} = -H_{\bar{S}\bar{S}}^{-1} H_{\bar{S} S} w_S$!) achieving the **exact global minimum** quadratic reconstruction loss $\Delta L^* = \frac{1}{2} \frac{w_q^2}{[H^{-1}]_{qq}}$ over all feasible masks supported on $\bar{S}$!
   - Certify exact KKT stationarity ($[H(w + \delta_w - w)]_{\bar{S}} = 0$) and strict optimality gap $\Delta L(w_{\text{naive}}) - \Delta L(w_{\text{OBS}}) > 0$ comparing naive magnitude pruning vs Hessian-compensated pruning!
2. **Exact-$\mathbb{Q}$ Structured $N:M$ Sparsity (`2:4`, `1:4`, `4:8`) Metadata Encoding & Wanda/Magnitude Certificates:**
   - Certify exact combinatorial bijection between all $\binom{M}{N}$ valid $N:M$ masks (e.g. all $\binom{4}{2} = 6$ canonical `2:4` masks encoded in 4-bit hardware-style 2-index metadata) and their packed value/index tensors, with zero lossless round-trip error and exact $50\%$ / $75\%$ storage compression ratios.
   - Certify exact **Wanda Metric** ($|w_{ij}| \cdot \|X_j\|_2$, verified via exact squared scores $w_{ij}^2 \cdot \|X_j\|_2^2$ over $\mathbb{Q}$!) against pure magnitude pruning on high-outlier-activation channels, certifying explicit cases where magnitude pruning destroys the outlier channel while Wanda / OBS preserves exact low reconstruction loss!
3. **Obstruction & Floating-Point Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) **Singular / Rank-Deficient Hessian Obstruction** ($H$ with exact nullspace vector $v \neq 0, Hv = 0$ where unregularized $H^{-1}$ fails to exist, cured by Wishart ridge $H + \lambda I \succ 0$!), (b) **Greedy-Sequential vs Joint-Block $2:4$ Pruning Suboptimality Witness** (showing exact rational correlated-pair matrix where picking the two smallest single-weight OBS scores greedily is strictly worse than the true joint `2:4` optimum!), (c) **Illegal $2:4$ Metadata Obstruction** (duplicate index `i == j` or unsorted/out-of-range index), and (d) **`binary32`/`bf16` Cholesky/Inverse Drift** on ill-conditioned calibration Hessians breaking KKT stationarity and yielding worse-than-uncompensated loss!
4. **Bit-Exact C11/SIMD Packed `2:4` Structured Sparse-Dense Matrix-Vector/GEMM Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int8`/`int16` packed `2:4` structured-sparse matrix-vector / GEMM kernel (`int64` exact accumulation using 4-bit `2:4` index metadata + 2 packed nonzeros per 4-group) verified against full dense evaluation.
   - Verify **0-bit exact agreement** across every supported ISA path, the dense reference, and the independent Python `int`/`Fraction` oracle across varied matrix dimensions, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses for every failure class above.
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, OBS/SparseGPT/2:4/Wanda/greedy-obstruction/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7H_PRUNING_SPARSITY_NM_CERTS_DEC11.md`
