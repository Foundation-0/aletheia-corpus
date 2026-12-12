# Brand-New Public Repository Task: `Moissanite-Labs/quant-calibration-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w5y-quant-calibration-certs`
(target GitHub repo: `Moissanite-Labs/quant-calibration-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`fractions.Fraction`) + native C11/AVX-512/BMI2 certified verification and kernel suite for **post-training quantization calibration and sub-2-bit ternary/sparse-sign execution**:
1. **Exact-$\mathbb{Q}$ OBQ / GPTQ Hessian-Inverse & Cholesky/LDL Column-Update Certificates:**
   - Exact rational block LDL / Cholesky decomposition of empirical damped Hessians $H = X^\top X + \lambda I$ (`Fraction`), exact column-by-column quantization error feedback $\delta_q = -\frac{w_q - Q(w_q)}{[H^{-1}]_{qq}} H^{-1}_{:,q}$, and exact closed-form total quadratic loss identity $\Delta W^\top H \Delta W = \sum_q \frac{(w_q - Q(w_q))^2}{[H^{-1}]_{qq}}$.
   - **Floating-Point Failure Contrasts:** Construct explicit ill-conditioned activation Hessians (e.g., high-kurtosis outlier channels + near-collinear features) where `binary64` Cholesky/GPTQ produces wrong sign/pivots, non-PSD breakdown, or measurable quantization-error drift vs the exact-$\mathbb{Q}$ certificate.
2. **Exact-$\mathbb{Q}$ Salience-Scaled Weight Quantization (AWQ-Style Diagonal Gauge) Certificates:**
   - Exact rational certificate for diagonal equivalence $W X = (W \operatorname{diag}(s))(\operatorname{diag}(s)^{-1} X)$, exact per-channel clipping/rounding error under integer/rational grid scales $s_j \in \mathbb{Q}_{>0}$, and exact proof of Pareto dominance over unscaled uniform quantization on heavy-tailed activation distributions (including honest negative/boundary cases where diagonal scaling cannot eliminate cross-channel outlier coupling!).
3. **Exact-$\mathbb{Q}$ Spherical-Shadow Lattice Rounding & Norm-Preservation Certificates (`E8` / `D4` / Spherical-Shell Projection):**
   - Exact rational verification of nearest-lattice-point rounding in $D_4$ and $E_8$ (zero floating point, integer half-grid coordinates), exact Voronoi optimality certificate ($\|x - c\|_2^2 \le \|x - c'\|_2^2$ against all adjacent lattice coset neighbors), and exact radial-shadow energy/norm-preservation identity under integer scale factor.
4. **Bit-Exact `1.58`-Bit Sparse-Sign / Presence+Sign Packed Format & Native C11 Kernel (`Scalar` == `AVX2` == `AVX-512F/BMI2`):**
   - Design a compact presence-mask + sign-bit packed representation (zero LUT overhead, exact ternary $\{-1, 0, +1\}$ with bit-packed active masks and sign words) + exact `int64` block-scaled GEMV/dot-product kernel in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`).
   - Implement **three independent C11 paths** (pure scalar, AVX2, and AVX-512F/BMI2 if CPU flags support it—detect CPU capabilities cleanly at runtime/compile time and test all supported ISA paths on this host) and verify **0-bit / 0-ULP exact equality** across all ISA paths and the independent Python `int`/`Fraction` oracle across diverse matrix shapes, sparsity regimes, and edge sizes (non-multiples of 64/512).
   - Benchmark throughput (`GOPS` / `tok/s` equivalent / speedup vs Python & scalar C11) and measure peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — no NumPy/PyTorch required for core verifier!) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code (use explicit `if not cond: raise AssertionError(...)` or custom exceptions).
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations of verifier logic/certificates — 100% kill rate) + corrupt-record test bank (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest **negative/obstruction witnesses** (e.g., non-PSD un-damped Hessian obstruction, cross-channel outlier coupling that diagonal AWQ scaling cannot cure, non-Voronoi suboptimal lattice rounding witness).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0` (no binary model weights, no `.bin`/`.safetensors`/`.pt` blobs, no `pycache` committed).
  - **ZERO internal IDs** (no `Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `P567`, `P568`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commit messages.
  - Natural, crisp, direct technical prose in `README.md` (no hype, no stock filler, clear scope/limitations, reproducible commands, exact tables of results).
- **Self-Contained Tooling & Artifacts:**
  - `LICENSE` (full Apache-2.0 text), `Makefile` / build script, `README.md`, `src/`, `csrc/`, `tests/`, `data/` (compact deterministic JSONL/JSON certificate corpora), `SHA256SUMS` covering all tracked deliverables, and a passing `aletheia audit-check` (run via `$HOME/.local/bin/aletheia audit-check <repo> --json` if available).
  - Initialize git repo with branch `main` and clean single commit (`git init -b main && git add ... && git commit`).
- **Resource Discipline:** Keep RSS well below `2 GiB`; run single-threaded (`OMP_NUM_THREADS=1`).

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines, exact metrics, commit SHA, test counts, mutation kill rate, speedup, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5Y_QUANT_CALIBRATION_CERTS_DEC11.md`
