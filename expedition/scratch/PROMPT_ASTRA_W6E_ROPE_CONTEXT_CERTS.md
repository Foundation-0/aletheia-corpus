# Brand-New Public Repository Task: `Moissanite-Labs/rope-context-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6e-rope-context-certs`
(target GitHub repo: `Moissanite-Labs/rope-context-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Rotary Positional Embeddings (RoPE), affine key-bias rotation equivariance, long-context frequency scaling (NTK/YaRN), and exact long-horizon phase stability**:
1. **Exact-$\mathbb{Q}$ Rational-Circle RoPE Operators & Relative-Position Invariance Certificates:**
   - Parameterize 2D rotational frequency blocks via exact rational circle points $c(t) = \frac{1-t^2}{1+t^2}, s(t) = \frac{2t}{1+t^2}$ ($c^2 + s^2 = 1$, $\det R = +1$ exactly in $\mathbb{Q}$!) and Chebyshev recurrence $R_m = R_1^m$ for multi-head block-diagonal RoPE operators $R_m \in SO(d, \mathbb{Q})$.
   - Certify with zero residual over $\mathbb{Q}$:
     1. Exact orthogonality $R_m^\top R_m = I$ and norm preservation $\|R_m x\|_2^2 = \|x\|_2^2$,
     2. Exact relative-position inner-product invariance $\langle R_m q, R_n k \rangle = \langle q, R_{n-m} k \rangle = \langle R_{m+\Delta} q, R_{n+\Delta} k \rangle$,
     3. Exact **affine key-bias rotation equivariance** $R_m(W_k h + b_k) = R_m(W_k h) + R_m(b_k)$ (proving zero-overhead exact decomposition of rotated key bias under linear quantization/folding of $W_k$!),
     4. Exact long-context norm-conservation across batched attention score matrices.
2. **Exact-$\mathbb{Q}$ Multi-Band Frequency Scaling, Phase Aliasing & Extrapolation Obstruction Certificates:**
   - Certify exact rational wavelength-band monotone scaling (NTK / YaRN piecewise rational ramp $r_i \in [0, 1]$ interpolating high-frequency unscaled bands and low-frequency scaled bands without breaking band monotonicity).
   - Construct explicit **phase-aliasing & extrapolation obstruction witnesses** (exact rational/periodic pairs $(m, n)$ where naive linear scaling or base-period wraparound induces identical rotated inner products for distant tokens, violating positional injectivity, plus exact non-orthogonal counterfeit rotation obstructions!).
3. **Floating-Point Long-Context Phase & Norm-Drift Contrasts:**
   - Construct explicit long-context ($L = 8,192..65,536$) incremental RoPE compositions ($R_1^L$ vs direct trig in `binary32` and `binary64`) exposing measurable norm drift, orthogonality defect, and relative-position shift violations ($\langle R_m q, R_n k\rangle \neq \langle R_{m+\Delta} q, R_{n+\Delta} k\rangle$), contrasted against exact-$\mathbb{Q}$ / fixed-point integer-table invariants.
4. **Bit-Exact C11/SIMD Fused Fixed-Point RoPE + Attention-Score Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a fixed-point (`int32`/`int64` Q-format) block-RoPE rotation & fused $\langle R_m q, R_n k \rangle$ inner-product kernel in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied head dimensions (`64, 96, 128`, plus non-SIMD-multiple edge dims like `70, 134`) and context lengths, and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-unit-circle counterfeit rotation, non-shift-invariant positional operator, exact phase-aliasing collision witness, non-monotone YaRN ramp violation).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `S220`, `S222`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, RoPE/equivariance/aliasing/drift metrics, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6E_ROPE_CONTEXT_CERTS_DEC11.md`
