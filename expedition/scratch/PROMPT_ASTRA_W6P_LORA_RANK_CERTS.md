# Brand-New Public Repository Task: `Moissanite-Labs/lora-rank-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6p-lora-rank-certs`
(target GitHub repo: `Moissanite-Labs/lora-rank-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **low-rank adaptation (`LoRA` / `rsLoRA` / `DoRA` / `PiSSA`), exact multi-adapter merging cross-term obstructions, rank-stabilized variance scaling, and bit-exact fused base+adapter inference**:
1. **Exact-$\mathbb{Q}$ LoRA Associativity, Rank-Crossover & Multi-Adapter Cross-Term Obstruction Certificates:**
   - Certify exact rational associativity $(W_0 + B A) x = W_0 x + B(A x)$ with zero residual over $\mathbb{Q}$, exact Frobenius-norm & operator-rank certificates (via exact rational RREF / Bareiss minors verifying $\operatorname{rank}(B A) \le r$), and exact parameter/operation crossover inequalities $r (d_{\mathrm{in}} + d_{\mathrm{out}}) < d_{\mathrm{in}} d_{\mathrm{out}}$.
   - Certify exact **naive factor-averaging obstruction** for merging two adapters $(B_1, A_1)$ and $(B_2, A_2)$:
     $$\left(\frac{B_1 + B_2}{2}\right)\left(\frac{A_1 + A_2}{2}\right) - \frac{B_1 A_1 + B_2 A_2}{2} = -\frac{1}{4}(B_1 - B_2)(A_1 - A_2) \neq 0$$
     certifying explicit nonzero interference defect vs **exact block-concatenation / orthogonal-subspace zero-interference witnesses** ($B_1^\top B_2 = 0$ and $A_1 A_2^\top = 0$)!
2. **Exact-$\mathbb{Q}$ `rsLoRA` Variance Scaling, `PiSSA` Residual Initialization & `DoRA` Magnitude-Direction Decomposition Certificates:**
   - Certify exact rational variance preservation under `rsLoRA` scaling $s = \alpha / \sqrt{r}$ ($s^2 r = \alpha^2$ constant across $r \in \{1, 4, 16, 64, 256\}$) vs strict $1/r$ collapse under standard $\alpha/r$ scaling ($s^2 r = \alpha^2 / r \to 0$!).
   - Certify exact rational **principal-subspace residual initialization (`PiSSA`-style)**: given an exact rational orthogonal SVD $W_0 = U \Sigma V^\top$, split $W_0 = W_{\mathrm{res}} + B_0 A_0$ with zero initial forward perturbation ($(W_{\mathrm{res}} + B_0 A_0)x - W_0 x = 0$), exact Frobenius energy split $\|W_0\|_F^2 = \|W_{\mathrm{res}}\|_F^2 + \|B_0 A_0\|_F^2$ (Pythagorean orthogonality $\langle W_{\mathrm{res}}, B_0 A_0 \rangle_F = 0$!), and exact Eckart–Young residual optimality.
   - Certify exact rational **weight-decomposed magnitude–direction (`DoRA`-style)** column normalization $W'_{:,j} = m_j \frac{v_j}{\|v_j\|_2}$ on Pythagorean rational column vectors (exact $\|W'_{:,j}\|_2^2 = m_j^2$ and exact cosine-direction identity!).
3. **Floating-Point Failure Contrasts (Frozen-Base Absorption Erasure in `bf16`/`fp16`):**
   - Construct explicit base-weight + small-adapter pairs $(W_0, B A)$ where merging $\operatorname{bf16}(W_0 + B A)$ or $\operatorname{fp16}(W_0 + B A)$ **completely erases** the low-rank adapter update due to mantissa underflow ($\operatorname{bf16}(W_0 + B A) == \operatorname{bf16}(W_0)$ giving `100%` adapter loss!), whereas unmerged fused evaluation $W_0 x + B(A x)$ preserves `100%` of the exact-$\mathbb{Q}$ / integer update!
4. **Bit-Exact C11/SIMD Fused Quantized-Base + Low-Rank Adapter Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact fixed-point (`int8` base weight matrix $W_0$ + `int16`/`int32` low-rank factors $A \in \mathbb{Z}^{r \times d_{\mathrm{in}}}, B \in \mathbb{Z}^{d_{\mathrm{out}} \times r}$ with exact `int64` accumulation) fused `y = W_0 x + B (A x)` kernel in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied matrix shapes & ranks ($r \in \{4, 8, 16, 32\}$ plus non-SIMD-multiple edge dimensions), and benchmark fused vs dense-merged throughput & speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (naive factor-averaging cross-term defect, over-rank counterfeit factorization claiming rank $\le r$, non-orthogonal `PiSSA` residual breaking Pythagorean energy split, non-unit-direction `DoRA` forgery).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, cross-term/rsLoRA/PiSSA/DoRA/bf16-erasure highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6P_LORA_RANK_CERTS_DEC11.md`
