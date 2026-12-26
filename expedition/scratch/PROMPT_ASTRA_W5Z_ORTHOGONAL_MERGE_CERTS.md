# Brand-New Public Repository Task: `Moissanite-Labs/orthogonal-merge-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w5z-orthogonal-merge-certs`
(target GitHub repo: `Moissanite-Labs/orthogonal-merge-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`fractions.Fraction` / `int`) + native C11/SIMD certified verification and kernel suite for **orthogonal adapter fine-tuning, Cayley $SO(n)$ holonomy merging, and polar Procrustes model merging**:
1. **Exact-$\mathbb{Q}$ Cayley Transform & $SO(n)$ Group Certificates:**
   - Exact rational Cayley parameterization $Q(A) = (I - A)(I + A)^{-1}$ for rational skew-symmetric matrices $A^\top = -A$ (using exact Bareiss / Gauss–Jordan over `fractions.Fraction`).
   - Certify exact orthogonality $Q^\top Q = I$, exact orientation $\det(Q) = +1$, exact norm preservation $\|Q x\|_2^2 = \|x\|_2^2$, and exact singular-value spectrum invariance of adapted weights $W' = Q W$.
   - **Floating-Point Orthogonality Drift Contrast:** Construct explicit deep compositions (e.g., $k = 200..500$ near-boundary Cayley rotations / products) where `binary64` loses orthogonality ($\|Q^\top Q - I\|_F > 0$, $\det \neq 1$, norm drift) while the exact-$\mathbb{Q}$ / fixed-point certificate stays exact.
2. **Exact-$\mathbb{Q}$ Non-Abelian Holonomy & Commutator Obstruction Certificates (OFT / Adapter Merging):**
   - For two orthogonal adapters $Q_1 = Q(A_1), Q_2 = Q(A_2) \in SO(n)$, certify exact composition holonomy defect $H(A_1, A_2) = Q_1 Q_2 - Q_2 Q_1$ and exact Cayley-average vs sequential-product gap $\|Q(\tfrac{1}{2}(A_1 + A_2)) - Q_1 Q_2\|_F^2 \in \mathbb{Q}$.
   - Prove both **commuting exact-merge witnesses** (block-$2\times 2$ / mutually commuting Cartan subalgebra generators where $Q_1 Q_2 = Q_2 Q_1$ and exact angle addition holds) and **honest non-abelian obstruction witnesses** (non-commuting $SO(3)/SO(4)$ generators where linear parameter averaging strictly disagrees with sequential composition and violates exact gauge commutativity).
3. **Exact-$\mathbb{Q}$ Polar Procrustes Optimality Certificates:**
   - Given a target cross-covariance matrix $M \in \mathbb{Q}^{n\times n}$ and a candidate orthogonal merge matrix $U \in O(n, \mathbb{Q})$ (rational Cayley or Pythagorean Householder/Givens product), certify **global Procrustes optimality** $\arg\max_{V \in O(n)} \operatorname{tr}(V^\top M) = U$ via the exact dual KKT certificate:
     1. $U^\top U = I$,
     2. $S = U^\top M$ is symmetric ($S^\top = S$), and
     3. $S \succeq 0$ certified via exact rational LDL / Sylvester principal-minor decomposition (`d_i >= 0` in `Fraction`)!
   - Include **exact non-optimal obstruction witnesses** (where $S$ is asymmetric or indefinite with an explicit negative eigenvalue direction $v^\top S v < 0$ and a strictly better orthogonal matrix $V$ with $\operatorname{tr}(V^\top M) > \operatorname{tr}(U^\top M)$!).
4. **Bit-Exact C11/SIMD Block-Orthogonal Merge & Adapter Execution Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a fixed-point (`int32`/`int64` Q-format) block-Cayley / Givens-rotation orthogonal adapter fusion and matrix-vector kernel in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA dispatch across all supported host paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit / 0-ULP exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied dimensions (including non-SIMD-multiple edge sizes) and measure speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (singular $I + A$ over $\mathbb{Q}$ / eigenvalue $-1$ reflection boundary, non-abelian holonomy defect, non-optimal Procrustes candidate with strict improvement witness).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `P570`, `P571`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, holonomy/Procrustes/drift metrics, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5Z_ORTHOGONAL_MERGE_CERTS_DEC11.md`
