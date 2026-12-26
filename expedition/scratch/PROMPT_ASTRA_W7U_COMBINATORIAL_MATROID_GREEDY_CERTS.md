# Brand-New Public Repository Task: `Foundation-0/combinatorial-matroid-greedy-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7u-combinatorial-matroid-greedy-certs`
(target GitHub repo: `Foundation-0/combinatorial-matroid-greedy-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-integer/finite-field/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Matroid Theory, Rado–Edmonds Greedy Optimality, Edmonds Matroid-Intersection Min-Max Duality, Graphic/Cographic Duality, Submodular Rank Certificates & Representability Obstructions ($F_7$, $U_{2,4}$, Non-Pappus)**:

1. **Exact-$\mathbb{Z}$ Matroid Axioms, Submodular Rank & Rado–Edmonds Greedy-Optimality Certificates:**
   - Certify exhaustive matroid axioms (hereditary + augmentation + rank submodularity $r(A) + r(B) \ge r(A \cup B) + r(A \cap B)$) and exact **Circuit Elimination** across uniform ($U_{k,n}$), graphic ($M(K_4), M(K_5), M(K_{3,3})$), cographic ($M^*(K_4)$), transversal, and linear matroids over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{Q}$.
   - Certify **Rado–Edmonds Greedy Optimality Theorem**: for every valid matroid and arbitrary rational weight functions, the greedy basis equals the exact global maximum-weight basis (verified exhaustively over all bases!), paired with an explicit **Non-Matroid Greedy Failure Obstruction** (a hereditary set system violating the exchange axiom where greedy strictly underperforms the true optimal independent set!).
2. **Exact-$\mathbb{Z}$ Edmonds Matroid-Intersection Min-Max Theorem & Dual Rank-Partition Certificates:**
   - Certify **Edmonds' Matroid Intersection Min-Max Duality** $\max \{|I| : I \in \mathcal{I}_1 \cap \mathcal{I}_2\} = \min_{U \subseteq E} \left(r_1(U) + r_2(E \setminus U)\right)$ with explicit zero-gap primal–dual certificates $(I^*, U^*)$ across graphic $\cap$ partition (rainbow spanning trees!), transversal $\cap$ graphic, and linear $\cap$ linear intersections!
   - Certify an explicit **3-Matroid Intersection NP-Hardness / Duality-Gap Obstruction**: show explicitly on a concrete 3-matroid instance that $\max |I \in \mathcal{I}_1 \cap \mathcal{I}_2 \cap \mathcal{I}_3| < \min_{U_1 \sqcup U_2 \sqcup U_3 = E} (r_1(U_1) + r_2(U_2) + r_3(U_3))$ (proving the 2-matroid min-max identity fails for 3 matroids!).
3. **Exact Field-Representability & Minor-Exclusion Obstructions ($U_{2,4}$, Fano $F_7$, Dual $F_7^*$, Non-Pappus):**
   - Certify **Tutte's Binary-Matroid Obstruction ($U_{2,4}$)**: prove exhaustively that $U_{2,4}$ is representable over $\mathbb{F}_3$ and $\mathbb{Q}$ yet has **ZERO** valid representations over $\mathbb{F}_2$ (only 3 nonzero vectors in $\mathbb{F}_2^2$!).
   - Certify **Fano Matroid $F_7$ Characteristic-2 Obstruction**: prove explicitly that $F_7$ IS linearly representable over $\mathbb{F}_2$ (all 7 nonzero vectors of $\mathbb{F}_2^3$, exact 7 circuits of size 3!) yet CANNOT be represented over $\mathbb{F}_3, \mathbb{F}_5,$ or $\mathbb{Q}$ (explicit algebraic determinant obstruction $2 = 0$!).
   - Certify the **Non-Pappus Matroid** (violating Pappus's hexagon theorem $\implies$ non-representable over ANY field!) and explicit **Floating-Point Rank-Collapse Obstruction** (`binary32` Gaussian elimination misclassifying an independent rational basis as dependent!).
4. **Bit-Exact C11/SIMD $\mathbb{F}_2$-Linear Matroid Rank / Graphic Union-Find & Matroid-Greedy Batch Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact bit-packed $\mathbb{F}_2$ Gaussian-elimination linear-matroid independence/rank oracle & batched greedy/Kruskal basis verifier.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int` oracle across varied ground-set sizes and batch counts, with throughput/speedup benchmarks.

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
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Rado-Edmonds/matroid-intersection/F7-U24-NonPappus/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7U_COMBINATORIAL_MATROID_GREEDY_CERTS_DEC11.md`
