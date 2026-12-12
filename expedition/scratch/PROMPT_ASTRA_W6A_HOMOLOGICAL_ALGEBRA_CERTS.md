# Brand-New Public Repository Task: `Foundation-0/homological-algebra-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6a-homological-algebra-certs`
(target GitHub repo: `Foundation-0/homological-algebra-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and reduction suite for **exact chain complexes, integral Smith Normal Form homology (with torsion!), persistent homology over $\mathbb{F}_2$ and $\mathbb{Q}$, and cohomological/chain-homotopy invariants**:
1. **Exact-$\mathbb{Z}$ Chain Complexes & Smith Normal Form Integral Homology Certificates ($H_k(X; \mathbb{Z})$):**
   - Certify boundary-square-zero ($\partial_{k-1} \partial_k = 0$) over $\mathbb{Z}$ for explicit simplicial/CW complexes: sphere $S^2$, torus $T^2$, real projective plane $\mathbb{R}P^2$ (certifying exact $\mathbb{Z}/2\mathbb{Z}$ torsion in $H_1$!), Klein bottle (certifying $\mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z}$ in $H_1$!), lens spaces / Moore spaces $M(\mathbb{Z}/m\mathbb{Z}, 1)$ with exact $m$-torsion ($m=3,5,6$), dunce hat (contractible: trivial reduced homology despite non-collapsible 2-complex!), and explicit non-orientable / disconnected controls.
   - Certify unimodular Smith Normal Form decompositions $U \partial_k V = D$ with exact $\det(U) = \pm 1, \det(V) = \pm 1$ (verified via exact inverse matrices $U U^{-1} = I$, $V V^{-1} = I$ over $\mathbb{Z}$!) and divisibility $d_1 \mid d_2 \mid \cdots \mid d_r$, yielding exact Betti numbers $\beta_k$, exact torsion invariant factors, and exact Euler–Poincaré identity $\sum_k (-1)^k \operatorname{rank}(C_k) = \sum_k (-1)^k \beta_k$.
2. **Exact Chain-Map, Chain-Homotopy & Cohomology Cup-Product Certificates:**
   - Certify explicit chain maps ($f_{k-1}\partial_k = \partial'_k f_k$) and explicit chain homotopies ($\partial'_{k+1} s_k + s_{k-1} \partial_k = f_k - g_k$) proving induced homology equality (e.g., barycentric subdivision / simplicial deformation retraction), plus exact **Universal Coefficient Theorem** torsion-shift witnesses ($\operatorname{Tor}(H_1(\mathbb{R}P^2;\mathbb{Z}), \mathbb{Z}/2\mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$ showing why $\beta_1(\mathbb{R}P^2; \mathbb{F}_2) = 1 \neq 0 = \beta_1(\mathbb{R}P^2; \mathbb{Q})$!).
   - Certify exact $\mathbb{F}_2$ / $\mathbb{Z}$ Alexander–Whitney cup product distinguishing $T^2$ from $S^2 \vee S^1 \vee S^1$ (identical Betti numbers `(1, 2, 1)`, strictly distinct cup-product rings!).
3. **Exact Persistent Homology (Boundary-Matrix Reduction $R = \partial V$ over $\mathbb{F}_2$ and $\mathbb{Q}$) + Floating-Point Rank Destruction Contrasts:**
   - Certify exact upper-triangular unit-diagonal reduction $R = \partial V$ with strictly unique lowest-ones (`low(j)` pairwise distinct), exact birth-death persistence barcodes, and stability-inequality verification on filtered Vietoris–Rips / cubical complexes.
   - **Floating-Point Failure Contrasts:** Construct explicit ill-conditioned integer/rational chain boundaries (e.g., high-multiplier / near-collinear torsion chains and filtrations) where `binary64` SVD/QR misreports Betti rank or completely erases integer torsion ($d_i \ge 2$), whereas the unimodular SNF & exact-$\mathbb{Q}$ certificates recover exact homology and persistence pairs.
4. **Bit-Exact C11/SIMD $\mathbb{F}_2$ Bitset Boundary-Matrix Reduction Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a word-packed `uint64_t` / SIMD (`AVX2` / `AVX-512F` bitwise XOR column reduction with clearing optimization) persistent-homology boundary reduction engine in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`).
   - Verify **0-bit exact barcode & reduced-matrix agreement** across all supported ISA paths (`Scalar`, `AVX2`, `AVX-512F`) and the independent Python `int` oracle across large synthetic/filtered complexes, and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction` — zero NumPy/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record test bank (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (invalid chain with $\partial^2 \neq 0$, non-unimodular $|\det U| = 2$ fake SNF forgery, false chain homotopy, duplicate-pivot non-reduced persistence matrix).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, SNF/torsion/cup-product/persistence highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6A_HOMOLOGICAL_ALGEBRA_CERTS_DEC11.md`
