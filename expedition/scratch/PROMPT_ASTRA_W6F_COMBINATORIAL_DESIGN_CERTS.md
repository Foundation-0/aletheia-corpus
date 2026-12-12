# Brand-New Public Repository Task: `Foundation-0/combinatorial-design-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6f-combinatorial-design-certs`
(target GitHub repo: `Foundation-0/combinatorial-design-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **combinatorial block designs (BIBDs / Steiner systems), non-power-of-2 Hadamard & conference matrices, strongly regular graphs (SRGs), and finite projective planes (including Bruck–Ryser–Chowla obstructions)**:
1. **Exact-$\mathbb{Z}$ Non-Power-of-2 Hadamard & Conference Matrix Certificates:**
   - Certify exact Hadamard orthogonality $H^\top H = n I$ ($H_{ij} \in \{-1, +1\}$) for both Sylvester orders ($n = 4, 8, 16$) AND **non-power-of-2 Paley Type I & Type II orders** ($n = 12, 20, 24, 28, 36$ — crucial for non-power-of-2 structured orthogonal transforms!), plus symmetric/skew conference matrices $C^\top C = (n-1)I$ ($n = 6, 10, 14, 18$).
   - Certify exact **Hadamard maximal-determinant bound** $|\det(H)| = n^{n/2}$ via exact Bareiss integer determinant (and contrast against `binary64` determinant overflow/precision loss at $n=28, 36$!) and exact **4-divisibility obstruction** (certifying why no Hadamard matrix exists at $n = 6$ or $n = 10$ via row-agreement parity proof!).
2. **Exact-$\mathbb{Z}$ BIBDs, Steiner Systems & Finite Projective Planes (with Bruck–Ryser–Chowla Obstruction):**
   - Certify exact incidence matrix identity $N N^\top = (r - \lambda) I_v + \lambda J_v$ and Fisher's inequality ($b \ge v$) for:
     - Fano plane $PG(2,2)$ = $S(2,3,7)$, affine plane $AG(2,3)$ = $S(2,3,9)$, projective planes $PG(2,3)$ ($13$ pts), $PG(2,4)$ ($21$ pts), $PG(2,5)$ ($31$ pts),
     - Biplanes and Steiner quadruple system $S(3,4,8)$ (verifying exact 3-design constant $\lambda_3 = 1$ across all $\binom{8}{3}=56$ triples!),
     - **Bruck–Ryser–Chowla non-existence certificates** for projective planes of order $n = 6$ and $n = 14$ ($n \equiv 1, 2 \pmod 4$ with squarefree part having a prime factor $p \equiv 3 \pmod 4$, certifying via exact quadratic-residue / mod-$p$ obstruction that $x^2 + y^2 \neq n z^2$ has no nontrivial integer solution!).
3. **Exact-$\mathbb{Z}$ Strongly Regular Graphs (SRGs) & Isospectral Non-Isomorphism Certificates:**
   - Certify exact SRG matrix equations $A^2 = (k - \mu) I + (\lambda - \mu) A + \mu J$ and exact integrality of eigenvalue multiplicities (Krein / rationality conditions!) for Petersen $(10,3,0,1)$, Paley-13 $(13,6,2,3)$, Clebsch $(16,5,0,2)$, and the famous **isospectral non-isomorphic pair: Shrikhande graph vs $4\times 4$ Rook graph (both `SRG(16,6,2,2)`!)**, certifying identical spectrum `{6^1, 2^6, (-2)^9}` yet strictly distinct local neighborhood graphs (every vertex neighborhood in Shrikhande is $C_6$ [1 cycle of length 6], while in Rook it is $K_3 \sqcup K_3$ [two disjoint triangles]!).
   - Include exact Krein-condition / non-integral-multiplicity SRG feasibility obstruction witnesses (parameters passing $k(k-\lambda-1) = \mu(v-k-1)$ yet failing eigenvalue multiplicity integrality!).
4. **Bit-Exact C11/SIMD Hadamard Transform & Incidence-Gram Verifier Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact `int64` Hadamard/conference Gram checker ($H^\top H = n I$), Paley-12 / Paley-20 / Paley-24 structured integer matrix-vector transform, and SRG adjacency-square verifier in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int` oracle, and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (non-orthogonal Hadamard forgery, Fisher-violating design, Bruck–Ryser–Chowla $n=6,14$ obstructions, Krein/integrality-failing SRG parameter triple, fake isomorphism claim between Shrikhande & Rook).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Paley-Hadamard/BRC/Shrikhande-vs-Rook/Steiner highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6F_COMBINATORIAL_DESIGN_CERTS_DEC11.md`
