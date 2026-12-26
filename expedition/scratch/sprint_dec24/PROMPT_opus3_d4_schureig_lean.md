# Task: Pure-Algebra & Lean 4 Formalization — $D_4$ Dihedral Orbit-Quotient Exact Spectral Decomposition ($8 \times 8$ Grid) & Arbitrary-Dimension Woodbury–Schur / Quotient-LP Certificates

**Scope:** Pure group representation theory, linear algebra, convex optimization, and Lean 4 formal verification (`--scope pure-lean`). Zero non-math code or GPU use.

## Mathematical Objectives
Build a self-contained, zero-`sorry`, zero-custom-axiom Lean 4 formalization + exact rational (`fractions.Fraction`) Python verification oracle (`3x -I` R4 clean, `0` bare `assert`s, `PYCACHE=0`) + concise `PROOFS.md` & `README.md` under:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_d4_schureig_lean/`
(cleanly structured for `Foundation-0/math0/studies/d4-orbit-quotient-and-schur-bounds/`!).

### Theorem Family 1 — Exact $D_4$ Dihedral Action & 10-Orbit Partition of the $8 \times 8$ Grid
Consider the dihedral group $D_4$ of order $8$ acting by reflections and $90^\circ$ rotations on the $8 \times 8$ square grid $\Omega = \{0,\dots,7\}^2$ (`64` cells):
1. **Exact Action & Orbit Decomposition (Lean 4):** Formalize the $D_4$ group action on `Fin 8 × Fin 8` and prove in Lean 4:
   - The orbit quotient $\Omega / D_4$ has **exact cardinality `10`** (`4` diagonal orbits of size `4` and `6` off-diagonal orbits of size `8`: $4 \times 4 + 6 \times 8 = 64$).
   - Prove exact Burnside orbit count: $\frac{1}{8}\sum_{g \in D_4} |\mathrm{Fix}(g)| = \frac{1}{8}(64 + 0 + 0 + 0 + 0 + 0 + 8 + 8) = 10$ (verify exact fixed-point counts for all 8 group elements in Lean 4!).
2. **Exact $D_4$-Equivariant Linear Operator Compression (Schur's Lemma / Reynolds Projector, Lean 4):**
   - Formalize the Reynolds averaging projector $P_{\mathrm{inv}} = \frac{1}{8}\sum_{g \in D_4} \rho(g)$ and the exact isometry $Q: \mathbb{R}^{10} \to \mathbb{R}^{64}$ (or exact rational $Q^\top Q = \mathrm{diag}(4,4,4,4,8,8,8,8,8,8)$).
   - Prove that ANY $D_4$-equivariant linear map $M \in \mathbb{R}^{64 \times 64}$ ($M \rho(g) = \rho(g) M$ for all $g \in D_4$) restricts exactly to a $10 \times 10$ operator on the invariant subspace $V_{\mathrm{inv}} \cong \mathbb{R}^{10}$ (a **`6.4x` dimension / `40.96x` entry compression** with ZERO approximation error!).
   - Formalize the **exact 5 irreducible characters of $D_4$** ($A_1, A_2, B_1, B_2$ of degree 1; $E$ of degree 2) and prove the exact character orthogonality relations and multiplicity decomposition of $\mathbb{C}^{64}$:
     $$\mathbb{C}^{64} \cong 10\,A_1 \oplus 6\,A_2 \oplus 6\,B_1 \oplus 10\,B_2 \oplus 16\,E \quad (10 + 6 + 6 + 10 + 2\cdot 16 = 64)$$
     proving that EVERY $D_4$-equivariant $64 \times 64$ symmetric matrix block-diagonalizes cleanly into blocks of max size **`16`** (`10×10`, `6×6`, `6×6`, `10×10`, and two identical `16×16` copies) — cutting dense SVD/eigensolve complexity by **`>20x`** with ZERO error!

### Theorem Family 2 — Exact Arbitrary-Dimension Woodbury–Schur Product Rule & Quotient-LP Extremal Bridge
Inspect our existing verified theorems in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/quotient-lp-bounds` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` (read-only) to build cleanly on top WITHOUT duplicating existing proofs:
1. **Exact Schur-Complement Block-Reduction for Equivariant Quadratic Forms (Lean 4):**
   Prove that if a positive-definite block matrix $M = \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}$ commutes with a group action preserving the block split, then its Schur complement $S = D - B^\top A^{-1} B$ is ALSO group-equivariant, AND its determinant factors cleanly across the irreducible isotypic blocks: $\det(M) = \det(A)\det(S) = \prod_{\chi} \det(A_\chi)^{d_\chi} \det(S_\chi)^{d_\chi}$.
2. **Exact Quotient-LP Optimality Preservation Theorem (Lean 4):**
   Prove that for ANY group $G$ acting linearly on a convex polyhedron $\mathcal{P} = \{x \in \mathbb{R}^n : A x \le b\}$ with $G$-invariant objective $c^\top (\rho(g) x) = c^\top x$ and $G$-invariant feasible set ($\rho(g) \mathcal{P} = \mathcal{P}$), the Reynolds average $\bar{x} = \frac{1}{|G|} \sum_{g \in G} \rho(g) x$ is ALWAYS feasible ($\bar{x} \in \mathcal{P}$) with IDENTICAL objective value ($c^\top \bar{x} = c^\top x$) — certifying that the exact LP optimum is achieved on the low-dimensional orbit quotient $\mathcal{P} \cap V_{\mathrm{inv}}$ (e.g. `64 -> 10` variables on the $8 \times 8$ board!).
3. **Exact Rational Python Verification Oracle (`verify_d4_schureig.py`):**
   Using `fractions.Fraction` (zero floating-point drift!) verify the exact $D_4$ 10-orbit decomposition, all 5 character projectors (`P_{A1} + P_{A2} + P_{B1} + P_{B2} + P_E = I_{64}`, pairwise $P_i P_j = 0$, exact ranks `[10, 6, 6, 10, 32]`), exact block-diagonalization of a non-trivial random rational $D_4$-equivariant $64 \times 64$ SPD matrix, exact Schur complement equivariance & determinant product factorization across the 5 isotypic blocks, and exact LP quotient reduction! Must pass `3x -I` R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) with `0` bare `assert`s!

## Verification & Receipt
- Compile all Lean 4 files using the exact Lean 4 toolchain from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`, verify **ZERO `sorry` / `sorryAx`** and `#print axioms` showing ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` `OK`.
- Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_D4_SCHUREIG_LEAN_RECEIPT.md` with exact theorem list, axiom printouts, rational oracle results, and SHA-256s.
