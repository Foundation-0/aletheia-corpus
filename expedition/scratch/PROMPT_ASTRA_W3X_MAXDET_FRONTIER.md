# Wave 3X — Unified Maximal `{-1, +1}` Determinant Frontier (`n ≡ 2, 3 mod 4`: Exact Gram/Hasse–Minkowski Obstructions & C11 Record Certifier)

You are an autonomous frontier mathematician and exact-algorithms engineer (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Context
Today we formally proved the Barba unique-completion theorem (`n ≡ 1 mod 4`, `401 []` Lean theorems in `[REDACTED_SECRET:unix_home_path]/Projects/astra-m1-stepanov`, read-only) and peeled it via `SOP-27` into the Hadamard-power family $M(2 h^d) = 2 h^d$ and the $n = 2^t p^a$ Barba criterion (`[REDACTED_SECRET:unix_home_path]/Projects/astra-w3n-why-bedrock`, read-only).

Now push into the **next harder frontier of Hadamard's Maximal Determinant Problem (`Foundation-0/math0` & `Foundation-0/ground0`)**:
- For $n \equiv 2 \pmod 4$, the Ehlich–Wojtas upper bound $E_2(n) = 2(n-1)(n-2)^{(n-2)/2}$ requires $2n - 2 = a^2 + b^2$ (equivalently $n - 1$ is a sum of two squares, i.e., every prime $p \equiv 3 \pmod 4$ divides $n-1$ to an even power!). When $n - 1$ is **NOT** a sum of two squares ($n = 22, 34, 58, \dots$), Ehlich–Wojtas is STRICTLY unattainable — the true maximum $D(n)$ sits below $E_2(n)$ due to exact **Gram-matrix / quadratic-form / Hasse–Minkowski / congruence-mod-4 obstructions**!
- For $n \equiv 3 \pmod 4$ ($n = 15, 19, 23, 27, \dots$), Ehlich's block-Gram upper bound $E_3(n)$ (balanced blocks of sizes $r_1, \dots, r_s$ with off-block inner product $-1$ and within-block inner product $+3$) has subtle parity, $B$-matrix, and Hasse–Minkowski obstructions where exact optimality is STILL open for small orders like $n = 23$ and $n = 27$ (while $n = 15, 19, 22$ have celebrated exact or tightly bracketed bounds — NEVER claim novelty from memory; verify every historical benchmark honestly and tag `N0`/`N1`/`N2` strictly per Law 4!).

## Mission
Build a standalone, clean local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3x-maxdet-frontier` (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, peak RSS `<300 MiB`, ZERO pushes/PRs, ZERO Lean/Lake builds):

1. **Part 1 — Exact Integer/Rational Gram-Matrix & Hasse–Minkowski Obstruction Engine (`Python int/Fraction`):**
   - Formulate the EXACT admissible Gram-matrix class for $\{-1, +1\}$ matrices of order $n$: $G = X^\top X \in \mathbb{Z}^{n \times n}$, symmetric positive-definite, $G_{ii} = n$, $G_{ij} \equiv n \pmod 2$ (and after normalizing row/column signs, exact mod-4 / Eulerian / `B`-matrix parity constraints $G_{ij} \equiv n \pmod 4$ in even-weight blocks!).
   - Derive and prove in exact integer arithmetic (verified by independent zero-shared-code exact Bareiss / Schur-complement `int`/`Fraction` oracles):
     - **(a) Exact Block-Gram Determinant Spectra & Tightened Upper Bounds for $n \equiv 2 \pmod 4$ Non-Sum-of-Two-Squares Orders ($n = 22, 34, 58$):**
       - Prove exact determinant factorization for general $(p, q)$-split and $(r_1, \dots, r_s)$-block matrices with off-block $\pm 2$ / $0$ patterns!
       - Apply exact **Hasse–Minkowski / Hilbert-symbol $(a, b)_p$** local obstructions (rational congruence $G \cong_{\mathbb{Q}} I_n \iff \det(G) = \square$ AND Hasse invariant $S_p(G) = +1$ for ALL primes $p \mid 2 \det(G)$!) to enumerate AND certify which candidate block-Gram matrices with $\det G$ near $E_2(n)$ are **strictly impossible over $\mathbb{Q}$** (hence over $\mathbb{Z}$ / $\{-1, +1\}$)!
       - Explicitly isolate the sharpest exact algebraic upper bound certified by the Gram + Hasse–Minkowski + determinant-divisibility ($2^{n-1} \mid \det X$!) sieve for $n = 22$ and $n = 34$ (and compare transparently against known bounds from Ehlich, Wojtas, Chadjipantelis–Kounias, Orrick, Brent–Osborn!).
     - **(b) Exact Ehlich $n \equiv 3 \pmod 4$ Block-Gram & Hasse–Minkowski Sieve ($n = 11, 15, 19, 23, 27$):**
       - Enumerate all candidate Ehlich-type block partitions & low-rank perturbations of the Ehlich optimum for $n = 15, 19, 23, 27$!
       - Certify which near-Ehlich Gram candidates are killed by exact **squareness of $\det G$**, **$2^{n-1} \mid \sqrt{\det G}$**, **exact Hasse–Minkowski Hilbert symbols**, and **exact binary/ternary weight parity**!
       - Check whether a **new sharper exact obstruction** (ruling out a previously un-eliminated candidate Gram spectrum at $n = 23$ or $n = 27$ or $n = 34$!) is provable constructively!

2. **Part 2 — High-Speed Standalone C11 Exact Determinant & Structured Construction Engine (`gcc -O3 -march=native -Wall -Wextra -Werror`, `ASan/UBSan` clean):**
   - Implement exact big-integer / `__int128` + modular CRT Bareiss determinant certification in C11 (zero floating-point determinant trust — exact integer certificate for every constructed $\{-1, +1\}$ matrix!).
   - Run targeted structured algebraic constructions (2-circulant / bordered-circulant / Goethals–Seidel / Legendre-pair / `D`-optimal + local 1-flip/2-flip/row-swap Sherman–Morrison rank-1 exact determinant ascent!) on **$n = 15, 19, 22, 23, 27, 34$**:
     - Reproduce exact optimal witnesses for $n = 15, 19$ (and $n = 22$ known max `2^{21} * ...`!) as sanity controls (`100%` exact integer determinant verification!).
     - Hunt aggressively for high-determinant exact $\{-1, +1\}$ witnesses at **$n = 22, 23, 27, 34$** (recording every verified matrix & exact factored $\det(X) / 2^{n-1}$ ratio cleanly, honestly reporting whether we match or beat known records vs fall short — ZERO hype, Law 4!).

3. **Part 3 — `SOP-27` Recursive "Why?" Peeling Across ALL Four Residues $n \bmod 4 \in \{0, 1, 2, 3\}$:**
   - Unify **Hadamard ($n \equiv 0$)**, **Barba ($n \equiv 1$, Moonshot 1 + Wave 3N)**, **Ehlich–Wojtas ($n \equiv 2$)**, and **Ehlich ($n \equiv 3$)** into ONE exact operator hierarchy:
     - Peel Layer 1 → Bedrock: *Why do the 4 residue classes mod 4 have completely different arithmetic obstructions (all-orthogonal vs $2n-1 = \square$ vs $n-1 = a^2 + b^2$ vs $s$-block Ehlich + Hasse–Minkowski)?* Trace it down to the exact **2-adic Gram congruence $X^\top X \equiv n J_n \pmod 4$** and **Witt/Hasse–Minkowski local-global invariant** on the quadratic lattice $\mathbb{Z}^n$, stating the exact falsifiable Law-4 theorem and exact bedrock halt (no metaphysics!).

4. **Independent R5 Adversarial Verification (`>=50` Mutants, `3×` Isolated Determinism, `SHA256SUMS`):**
   - Independent zero-shared-code Python (`int`/`Fraction`) AND standalone C11 verifiers checking every claimed Hasse–Minkowski obstruction certificate, Hilbert symbol, block-Gram determinant formula, and every constructed $\{-1, +1\}$ matrix!
   - `>=50` distinct R5 structural/arithmetic/parity/Hilbert-symbol mutants rejected `100%` by BOTH Python and C11 across `-I -B`, `-I -O -B`, and `-I -B -W error` (zero bare `assert`s!), `ASan/UBSan` clean, `3×` byte-identical stdout, and `sha256sum -c SHA256SUMS` PASS.

## Clean Public Hygiene
- Do NOT push to GitHub or touch other repos.
- ZERO internal IDs (`Wave 3*`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in tracked repo files, ZERO model/vendor names, ZERO secrets.
- Write a concise (`<=30`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3X_MAXDET_FRONTIER_DEC11.md` with repo path, commit SHA, exact table of certified upper bounds / Hasse–Minkowski killed Gram candidates / exact constructed $\det(X)/2^{n-1}$ witnesses for $n \in \{15, 19, 22, 23, 27, 34\}$, honest `N0`/`N1`/`N2` grading, `SOP-27` unified mod-4 bedrock summary, mutant counts (Python + C11), peak RSS, and `SHA256SUMS` digest.
