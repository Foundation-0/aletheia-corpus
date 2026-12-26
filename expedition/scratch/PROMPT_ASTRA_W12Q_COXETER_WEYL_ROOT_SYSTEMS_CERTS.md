# Build & Self-Publish `Foundation-0/coxeter-weyl-root-systems-certs` (Exact Crystallographic Root Systems A_n-E_8, Cartan Determinants, Weyl Reflection Groups, Coxeter Numbers, Non-Crystallographic Angle Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/coxeter-weyl-root-systems-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/coxeter-weyl-root-systems-certs`.

## Mathematical & Lie-Theory Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` lattice-algebra certificates and classification obstructions for **Crystallographic Root Systems ($\Phi$), Cartan Matrices, Weyl Reflection Groups ($W$), Coxeter Numbers, and the $E_8$ Exceptional Root System**:
1. **Exact Explicit Construction of ALL Classical ($A_1..A_5, B_2..B_4, C_2..C_4, D_4$) & Exceptional ($G_2, F_4, E_6, E_7, E_8$) Root Systems & Cartan Matrices:**
   - Construct exact integer/half-integer root vectors $\Phi$ directly in ambient Euclidean space (using scaled integer coordinates $2\Phi \subset \mathbb{Z}^d$ so ALL inner products and reflections are **100% EXACT integer arithmetic!**):
     - Certify **exact root counts $|\Phi|$**:
       - $A_n$: $n(n+1)$ (`2, 6, 12, 20, 30` for $n=1..5$),
       - $B_n, C_n$: $2 n^2$ (`8, 18, 32` for $n=2..4$),
       - $D_4$: `24` (triality symmetric!),
       - $G_2$: `12` (`6` short + `6` long, squared-length ratio `3`),
       - $F_4$: `48` (`24` short + `24` long, squared-length ratio `2`),
       - $E_6$: `72`, $E_7$: `126`, **$E_8$: `240`** (`112` integer $D_8$ roots + `128` even-parity half-integer spinor roots = `240`!! — ALL roots equal norm squared `2`!).
     - Certify ALL FOUR crystallographic root-system axioms **exhaustively over every ordered pair $(\alpha, \beta) \in \Phi \times \Phi$** (`240 \times 240 = 57,600` pairs in $E_8$!!):
       1. $\Phi \cap \mathbb{Q}\alpha = \{\pm \alpha\}$ (reduced!);
       2. **Crystallographic integrality:** $\langle \beta, \alpha^\vee \rangle = \frac{2(\beta \cdot \alpha)}{\alpha \cdot \alpha} \in \mathbb{Z}$ for ALL $\alpha, \beta \in \Phi$;
       3. **Reflection closure:** $s_\alpha(\beta) = \beta - \langle \beta, \alpha^\vee \rangle \alpha \in \Phi$ for ALL $\alpha, \beta \in \Phi$;
       4. **Exact Cartan matrix $A_{ij} = \langle \alpha_i, \alpha_j^\vee \rangle$** (`A_{ii} = 2`, off-diag $\le 0$, $A_{ij} = 0 \iff A_{ji} = 0$, symmetrizable positive definite!).
2. **Exact Cartan Determinants, Coxeter Numbers ($h$), Fundamental Degrees & Weyl Group Order Identities:**
   - Compute exact Cartan matrix determinants independently via exact rational Gaussian elimination / Bareiss integer determinant (`0` residual!):
     - $\det A(A_n) = n + 1$, $\det A(B_n) = \det A(C_n) = 2$, $\det A(D_n) = 4$, $\det A(G_2) = 1$, $\det A(F_4) = 1$, $\det A(E_6) = 3$, $\det A(E_7) = 2$, **$\det A(E_8) = 1$ (unimodular even lattice!!)**!
   - Certify the **exact Coxeter element $c = s_1 s_2 \cdots s_r$ order = Coxeter number $h$** AND the **exact root-count identity $|\Phi| = r \cdot h$** across ALL simply-laced & non-simply-laced root systems:
     - $A_n$: $h = n + 1$ (`|\Phi| = n(n+1)`), $D_4$: $h = 6$ (`24 = 4 \cdot 6`), $G_2$: $h = 6$ (`12 = 2 \cdot 6`), $F_4$: $h = 12$ (`48 = 4 \cdot 12`), $E_6$: $h = 12$ (`72 = 6 \cdot 12`), $E_7$: $h = 18$ (`126 = 7 \cdot 18`), **$E_8$: $h = 30$ (`240 = 8 \cdot 30`)**!!
     - Verify by direct exact integer matrix powering that $c^h = I$ AND $c^k \neq I$ for ALL $1 \le k < h$, AND verify that the **longest Weyl element** $w_0$ maps every simple root to a negative root ($w_0(\Phi^+) = \Phi^-$) with exact Coxeter length $\ell(w_0) = |\Phi^+| = |\Phi|/2$!
   - Certify **exact Weyl-group orders** $|W(A_n)| = (n+1)!$, $|W(B_n)| = 2^n n!$, $|W(D_4)| = 192$, $|W(G_2)| = 12$, $|W(F_4)| = 1152$ by direct BFS Cayley-graph enumeration of group elements for all finite groups up to `|W| <= 1152`, matching $\prod_{i=1}^r d_i$ (`0` discrepancies!)!
3. **Exact Crystallographic Angle Obstruction ($4 \cos^2 \theta \in \{0, 1, 2, 3\}$), Affine/Indefinite Dynkin Obstructions ($\tilde{E}_8, E_9$) & Non-Crystallographic $H_3/I_2(5)$ Obstruction:**
   - **Crystallographic Restriction Obstruction:** Prove constructively from Cauchy–Schwarz on non-proportional roots $\alpha, \beta$ that $A_{ij} A_{ji} = 4 \cos^2 \theta \in \mathbb{Z}_{\ge 0}$ and $4 \cos^2 \theta < 4$, forcing **EXACTLY FOUR** allowed acute/obtuse angles ($90^\circ, 60^\circ/120^\circ, 45^\circ/135^\circ, 30^\circ/150^\circ$, i.e. $A_{ij}A_{ji} \in \{0, 1, 2, 3\}$) and length-squared ratios $\in \{1, 2, 3\}$!
   - **Affine $\tilde{E}_8$ Zero-Determinant & Hyperbolic $E_{10}$ Negative-Determinant Obstructions:** Construct the `9 × 9` extended Cartan matrix $\tilde{E}_8$ (`\det = 0`, exact null vector `(1, 2, 3, 4, 5, 6, 4, 2, 3)` with marks summing to $h = 30$!!) and `10 × 10` hyperbolic $E_{10}$ (`\det = -1 < 0`, indefinite Lorentzian signature `(9, 1)`!), proving constructively why the finite $E$-series terminates strictly at $E_8$!
   - **Non-Crystallographic $I_2(5)$ Pentagonal Symmetry Obstruction:** Prove that a $72^\circ$ / $36^\circ$ dihedral reflection pair has $4 \cos^2(\pi/5) = \frac{3 + \sqrt{5}}{2} \notin \mathbb{Z}$, violating crystallographic integrality (cannot generate a finite-rank $\mathbb{Z}$-lattice — explaining why 5-fold crystal symmetry is impossible in 2D/3D!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched **$E_8$ `240 × 240 = 57,600` pairwise crystallographic inner-product & reflection-closure verification** (`(alpha · beta) ∈ {-4, -2, 0, 2, 4}` in scaled `2Φ` coords, exact reflection lookup in `E_8`!) (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Cartan-product crystallographic bound $0 \le A_{ij} A_{ji} \le 3$ and Weyl Coxeter-orbit periodicity $c^h v == v$ checks (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/coxeter-weyl-root-systems-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/coxeter-weyl-root-systems-certs` (`gh repo create Foundation-0/coxeter-weyl-root-systems-certs --public --description "Exact integer crystallographic root systems A_n through E_8, Cartan determinants, Coxeter orders, Weyl groups, E_9/E_10 and I_2(5) obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12Q_COXETER_WEYL_ROOT_SYSTEMS_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
