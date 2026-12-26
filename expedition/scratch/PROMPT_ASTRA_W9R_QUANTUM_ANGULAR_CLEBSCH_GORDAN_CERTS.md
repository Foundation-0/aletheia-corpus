# Build & Self-Publish `aska-physical/quantum-angular-clebsch-gordan-certs` (Exact $SU(2)$ Ladder Algebra, Racah Squared Clebsch–Gordan Orthogonality, Triangle & Parity Selection Obstructions, Wigner $6j$ Pentagon Identity & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/quantum-angular-clebsch-gordan-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/quantum-angular-clebsch-gordan-certs`.

## Mathematical & Quantum-Mechanics Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and selection-rule obstructions for **$SU(2)$ quantum angular momentum coupling, Clebsch–Gordan coefficients, and Wigner $3j$/$6j$ recoupling invariants** (using exact doubled spin integers $2j \in \mathbb{Z}_{\ge 0}, 2m \in \mathbb{Z}$ and exact signed-square representation $(\operatorname{sgn}(C), C^2) \in \{-1, 0, +1\} \times \mathbb{Q}_{\ge 0}$ so EVERY Clebsch–Gordan & Wigner-$6j$ identity is verified **100% algebraically in exact $\mathbb{Q}$ without a single floating-point square root!**):
1. **Exact $SU(2)$ Commutation & Ladder Algebra + Racah Clebsch–Gordan Orthogonality Certificates:**
   - For integer and half-integer spin pairs $(j_1, j_2)$ with $2j_1, 2j_2 \in \{1, 2, 3, 4, 5, 6\}$:
     - Certify exact **Casimir & ladder algebra** on the $(2j_1+1)(2j_2+1)$-dimensional uncoupled basis: prove exact squared ladder identities $[J_+, J_-] = 2 J_z$, $J^2 = J_- J_+ + J_z^2 + J_z$, and exact total-spin eigenvalue $J^2 |J, M\rangle = J(J+1)|J, M\rangle$ via exact rational matrix action (squared entries / common radical tracking)!
     - Certify the **Racah closed-form Clebsch–Gordan formula** against an independent **zero-shared-code recursive $J_-$-lowering + Condon–Shortley sign-phase oracle** across EVERY allowed $(j_1, m_1; j_2, m_2 | J, M)$:
       - Exact **row & column unitarity / orthogonality**:
         $$\sum_{m_1 + m_2 = M} \langle j_1 m_1; j_2 m_2 | J M\rangle^2 = 1, \qquad \sum_{J = |j_1 - j_2|}^{j_1 + j_2} \langle j_1 m_1; j_2 m_2 | J M\rangle^2 = 1$$
         plus exact off-diagonal orthogonality $\sum C_{J,m} C_{J',m} = 0$ (`0` rational residual!)!
       - Exact **dimension sum rule**: $\sum_{J = |j_1 - j_2|}^{j_1 + j_2} (2J + 1) = (2j_1 + 1)(2j_2 + 1)$ (`0` residual!).
2. **Exact Selection-Rule Obstructions, Accidental Parity Zeros & Wigner $3j$ Symmetry Certificates:**
   - Certify the exact algebraic **selection-rule vanishing obstructions**:
     - Triangle obstruction ($J < |j_1 - j_2|$ or $J > j_1 + j_2$), magnetic projection obstruction ($m_1 + m_2 \neq M$), and parity obstruction ($j_1 + j_2 + J \notin \mathbb{Z}$), proving exact vanishing!
     - Certify **exact parity-symmetry vanishing** for $m_1 = m_2 = M = 0$: whenever $j_1 + j_2 + J$ is **odd** (e.g., $\langle 1, 0; 1, 0 | 1, 0 \rangle = 0$, $\langle 2, 0; 1, 0 | 2, 0 \rangle = 0$), prove constructively via Wigner $3j$ reflection symmetry $(-1)^{j_1 + j_2 + J} = -1$ that the coupling vanishes identically!
     - Exhibit explicit **non-trivial accidental (Regge-symmetry) zeros** where triangle, projection, and parity rules are ALL satisfied YET the Racah alternating sum cancels identically to `0` (e.g., $\langle 3, 0; 2, 1 | 3, 1 \rangle$ / $\langle 2, 1; 2, -1 | 3, 0 \rangle$ / $\langle 5/2, 1/2; 2, 0 | 5/2, 1/2 \rangle$ — verify exact zero in $\mathbb{Q}$ via Racah sum cancellation!).
3. **Exact Wigner $6j$ Recoupling Orthogonality, Biedenharn–Elliott Pentagon Identity & Binary32 Racah Cancellation Drift:**
   - Certify exact rational **Wigner $6j$ symbols** $\{j_1, j_2, j_{12}; j_3, J, j_{23}\}$ via Racah's exact factorial sum against direct CG-contraction (`0` residual!), proving:
     - Exact **$6j$ unitarity / orthogonality**: $\sum_{j_{12}} (2j_{12}+1)(2j_{23}+1) \left\{\begin{smallmatrix}j_1 & j_2 & j_{12}\\ j_3 & J & j_{23}\end{smallmatrix}\right\}\left\{\begin{smallmatrix}j_1 & j_2 & j_{12}\\ j_3 & J & j'_{23}\end{smallmatrix}\right\} = \delta_{j_{23}, j'_{23}}$!
     - Exact **Biedenharn–Elliott (Mac Lane) Pentagon Identity** across admissible 9-spin tuples (`0` exact rational residual — the algebraic coherence axiom of monoidal tensor categories!).
   - Exhibit explicit **binary32 / binary64 high-$j$ Racah alternating-factorial cancellation witnesses** ($j = 20 \dots 40$) where alternating sums of huge factorials lose catastrophic digits (producing $|C|^2 > 1$ or non-zero accidental zeros!) while exact arbitrary-precision integers maintain `0` error!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched triangle/parity/projection selection-rule classifier and squared-CG normalization ($\sum_m N_m = D$) verifier (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched orthogonal row-pair inner product and Wigner-$6j$ orthogonality check (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/quantum-angular-clebsch-gordan-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/quantum-angular-clebsch-gordan-certs` (`gh repo create aska-physical/quantum-angular-clebsch-gordan-certs --public --description "Exact rational SU(2) Clebsch-Gordan, selection-rule and accidental-zero obstructions, Wigner 6j Biedenharn-Elliott pentagon, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9R_QUANTUM_ANGULAR_CLEBSCH_GORDAN_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
