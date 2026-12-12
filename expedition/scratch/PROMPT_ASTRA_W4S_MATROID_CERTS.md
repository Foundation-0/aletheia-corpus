# Wave 4S — NEW PARALLEL RESEARCH REPO: `Foundation-0/matroid-certs` (Exact-Q/Fq Matroid Representability, Excluded-Minor, Vamos Non-Representability, Laman Rigidity & Tutte-Polynomial Certifier)

You are an autonomous frontier combinatorics, matroid-theory & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4s-matroid-certs` (target new public repo: `Foundation-0/matroid-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified Python (`fractions.Fraction` / `int` / exact $\mathbb{F}_p$) + standalone C11 (`__int128`) matroid-theory certification engine connecting graphic, coding, and rigidity matroids:

1. **Exact Matroid Basis-Exchange Axioms, Duals, Minors & Representability Certifier:**
   - Certify exact basis-exchange axioms, circuit elimination, rank-function submodularity ($r(A)+r(B) \ge r(A\cup B)+r(A\cap B)$), dual matroid $M^*$, and contraction/deletion minors $M / C \setminus D$.
   - Certify exact matrix representations over $\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7, \mathbb{Q}$ (exact column-rank match on EVERY subset of elements!) across canonical matroids: uniform $U_{2,4}, U_{2,5}, U_{3,5}$, Fano $F_7$, non-Fano $F_7^-$, duals $F_7^*, (F_7^-)^*$, Pappus, non-Pappus, $M(K_4), M(K_5), M^*(K_{3,3})$, and exact **total-unimodularity (TU) Camion signing** proving $M(K_4), M(K_5), R_{10}$ are regular (all subdeterminants $\in \{-1, 0, +1\}$ certified exactly!).
2. **Constructive Excluded-Minor & Non-Representability Obstructions:**
   - Certify exact **forbidden-minor witnesses**: $U_{2,4}$ inside $M$ refuting $\mathbb{F}_2$-representability; $F_7$ (representable iff $\operatorname{char}\mathbb{F}=2$) vs $F_7^-$ (representable iff $\operatorname{char}\mathbb{F} \ne 2$), hence $F_7 \oplus F_7^-$ is **representable over NO field**!
   - Certify the **Vámos matroid $V_8$** (`8` elements, rank `4`, `65` bases, `5` circuit-hyperplanes) violating the **Ingleton inequality** $r(A)+r(B)+r(A\cup B\cup C)+r(A\cup B\cup D)+r(C\cup D) \le r(A\cup B)+r(A\cup C)+r(A\cup D)+r(B\cup C)+r(B\cup D)$ (`16 > 15`!), giving a 1-line exact integer proof that $V_8$ is **linearly non-representable over EVERY field**!
   - Certify the **non-Pappus matroid** failing Pappus's theorem (non-representable over any commutative field!).
3. **Exact Laman 2D Rigidity Matroid vs 3D Double-Banana Failure & Tutte Polynomial Multi-Domain Specializations:**
   - Certify exact 2D Laman sparsity ($|E| = 2|V|-3$, $|E(H)| \le 2|V(H)|-3$ for all $|V(H)|\ge 2$) matching exact generic rigidity-matrix rank over $\mathbb{Q}$ for $K_3, K_4, K_{3,3}$, Desargues/prism graphs, AND exhibit the **3D Double-Banana** (`8` vertices, `18` edges = $3|V|-6$, passing every Maxwell `3|V(H)|-6` subgraph count yet having exact generic 3D rigidity-matrix rank `17 < 18` — proving Maxwell counting is strictly insufficient in 3D!).
   - Certify exact **Tutte polynomial $T_M(x,y) \in \mathbb{Z}_{\ge 0}[x,y]$** via deletion-contraction AND independent Cori–Las Vergnas internal/external basis-activity enumeration (two zero-shared-code algorithms!), certifying exact specializations: spanning trees $T(1,1)$, acyclic orientations $T(2,0)$, chromatic polynomial $P_G(k)$, nowhere-zero flow polynomial, and the exact Tait-graph specialization to the alternating-knot Jones polynomial (trefoil $K_3$ / figure-eight)!
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/matroid_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying EVERY matroid rank/submodularity axiom, $\mathbb{F}_p/\mathbb{Q}$ representation, TU Camion $\{-1,0,1\}$ subdeterminants, Fano/non-Fano/Vámos Ingleton violation (`16 > 15`), 2D Laman + 3D Double-Banana exact rank defect (`17 < 18`), and Tutte polynomial deletion-contraction vs basis-activity parity!
   - `WHY_ANALYSIS.md`: peel WHY abstract independence (Steinitz exchange + submodular rank) unifies linear codes, graph spectra, knot invariants, and structural rigidity, AND WHY linear representability hits algebraic obstructions (characteristic conflicts $F_7 \oplus F_7^-$, Desargues/Pappus commutativity, Ingleton subspace-intersection laws on $V_8$, 3D hinge-flexing in Double-Banana), stopping cleanly at formal bedrock (submodular polymatroid axioms, Rota's conjecture / Seymour's decomposition, algebraic vs linear matroid separation). Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package + CLI passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4S_MATROID_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified representability/TU/Vámos/Double-Banana/Tutte results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
