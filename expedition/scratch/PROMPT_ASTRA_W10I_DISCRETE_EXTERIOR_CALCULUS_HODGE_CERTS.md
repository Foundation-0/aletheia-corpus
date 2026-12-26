# Build & Self-Publish `Foundation-0/discrete-exterior-calculus-hodge-certs` (Exact Simplicial Boundary/Coboundary $d^2=0$, Discrete Hodge–Helmholtz Orthogonal Decomposition, Harmonic Cohomology & Curl-Free Non-Exact Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/discrete-exterior-calculus-hodge-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/discrete-exterior-calculus-hodge-certs`.

## Mathematical & Discrete-Differential-Geometry Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and topological obstructions for **Discrete Exterior Calculus (DEC), Combinatorial Hodge Theory, and Simplicial Hodge–Helmholtz Decomposition**:
1. **Exact Chain/Cochain Complex ($d_1 d_0 = 0$), Discrete Stokes' Theorem & Euler-Poincaré Certificates:**
   - Construct explicit oriented finite simplicial 2-complexes $K = (V, E, F)$ across diverse topologies:
     - Contractible meshes (tetrahedron solid/triangulated disk, $\beta = (1, 0, 0)$),
     - Sphere $S^2$ (octahedron & icosahedron boundary, $\beta = (1, 0, 1)$),
     - Annulus / punctured disk & cycle graphs ($\beta = (1, 1, 0)$),
     - Discrete Torus $T^2$ ($\beta = (1, 2, 1)$),
     - Double-punctured disk / figure-eight mesh ($\beta = (1, 2, 0)$),
     - Real projective plane $\mathbb{R}P^2$ (6-vertex minimal triangulation, $\beta = (1, 0, 0)$ over $\mathbb{Q}$ vs $H_1(\mathbb{R}P^2; \mathbb{Z}) = \mathbb{Z}/2\mathbb{Z}$ torsion!).
   - Certify in exact integer / rational arithmetic (`0` residual!):
     - **Exact nilpotency (boundary of boundary is zero):** $\partial_1 \partial_2 = 0$ and $d_1 d_0 = (\partial_1 \partial_2)^\top = 0$ entry-by-entry across all meshes!
     - **Exact Discrete Stokes' Theorem:** $\langle d_k \omega, c \rangle = \langle \omega, \partial_{k+1} c \rangle$ for arbitrary exact rational $0$- and $1$-cochains $\omega$ and $1$- and $2$-chains $c$ (`0` residual!).
     - **Exact Combinatorial Hodge Laplacians** (for both unit combinatorial weights $W_k = I$ and exact positive diagonal Hodge stars $W_k \in \mathbb{Q}_{>0}^{n_k \times n_k}$):
       $$\Delta_0 = d_0^\top W_1 d_0, \qquad \Delta_1 = W_1 d_0 W_0^{-1} d_0^\top W_1 + d_1^\top W_2 d_1 \quad (\text{or symmetric } \tilde{\Delta}_1 = d_0 W_0^{-1} d_0^\top W_1 + W_1^{-1} d_1^\top W_2 d_1), \qquad \Delta_2 = d_1 W_1^{-1} d_1^\top$$
       certifying exact **Hodge Isomorphism** $\dim_{\mathbb{Q}} \ker(\Delta_k) = \beta_k(K; \mathbb{Q})$ and exact **Euler–Poincaré identity** $|V| - |E| + |F| = \beta_0 - \beta_1 + \beta_2$!
2. **Exact Discrete Hodge–Helmholtz Three-Way Orthogonal Decomposition Certificates:**
   - For ANY exact rational $1$-cochain (edge flow) $\omega \in \mathbb{Q}^{|E|}$ and positive rational edge-weight inner product $\langle u, v \rangle_{W_1} = u^\top W_1 v$:
     - Solve the exact rational normal equations via exact `Fraction` Gaussian elimination / rational Moore–Penrose projection to decompose every flow uniquely into:
       $$\omega = \underbrace{d_0 \alpha}_{\text{exact (gradient)}} + \underbrace{W_1^{-1} d_1^\top \beta}_{\text{coexact (curl)}} + \underbrace{h}_{\text{harmonic } (d_1 h = 0,\; d_0^\top W_1 h = 0)}$$
     - Certify **exact reconstruction** $\omega - (d_0 \alpha + W_1^{-1} d_1^\top \beta + h) = 0$, **exact pairwise $W_1$-orthogonality** ($\langle d_0 \alpha, W_1^{-1} d_1^\top \beta \rangle_{W_1} = \langle d_0 \alpha, h \rangle_{W_1} = \langle W_1^{-1} d_1^\top \beta, h \rangle_{W_1} = 0$), and **exact Pythagorean energy conservation**:
       $$\|\omega\|_{W_1}^2 = \|d_0 \alpha\|_{W_1}^2 + \|W_1^{-1} d_1^\top \beta\|_{W_1}^2 + \|h\|_{W_1}^2$$
       with `0` residual in exact $\mathbb{Q}$!
     - Certify **exact curl-free & divergence-free annihilations**: $d_1 (d_0 \alpha) = 0$, $d_0^\top W_1 (W_1^{-1} d_1^\top \beta) = 0$, and $\Delta_1 h = 0$ (`0` residual!).
3. **Exact Curl-Free Non-Exact Cohomology Obstruction, $\mathbb{R}P^2$ Rational-vs-$\mathbb{Z}_2$ Torsion Obstruction & Binary32 Harmonic-Leakage Drift:**
   - **Curl-Free Yet Non-Exact Obstruction ($\beta_1 > 0$):** On the discrete annulus ($\beta_1 = 1$) and discrete torus $T^2$ ($\beta_1 = 2$), exhibit explicit exact rational $1$-cochains $\omega$ with **exact zero curl** ($d_1 \omega = 0$ on every triangle!) whose non-contractible loop circulation $\langle \omega, \gamma \rangle \neq 0$ proves constructively that **NO scalar potential $\alpha$ satisfies $d_0 \alpha = \omega$** (with exact positive harmonic energy $\|h\|_{W_1}^2 > 0$)! Contrast directly with the simply connected sphere $S^2$ ($\beta_1 = 0$) where EVERY curl-free $1$-cochain has $h = 0$ and exact scalar potential!
   - **$\mathbb{R}P^2$ $\mathbb{Q}$-vs-$\mathbb{Z}$ Torsion Obstruction:** On the 6-vertex minimal triangulation of $\mathbb{R}P^2$ ($|V|=6, |E|=15, |F|=10, \chi=1$), certify constructively that $\operatorname{rank}_{\mathbb{Q}}(\partial_2) = 10$ gives $\beta_1(\mathbb{R}P^2; \mathbb{Q}) = 0$ (every rational $1$-cycle is a rational boundary of $2$-chains with denominator $2$!), YET the exact Smith Normal Form / $\mathbb{F}_2$-rank proves $\operatorname{rank}_{\mathbb{F}_2}(\partial_2) = 9 < 10$ (invariant factor `2`!), proving constructively that the projective equator cycle $\gamma$ is **NOT an integer boundary** ($2\gamma = \partial_2 c$, $\gamma \notin \operatorname{im}_{\mathbb{Z}}(\partial_2)$)!
   - **Non-Positive Hodge Star Obstruction:** Certify that if a circumcentric dual edge weight becomes negative (obtuse non-Delaunay triangle pair), $\Delta_1$ loses positive semidefiniteness (explicit exact negative Rayleigh quotient $u^\top \Delta_1 u < 0$!).
   - Exhibit explicit **binary32 near-singular Hodge-Laplacian drift witnesses** (where float32 projection loses harmonic orthogonality and leaks energy across subspaces while exact $\mathbb{Q}$ preserves `0` residual!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched coboundary/curl ($d_0 \alpha$, $d_1 \omega$), divergence ($d_0^\top W_1 \omega$), and exact nilpotency $d_1(d_0 \alpha) = 0$ verification (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Hodge–Helmholtz reconstruction, three-way $W_1$-orthogonality, and Pythagorean energy-conservation checks (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/discrete-exterior-calculus-hodge-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/discrete-exterior-calculus-hodge-certs` (`gh repo create Foundation-0/discrete-exterior-calculus-hodge-certs --public --description "Exact rational discrete exterior calculus, Hodge-Helmholtz orthogonal decomposition, Betti numbers, curl-free non-exact and RP2 torsion obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W10I_DISCRETE_EXTERIOR_CALCULUS_HODGE_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
