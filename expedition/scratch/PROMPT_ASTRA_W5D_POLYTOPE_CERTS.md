# Wave 5D — NEW PARALLEL RESEARCH REPO: `Foundation-0/polytope-certs` (Exact-Q & C11 `__int128` Convex Polytope V-H Duality, Dehn-Sommerville, Ehrhart/Reeve Lattice Polytopes & Klee-Minty Simplex Exponential-Pivot Certifier)

You are an autonomous frontier discrete-geometry, convex-polytopes & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5d-polytope-certs` (target new public repo: `Foundation-0/polytope-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified Python (`fractions.Fraction` / `int`) + standalone C11 (`__int128`) convex polytope, lattice-point Ehrhart theory, and linear-programming vertex-path certification engine:

1. **Exact-$\mathbb{Q}$ $V \leftrightarrow H$ Polytope Double-Description, Euler–Poincaré, Dehn–Sommerville & $h$-Vector Certifier:**
   - Certify exact vertex-facet incidence, exact rational facet-normal inequalities $A x \le b$ satisfied by ALL vertices with exact rank-$d$ tight-facet incidence at every vertex and rank-$(d-1)$ ridge incidence, exact **Euler–Poincaré relation** $\sum_{i=0}^{d-1} (-1)^i f_i = 1 - (-1)^d$, AND exact **Dehn–Sommerville symmetry** $h_k = h_{d-k}$ on simplicial polytopes!
   - Cover canonical polytopes across dimensions `2..4`: all 5 Platonic solids (tetrahedron, cube, octahedron, dodecahedron/icosahedron via exact rational/$\mathbb{Q}(\sqrt{5})$ or exact `24`-cell, `16`-cell cross-polytope, `8`-cell hypercube, `5`-cell simplex, cyclic polytopes $C_4(6), C_4(7), C_4(8)$ attaining McMullen's **Upper Bound Theorem** exact edge/facet saturation $f_1 = \binom{n}{2}$, plus a non-simplicial polytope like the 3D square pyramid where $h$-vector symmetry fails cleanly!).
2. **Exact-$\mathbb{Z}$ Ehrhart Lattice-Point Polynomials, Pick's Theorem, Ehrhart–Macdonald Reciprocity & Reeve's 3D Non-Unimodular Tetrahedron Obstruction:**
   - Certify exact **Pick's Theorem** $A = I + B/2 - 1$ on rational-vertex 2D lattice polygons via exact triangulation AND direct integer grid enumeration!
   - Certify exact **Ehrhart polynomial** $L_P(t) = |t P \cap \mathbb{Z}^d|$ and **Ehrhart–Macdonald reciprocity** $(-1)^d L_P(-t) = |t P^\circ \cap \mathbb{Z}^d|$ (`t = 1..5`) for unit simplices, cross-polytopes, cubes, and **Reeve's 3D tetrahedra** $R_r = \operatorname{conv}\{(0,0,0),(1,0,0),(0,1,0),(1,1,r)\}$ (`r = 1, 2, 3, 5, 7`):
     - Proving constructively that **every $R_r$ has ZERO interior or boundary lattice points besides its 4 vertices** (`L_{R_r}(1) = 4`, `L_{R_r}^\circ(1) = 0`), YET its volume is $r/6$ — giving an airtight exact integer refutation that NO 3D analogue of Pick's theorem can depend solely on $(I, B)$ (`r=1` unimodular vs `r=2,3,5,7` non-unimodular lattice simplices with `h^*`-polynomial `1 + (r-1)t^2`!).
3. **Exact-$\mathbb{Q}$ LP Farkas-Certificate, Klee–Minty Deformed-Cube Exponential-Pivot Witness (`2^d - 1` Steps!) & Cyclic-Polytope Neighborliness:**
   - Construct exact rational **Klee–Minty deformed hypercubes** in dimensions $d = 3, 4, 5, 6$ (`\varepsilon = 1/4` exact rational!) and certify:
     - Exact feasibility of all $2^d$ vertices (`A x <= b`),
     - Exact **Dantzig largest-coefficient pivot path** visiting **ALL $2^d$ vertices (`2^d - 1` pivots: `7, 15, 31, 63`)** with strictly increasing exact rational objective at EVERY single pivot step,
     - Exact **LP dual Farkas optimality certificate** at the terminal vertex proving global optimum with `0` duality gap AND showing a single non-Dantzig jump reaches the exact optimum in `1` step!
   - Certify exact **2-neighborliness** of 4D cyclic polytopes $C_4(n)$ (`n = 6, 7, 8`: every pair of vertices forms a 1D edge, verified via Gale's exact evenness condition on facet indices!).
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/polytope_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying $V\leftrightarrow H$ incidence, Euler–Poincaré, Dehn–Sommerville $h_k = h_{d-k}$, Gale's evenness / 2-neighborliness of $C_4(n)$, Pick's theorem, Reeve's $R_r$ Ehrhart polynomials & reciprocity ($I=0, B=4$ yet $\operatorname{vol}=r/6$), and the exact `2^d - 1` Klee–Minty Dantzig pivot walk + dual optimality certificate!
   - `WHY_ANALYSIS.md`: peel WHY 2D Pick's theorem breaks in 3D (every empty lattice triangle is unimodular over $SL_2(\mathbb{Z})$, whereas empty lattice tetrahedra in $\mathbb{Z}^3$ have arbitrary White/Reeve width $r$!), WHY simplicial polytopes satisfy Dehn–Sommerville symmetry (shelling / Poincarè duality of toric varieties), and WHY greedy local LP pivots can visit $2^d$ vertices despite polynomial interior-point complexity, stopping cleanly at convex-polytope & unimodular-lattice bedrock. Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5D_POLYTOPE_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified $V\leftrightarrow H$/Dehn–Sommerville/Reeve-Ehrhart/Klee–Minty/cyclic-polytope results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
