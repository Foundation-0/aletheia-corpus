# Build & Self-Publish `Foundation-0/polytope-ehrhart-pick-volume-certs` (Exact Pick's Theorem, 3D Ehrhart Polynomials & Ehrhart–Macdonald Reciprocity, $h^*$-Vector Nonnegativity, Reeve Tetrahedron 3D-Pick Impossibility Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/polytope-ehrhart-pick-volume-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/polytope-ehrhart-pick-volume-certs`.

## Mathematical & Discrete-Geometry Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` algebraic certificates and discrete-volume obstructions for **Lattice Polytopes, Pick's Theorem, Ehrhart Polynomials, Ehrhart–Macdonald Reciprocity, and Unimodular Triangulations**:
1. **Exact 2D Pick's Theorem, Shoelace Area & Boundary-GCD Certificates:**
   - Across an exhaustive suite of convex and non-convex simple lattice polygons $P \subset \mathbb{Z}^2$ (triangles, rectangles, parallelograms, pentagons, hexagons, reflex/L-shaped/star polygons):
     - Independently count exact interior lattice points $I = |P^\circ \cap \mathbb{Z}^2|$, exact boundary lattice points $B = \sum_{e} \gcd(|\Delta x_e|, |\Delta y_e|)$ (cross-checked against direct point-in-segment enumeration!), and exact twice-area $2A = \left|\sum (x_i y_{i+1} - x_{i+1} y_i)\right|$:
     - Certify **exact Pick's Theorem** $2A = 2I + B - 2$ (`0` residual across ALL polygons!) AND **exact 2D Ehrhart quadratic polynomial**:
       $$L_P(t) = |tP \cap \mathbb{Z}^2| = A t^2 + \frac{B}{2} t + 1, \qquad L_P^\circ(t) = |tP^\circ \cap \mathbb{Z}^2| = A t^2 - \frac{B}{2} t + 1 = (-1)^2 L_P(-t)$$
       verified independently for $t = 1, 2, \dots, 8$ (`0` discrepancy!).
2. **Exact 3D Ehrhart Polynomials, Ehrhart–Macdonald Reciprocity & Stanley $h^*$-Vector Certificates:**
   - For diverse 3D integral lattice polytopes $P \subset \mathbb{Z}^3$ (standard unimodular 3-simplex, unit cube $[0,1]^3$, regular lattice octahedron (cross-polytope), square pyramid, triangular prism, cuboctahedron, dilated simplices, and **Reeve tetrahedra** $R_r = \operatorname{conv}\{(0,0,0), (1,0,0), (0,1,0), (1,1,r)\}$ for $r = 1, 2, \dots, 12$!):
     - Count exact closed lattice points $L_P(t) = |tP \cap \mathbb{Z}^3|$ and strict interior lattice points $L_P^\circ(t) = |tP^\circ \cap \mathbb{Z}^3|$ directly by independent exact rational hyperplane-inequality enumeration for $t = 1, 2, 3, 4, 5, 6$; interpolate the unique cubic Ehrhart polynomial $L_P(t) = c_3 t^3 + c_2 t^2 + c_1 t + 1 \in \mathbb{Q}[t]$ via exact rational Lagrange/Vandermonde solve and cross-check at higher dilations $t = 5, 6, 7$:
       - Certify **exact Leading-Coefficient = Euclidean Volume**: $c_3 = \operatorname{Vol}(P)$ (verified independently against exact determinant sum of a triangulation, `0` residual!),
       - Certify **exact Constant Term = Euler Characteristic**: $L_P(0) = 1$,
       - Certify **exact Ehrhart–Macdonald Reciprocity**:
         $$L_P^\circ(t) = (-1)^3 L_P(-t) = -L_P(-t) \qquad \forall\, t \ge 1$$
         (`0` residual across EVERY 3D polytope and EVERY dilation $t$!),
       - Certify **exact Stanley $h^*$-vector** via exact binomial-basis change $L_P(t) = \sum_{k=0}^3 h_k^* \binom{t + 3 - k}{3}$: prove $h_k^* \in \mathbb{Z}_{\ge 0}$ (Stanley nonnegativity!), $h_0^* = 1$, $h_3^* = L_P^\circ(1)$, and **exact normalized volume identity** $\sum_{k=0}^3 h_k^* = 3! \cdot \operatorname{Vol}(P) = 6 \operatorname{Vol}(P)$!
3. **Exact Reeve Tetrahedron 3D-Pick Impossibility Obstruction, Non-Integral Quasipolynomial Period Obstruction & Binary64 Vandermonde Drift:**
   - **Reeve Tetrahedron 3D-Pick Impossibility Obstruction:** For the infinite family $R_r = \operatorname{conv}\{(0,0,0), (1,0,0), (0,1,0), (1,1,r)\}$ ($r = 1, 2, \dots, 12$):
     - Certify constructively by exhaustive exact lattice-point enumeration that EVERY $R_r$ has **IDENTICAL $t=1$ lattice counts** ($I(R_r) = 0$ interior points, $B(R_r) = 4$ vertices only, $L_{R_r}(1) = 4$!) YET **strictly distinct Euclidean volumes** $\operatorname{Vol}(R_r) = \frac{r}{6}$ and exact Ehrhart polynomials
       $$L_{R_r}(t) = \frac{r}{6} t^3 + t^2 + \frac{12 - r}{6} t + 1 \qquad (h^*(R_r) = (1, 0, r - 1, 0))$$
       proving conclusively that **NO formula depending only on $(I, B)$ can determine 3D volume** (and certifying the exact **negative linear Ehrhart coefficient** $c_1 = \frac{12 - r}{6} < 0$ for $r \ge 13$ — disproving the naive conjecture that Ehrhart coefficients are always positive while $h^*(R_r)$ stays strictly nonnegative!).
   - **Rational (Non-Integral) Polytope Quasipolynomial Obstruction:** Construct an explicit rational-vertex polytope with denominator $2$ (e.g. $[0, \tfrac{1}{2}]^2$ or half-integral triangle $\operatorname{conv}\{(0,0), (\tfrac{1}{2}, 0), (0, \tfrac{1}{2})\}$): prove constructively that $|tP \cap \mathbb{Z}^2|$ is **NOT a single polynomial in $t$** (second difference oscillates with exact period $2$ between even and odd $t$, requiring a period-2 Ehrhart quasipolynomial!).
   - **Non-Simple / Self-Intersecting Polygon Pick Failure Obstruction:** Certify that a figure-eight (self-intersecting) lattice polygon violates $2A = 2I + B - 2$ with exact nonzero residual!
   - Exhibit explicit **binary64 Vandermonde Ehrhart-interpolation drift witnesses** (where float64 Vandermonde solve at large dilations misrounds $h_k^*$ or violates exact reciprocity while exact `Fraction` recovers exact integers!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched 3D half-space facet-inequality point-membership counting ($A x \le t b$ closed vs $A x < t b$ strict interior) on lattice bounding boxes for 3D polytopes & Reeve tetrahedra (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Pick's theorem $2A = 2I + B - 2$ & Ehrhart–Macdonald reciprocity $6 L_P(t) + 6 L_P^\circ(t) = 12 c_2 t^2 + 12$ / $h^*$-polynomial evaluation (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/polytope-ehrhart-pick-volume-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/polytope-ehrhart-pick-volume-certs` (`gh repo create Foundation-0/polytope-ehrhart-pick-volume-certs --public --description "Exact rational Pick's theorem, 3D Ehrhart polynomials, Ehrhart-Macdonald reciprocity, Stanley h*-vectors, Reeve tetrahedron 3D-Pick impossibility obstruction, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W10S_POLYTOPE_EHRHART_PICK_VOLUME_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
