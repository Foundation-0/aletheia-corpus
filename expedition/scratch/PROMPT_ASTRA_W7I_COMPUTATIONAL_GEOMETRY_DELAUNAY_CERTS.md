# Brand-New Public Repository Task: `Foundation-0/computational-geometry-delaunay-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7i-computational-geometry-delaunay-certs`
(target GitHub repo: `Foundation-0/computational-geometry-delaunay-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-integer/rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Computational Geometry, Exact Shewchuk Orientation/InCircle Predicates, Delaunay Triangulation Empty-Circumcircle Certificates, Pick's Theorem & Floating-Point Topological-Corruption Obstructions**:

1. **Exact-$\mathbb{Z}/\mathbb{Q}$ Geometric Predicates (`orient2d`, `orient3d`, `incircle`, `insphere`) & Topological Invariants:**
   - Certify exact integer determinant signs for `orient2d` ($3\times 3$), `orient3d` ($4\times 4$), `incircle` ($4\times 4$), and `insphere` ($5\times 5$) across general-position, collinear, co-circular, and nearly-degenerate integer/rational configurations with zero rounding error.
   - Certify **Convex Hull Validity** (every hull edge has strictly nonnegative orientation with all input points, strict CCW winding, zero duplicate/interior vertices on boundary), **Euler Planar Polyhedral Invariant** ($V - E + F = 2$ for triangulations with exterior face), and **Pick's Theorem** ($2A = 2I + B - 2$) on exact integer lattice polygons!
2. **Exact-$\mathbb{Z}/\mathbb{Q}$ Delaunay Triangulation & Lawson Edge-Flip Certificates:**
   - Certify global **Delaunay Empty-Circumcircle Property** across complete planar triangulations: every triangle has positive area (`orient2d > 0`), every shared interior edge satisfies the local Delaunay `incircle <= 0` criterion (both strictly non-degenerate `< 0` and exact co-circular `= 0` cases!), AND every vertex outside each triangle satisfies `incircle <= 0` globally!
   - Certify exact **Voronoi–Delaunay Dual Orthogonality** over $\mathbb{Q}$: rational circumcenters $c_T \in \mathbb{Q}^2$ of adjacent triangles $T_1, T_2$ sharing edge $(u, v)$ satisfy $(c_{T_1} - c_{T_2}) \cdot (v - u) = 0$ and equal squared radius $\|c_T - u\|^2 = \|c_T - v\|^2 = \|c_T - w\|^2$ with zero residual!
3. **Obstruction & Floating-Point Topological-Corruption Contrasts (Kettner/Shewchuk Witnesses):**
   - Construct explicit adversarial floating-point witnesses where IEEE `binary64` (and `binary32`) evaluation of `orient2d` and `incircle` on nearly collinear/co-circular coordinates $(p_0, p_0 + \delta_1, p_0 + \delta_2)$ suffers catastrophic cancellation and **flips the sign** (or produces false zero / violates antisymmetry $\operatorname{orient2d}(a,b,c) = -\operatorname{orient2d}(b,a,c)$!), demonstrating explicit topological failure: (a) a self-intersecting / inverted-orientation triangle, (b) a cyclic non-terminating Lawson flip obstruction under inconsistent floating-point `incircle` signs, and (c) an explicit non-Delaunay diagonal failing `incircle > 0` before flip and passing after flip!
4. **Bit-Exact C11/SIMD Exact Integer `orient2d` & `incircle` Batch Predicate Verifier Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact integer (`int64` / multi-limb exact arithmetic without floating-point rounding) batched `orient2d` and `incircle` sign-classification kernel for bounded-coordinate mesh verification.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied mesh/batch sizes, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (floating-point `orient2d`/`incircle` sign-flip, non-Delaunay diagonal, inverted triangle, forged convex hull missing an exterior vertex, Pick's Theorem mismatch).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, orient2d/incircle/Delaunay/Voronoi/Pick/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7I_COMPUTATIONAL_GEOMETRY_DELAUNAY_CERTS_DEC11.md`
