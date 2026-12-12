# Wave 4O — NEW PARALLEL RESEARCH REPO: `Foundation-0/hyperbolic-certs` (Exact-Q(sqrt(d)) & C11 `__int128` Lorentzian Gram-Matrix, Vinberg Hyperbolic Coxeter Reflection-Group & Poincare-Polyhedron Certifier)

You are an autonomous frontier discrete-geometry, hyperbolic-manifolds & systems researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4o-hyperbolic-certs` (target new public repo: `Foundation-0/hyperbolic-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified algebraic-number-field ($\mathbb{Q}(\sqrt{d})$ / quadratic cyclotomic rings) + standalone C11 (`__int128`) hyperbolic discrete-group & Coxeter polytope certification engine:

1. **Exact Lorentzian $\mathbb{R}^{n,1}$ Gram-Matrix Signature & Hyperbolic Coxeter Polytope Certifier:**
   - Implement exact arithmetic in real quadratic fields $\mathbb{Q}(\sqrt{d})$ (and biquadratic $\mathbb{Q}(\sqrt{2},\sqrt{5})$ where needed, represented strictly as exact rational tuples with zero floats!) and exact symmetric $LDL^\top$ inertia certification!
   - Certify the exact signature $(n, 1, 0)$ (Lorentzian hyperbolic), $(n, 0, 1)$ (Euclidean affine), or $(n+1, 0, 0)$ (spherical elliptic) of Coxeter Gram matrices $G_{ij} = -\cos(\pi/m_{ij})$ (`m_ij in {2,3,4,5,6,∞}` — covering exact entries $0, -1/2, -\sqrt{2}/2, -(1+\sqrt{5})/4, -\sqrt{3}/2, -1$!).
   - Certify EVERY classic **Lannér** (compact hyperbolic simplex in $\mathbb{H}^2, \mathbb{H}^3, \mathbb{H}^4$) and **Koszul / Quasi-Lannér** (finite-volume cusped hyperbolic simplex in $\mathbb{H}^2..\mathbb{H}^9$, e.g. the exact 9-dimensional non-compact hyperbolic Coxeter simplex and the sharp **Prokhorov / Vinberg dimension wall** showing no compact hyperbolic Coxeter simplex exists for $n \ge 5$ and no finite-volume hyperbolic Coxeter simplex exists for $n \ge 10$ via exact subdiagram principal-minor inertia!).
2. **Exact Vinberg's Algorithm Root-System & Acute-Angled Polytope Reflection Certifier:**
   - For arithmetic unimodular Lorentzian lattices $I_{n,1} = \mathrm{diag}(-1, 1, \dots, 1)$ ($n = 2, 3, \dots, 9$), certify Vinberg's exact integer reflection roots $e_i \in \mathbb{Z}^{n,1}$ ($\langle e_i, e_i \rangle \in \{1, 2\}$, $\langle e_i, e_j \rangle \le 0$ for $i \ne j$, crystallographic dihedral angles $\frac{4\langle e_i, e_j \rangle^2}{\langle e_i, e_i \rangle \langle e_j, e_j \rangle} \in \{0, 1, 2, 3, 4\}$!).
   - Certify exact **finite-volume closure** via Vinberg's exact combinatorial criterion: every proper spherical subdiagram of rank $n$ (or affine subdiagram of rank $n-1$ for ideal vertices!) has exact matching signature and closes the polyhedral cone — AND certify exact **non-reflective / infinite-volume obstruction** at $n = 20$ or deliberately punctured root sets where an explicit unreflected interior ray $v \in \mathbb{Z}^{n,1}$ ($\langle v, v \rangle < 0$, $\langle v, e_i \rangle \le 0$ for all $i$) escapes!
3. **Exact Hyperbolic Polytope Dehn-Invariant / Ideal-Tetrahedron Cross-Ratio & Poincaré Side-Pairing Certifier:**
   - Certify exact rational/quadratic ideal-simplex cross-ratio gluing equations (edge-product $= 1$ and completeness cusp-holonomy conditions for the figure-eight knot complement $2$-tetrahedron ideal triangulation over $\mathbb{Q}(\sqrt{-3})$!) and exact discrete reflection group word relations $(r_i r_j)^{m_{ij}} = I$ in $O^+(n,1;\mathcal{O}_K)$!
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/hyperbolic_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code) verifying exact quadratic-field $LDL^\top$ inertia, Lannér/Quasi-Lannér simplex completeness & dimension walls, Vinberg $I_{n,1}$ crystallographic root systems & escape-ray obstructions, reflection relations $(r_i r_j)^{m_{ij}} = I$, and figure-eight ideal-tetrahedron gluing equations over $\mathbb{Q}(\sqrt{-3})$!
   - `WHY_ANALYSIS.md`: peel WHY compact/finite-volume hyperbolic Coxeter polyhedra hit hard dimension walls ($n \le 4$ for compact simplices, $n \le 9$ for finite-volume simplices, $n \le 29$ / $n \le 995$ for general reflective polytopes via Nikulin/Vinberg/Prokhorov averages of angles), stopping cleanly at spectral/Lorentzian bedrock (Sylvester inertia of $(n,1)$, Perron–Frobenius on negative-off-diagonal Gram matrices, Gauss–Bonnet/Euler characteristic sign parity). Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan` (wrong signature, non-crystallographic root inner product, dropped Vinberg root causing escape ray, wrong $(r_i r_j)^{m_{ij}}$ order, broken figure-eight gluing/completeness equation, overflow/sign guard bypass).
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4O_HYPERBOLIC_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified Lannér/Quasi-Lannér/Vinberg/figure-eight results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
