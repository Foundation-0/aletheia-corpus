# Wave 4Z — `Moissanite-Labs/holosphere` Exact-Q & C11 `__int128`/AVX-512 SU(2)=S^3 Quaternion Holonomy, 24-Cell/120-Cell (2I) Polytope Covering & Hopf-Fibration Certifier

You are an autonomous frontier quaternion-geometry, Lie-group & bare-metal C11 AVX-512 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Inspect `[REDACTED_SECRET:unix_home_path]/Projects/holosphere` (read-only first), including all branches/tags/files. Create a clean local git clone at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4z-holosphere` on a new branch `feat/exact-su2-hopf-polytope-cert` directly off `main`.
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Inspect the actual $SU(2) \cong S^3$ quaternion holonomy, Hopf-fibration, and spherical-geometry modules inside `Moissanite-Labs/holosphere`. Add an orthogonal, zero-overlap verification & kernel module (`exact_holonomy/` + `csrc/holosphere_exact_avx512.c` + `tests/`) that certifies and accelerates the exact algebra of $S^3$ holonomy:

1. **Exact-$\mathbb{Q}$ Unit-Quaternion $SU(2) \to SO(3)$ Double Cover, Euler–Rodrigues Rational Parameterization & Exact Hopf-Fibration Certifier:**
   - Certify exact rational $S^3$ points via stereographic Pythagorean quadruples $(a,b,c,d) \in \mathbb{Z}^4$ (`a^2+b^2+c^2+d^2 = m^2`), proving exact unit norm, exact non-commutative Hamilton multiplication associativity, exact double-cover homomorphism $\Phi(q_1 q_2) = \Phi(q_1)\Phi(q_2) \in SO(3,\mathbb{Q})$ with $\Phi(-q) = \Phi(q)$ and $\det \Phi(q) = +1$ (ZERO floating-point normalization drift!).
   - Certify the exact **Hopf fibration** $\pi: S^3 \to S^2$, $(q_0,q_1,q_2,q_3) \mapsto (q_0^2+q_1^2-q_2^2-q_3^2,\, 2(q_1 q_2 + q_0 q_3),\, 2(q_1 q_3 - q_0 q_2))$: prove exact fiber invariance $\pi(q \cdot e^{i\phi}) = \pi(q)$ over exact rational circle rotations $e^{i\phi} = \frac{u^2-v^2}{u^2+v^2} + i\frac{2uv}{u^2+v^2}$, AND exact rational **Berry / geometric phase holonomy** along closed spherical triangles on $S^2$ equaling half the solid angle $\Omega/2$ (verified on exact octant / spherical-right-triangle lifts where $q_{\text{final}} = e^{i \pi/4} q_{\text{init}}$!).
2. **Exact Algebraic Polytope Groups on $S^3$: Hurwitz `24`-Cell ($2T$, `24` Units) & Binary-Icosahedral `120`-Cell / `600`-Cell ($2I$, `120` Units Over $\mathbb{Q}(\sqrt{5})$!):**
   - Certify exact group closure ($|2T| = 24$, $|2I| = 120$) under exact quaternion multiplication over $\mathbb{Q}$ (for Hurwitz `24`-cell) and exact $\mathbb{Q}(\sqrt{5})$ (for the `600`-cell / binary icosahedral group $2I$ — ZERO floats!).
   - Certify exact **covering-radius / maximum inner-product optimality** & exact Voronoi cell counts (`24` octahedra / `600` tetrahedra), exact pairwise dot-product spectra (`{±1, ±1/2, 0}` for `24`-cell; `{±1, ±φ/2, ±1/2, ±1/(2φ), 0}` for `600`-cell!), AND exact **non-trivial $SU(2)$ holonomy commutator obstruction** ($[q_1, q_2] = -1$ for `i, j`, showing why naive commutative $U(1)$ / Euler-angle quantization breaks $SO(3)$ symmetry and causes gimbal/holonomy drift!).
3. **Standalone Zero-Dependency C11 (`__int128` + AVX-512F) Quaternion Holonomy Verifier & Fast Kernel:**
   - Implement `csrc/holosphere_exact_avx512.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python):
     - Exact `__int128` / $\mathbb{Q}(\sqrt{5})$ verifier for $SU(2)\to SO(3)$ homomorphism, Hopf fiber invariance, Hurwitz `24`-cell closure, and `600`-cell `120`-element closure & inner-product spectrum!
     - **AVX-512F** (with scalar fallback verified via `/proc/cpuinfo`) batched quaternion Hamilton-product + Hopf-projection + nearest-`24`-cell / `600`-cell codebook quantization kernel (`0 ULP` / exact match against scalar!), benchmarked on `N = 65,536..262,144` quaternions (`ms`, `Gquat/s`, `speedup` over scalar!).
4. **Recursive "Why?" Peeling (`WHY_ANALYSIS.md`, clean scientific prose):**
   - Peel WHY $S^3$ is the unique non-abelian sphere Lie group ($S^0, S^1, S^3$ via Adams's Hopf invariant one theorem), WHY the Hopf fibration decomposes every 3D rotation into base direction $S^2$ + fiber phase $S^1$ with geometric holonomy $\Omega/2$, and WHY finite subgroups of $SU(2)$ ($2T, 2O, 2I$) give exact zero-LUT spherical quantizers on $S^3$ without gimbal singularities — stopping cleanly at topological/algebraic bedrock (ADE McKay correspondence, Adams's theorem, parallelizability of $S^3$). Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Preserve all existing `holosphere` tests green; run full test suite cleanly under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `feat/exact-su2-hopf-polytope-cert`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4Z_HOLOSPHERE_DEC11.md` with repo path, branch, commit SHA, manifest SHA-256, exact certified $SU(2)$/Hopf/`24`-cell/`600`-cell results, C11 AVX-512 parity & speedups, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
