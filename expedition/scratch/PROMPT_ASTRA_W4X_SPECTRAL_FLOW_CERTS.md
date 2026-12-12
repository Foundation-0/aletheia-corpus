# Wave 4X — NEW PARALLEL RESEARCH REPO: `Foundation-0/spectral-flow-certs` (Exact-Q & C11 `__int128` Discrete Exterior Calculus, Hodge-de Rham Cohomology, Forman-Ollivier Discrete Ricci Curvature & Cheeger-Buser Certifier)

You are an autonomous frontier discrete-differential-geometry, spectral-graph-theory & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4x-spectral-flow-certs` (target new public repo: `Foundation-0/spectral-flow-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified exact-$\mathbb{Q}$ + standalone C11 (`__int128`) discrete differential geometry, Hodge–de Rham cohomology, and discrete Ricci curvature certification engine:

1. **Exact-$\mathbb{Q}$ Discrete Exterior Calculus (DEC) & Simplicial Hodge–de Rham / Gauss–Bonnet Certifier:**
   - Certify exact chain/cochain boundary nilpotency $\partial_{k-1}\partial_k = 0$, exact combinatorial Hodge $k$-Laplacians $L_k = \partial_k^\top \partial_k + \partial_{k+1}\partial_{k+1}^\top$, exact **Hodge orthogonal decomposition** $C^k = \operatorname{im}\partial_k^\top \oplus \operatorname{im}\partial_{k+1} \oplus \ker L_k$ (exact rational projectors!), and exact **Euler–Poincaré identity** $\chi(K) = \sum_k (-1)^k f_k = \sum_k (-1)^k \beta_k$ across canonical triangulations:
     - $S^2$ (tetrahedron, octahedron, icosahedron: $\beta=(1,0,1), \chi=2$),
     - Torus $T^2$ (`7`-vertex Császár/Möbius minimal triangulation: `7` vertices, `21` edges, `14` faces, $\beta=(1,2,1), \chi=0$!),
     - Real projective plane $\mathbb{R}P^2$ (`6`-vertex minimal triangulation: `6` vertices, `15` edges, `10` faces, $\beta_{\mathbb{Q}}=(1,0,0), \chi=1$, PLUS exact $\mathbb{F}_2$ vs $\mathbb{Q}$ **torsion-separation witness** proving $\beta_{\mathbb{F}_2}(\mathbb{R}P^2) = (1,1,1)$ while $\beta_{\mathbb{Q}}(\mathbb{R}P^2) = (1,0,0)$!!).
2. **Exact-$\mathbb{Q}$ Forman–Ricci Curvature & Exact Optimal-Transport (LP Primal-Dual!) Ollivier–Ricci Curvature Certifier:**
   - Certify exact **Forman–Ricci curvature** $F(e) = 4 - \deg(u) - \deg(v) + 3\,\#\{\triangle \supset e\}$ (and general weighted cell-complex Bochner–Weitzenböck form!) across complete graphs, hypercubes, trees, $S^2$/$T^2$/$\mathbb{R}P^2$ triangulations, and negative-curvature hyperbolic-grid / Petersen / Heawood graphs!
   - Certify exact **Ollivier–Ricci curvature** $\kappa(u,v) = 1 - W_1(\mu_u, \mu_v)$ via **exact rational Kantorovich–Rubinstein primal-dual certificates** (an explicit rational transport plan $\pi \ge 0$ AND an explicit `1`-Lipschitz dual potential $\phi: V \to \mathbb{Q}$ with $|\phi(x)-\phi(y)| \le d(x,y)$ attaining $\sum \pi_{xy} d(x,y) = \sum (\mu_u - \mu_v)\phi$ — ZERO floating-point LP solvers!!).
   - Certify exact **Lin–Lu–Yau / Ollivier–Lichnerowicz spectral-gap bound**: when $\kappa(e) \ge \kappa_0 > 0$ on every edge, prove $\lambda_1(\mathcal{L}_{\text{rw}}) \ge \kappa_0$ via exact rational Sturm root-isolation on the characteristic polynomial (verifying exact sharpness on hypercubes $Q_d$, $K_n$, and showing an explicit negative-curvature tree/barbell counterexample where $\kappa < 0$ and $\lambda_1 \to 0$!).
3. **Exact-$\mathbb{Q}$ Cheeger–Buser Isoperimetric Inequality & Normalized-Cut Sharpness Certifier:**
   - Certify exact Cheeger constant $h(G) = \min_{\operatorname{vol}(S) \le \operatorname{vol}(V)/2} \frac{|\partial S|}{\operatorname{vol}(S)}$ (by certified optimal cut witness $S^*$ + exhaustive cut audit on small graphs) AND exact rational Sturm verification of BOTH sides of the **Cheeger–Buser inequality** $\frac{h(G)^2}{2} \le \lambda_1(\mathcal{L}_{\text{norm}}) \le 2 h(G)$!
   - Exhibit exact sharp saturation witnesses: **cycle $C_n$** saturating the quadratic lower bound $\lambda_1 = \Theta(h^2)$, **hypercube $Q_d$ / expander** saturating the linear upper bound $\lambda_1 = \Theta(h)$, and an explicit **barbell bottleneck** certifying exact algebraic spectral gap vs combinatorial conductance!
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/spectral_flow_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying DEC Hodge projectors, $\mathbb{Q}$ vs $\mathbb{F}_2$ $\mathbb{R}P^2$ torsion separation, Forman–Ricci curvature, Kantorovich–Rubinstein primal-dual Ollivier–Ricci curvature, Lichnerowicz $\lambda_1 \ge \kappa_0$, and Cheeger–Buser $\frac{h^2}{2} \le \lambda_1 \le 2h$!
   - `WHY_ANALYSIS.md`: peel WHY discrete curvature (Forman Bochner-Weitzenböck / Ollivier $W_1$ contraction), topological invariants (Hodge harmonic forms & $\mathbb{F}_2$ torsion), and mixing/bottlenecks (Cheeger–Buser) are three projections of the discrete exterior derivative $\partial$ and Wasserstein transport duality, stopping cleanly at geometric/combinatorial bedrock. Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W4X_SPECTRAL_FLOW_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified Hodge/torsion/Forman/Ollivier-LP/Cheeger-Buser results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
