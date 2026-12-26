# Wave 5B — NEW PARALLEL RESEARCH REPO: `Foundation-0/transport-certs` (Exact-Q & C11 `__int128` Discrete Optimal Transport, Kantorovich-Brenier Primal-Dual, Birkhoff-von Neumann Decomposition & Entropic Sinkhorn Bias-Floor Certifier)

You are an autonomous frontier optimal-transport, convex-geometry & bare-metal C11 researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25, SOP-27).

## Workspace & Constraints
- Create a brand-new, publication-grade standalone local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5b-transport-certs` (target new public repo: `Foundation-0/transport-certs`, branch `main`).
- CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=1`), ZERO network calls, ZERO git pushes, ZERO PRs, ZERO Lean builds, ZERO tracked weights (`WEIGHTS=0`), keep peak RSS `<250 MiB`.
- Zero bare `assert`s in Python, zero hardcoded home paths in repo files, zero internal tracking codes (`Wave`, `SOP`, `Track`, `LPI`, `AUDIT`) or model/vendor names in repo prose/docs.

## Scientific & Engineering Mission
Build a zero-float, bit-exact, independently verified exact-$\mathbb{Q}$ + standalone C11 (`__int128`) discrete optimal transport, doubly-stochastic polytope & cyclical-monotonicity certification engine:

1. **Exact-$\mathbb{Q}$ Discrete Kantorovich Primal-Dual Optimal Transport (`W_1`, `W_2^2`, General Rational Cost Matrices):**
   - Given rational marginals $\mu \in \Delta_m(\mathbb{Q})$, $\nu \in \Delta_n(\mathbb{Q})$ and cost matrix $C \in \mathbb{Q}^{m \times n}$, certify exact optimal transport cost $W_C(\mu, \nu) = \min_{\pi \in \Pi(\mu,\nu)} \langle C, \pi \rangle$ via a **zero-float primal-dual certificate**:
     - Explicit rational coupling $\pi \ge 0$ with exact row sums $\mu$ and column sums $\nu$,
     - Explicit rational Kantorovich potentials $(f, g) \in \mathbb{Q}^m \times \mathbb{Q}^n$ satisfying $f_i + g_j \le C_{ij}$ for ALL $(i, j)$,
     - Exact zero duality gap $\langle C, \pi \rangle = \langle f, \mu \rangle + \langle g, \nu \rangle$ (equivalently exact complementary slackness $\pi_{ij} > 0 \implies f_i + g_j = C_{ij}$!).
   - Certify **exact $c$-cyclical monotonicity** ($\sum_{k=1}^L C(x_k, y_k) \le \sum_{k=1}^L C(x_k, y_{k+1})$) on EVERY support cycle of an optimal plan, PLUS an explicit **non-optimal crossing counterexample** exhibiting a strict negative 2-cycle / 3-cycle improving move!
2. **Exact-$\mathbb{Q}$ 1D Comonotone Quantile Theorem & Exact 2D Brenier Discrete Convex-Conjugate (Power-Diagram / Laguerre-Cell) Certifier:**
   - In 1D with convex cost $h(x-y) = |x-y|^p$ ($p=1,2$), certify exact equality between Kantorovich LP optimal value and the exact rational **comonotone / northwest-corner quantile coupling** — AND exhibit an explicit **concave cost $c(x,y) = \sqrt{|x-y|}$ / subadditive counterexample** where comonotone coupling is STRICTLY SUBOPTIMAL!
   - In 2D ($\mathbb{Q}^2$) with quadratic cost $C_{ij} = \|x_i - y_j\|_2^2$, certify exact **Brenier discrete convex potential** $\psi(x_i) = \frac{1}{2}\|x_i\|^2 - f_i$ whose exact rational subdifferential / Laguerre power-cell assigns EVERY mass atom uniquely without crossing!
3. **Exact-$\mathbb{Q}$ Birkhoff–von Neumann Polytope Decomposition & Sinkhorn Entropic-Regularization Exact Bias-Floor Witness:**
   - For arbitrary rational doubly-stochastic matrices $P \in \mathcal{B}_n(\mathbb{Q})$ (`n = 3..8`), certify exact sparse **Birkhoff–von Neumann decompositions** $P = \sum_{k=1}^K \theta_k \Pi_k$ ($\theta_k \in \mathbb{Q}_{>0}$, $\sum \theta_k = 1$, $\Pi_k$ exact permutation matrices, obeying Carathéodory / Marcus–Ree bound $K \le (n-1)^2 + 1$!), AND certify the exact **fractional-vs-integral Monge gap** (showing an exact rational OT problem with unequal marginals where NO Monge map exists and splitting mass strictly lowers transport cost vs any deterministic map!).
   - Certify an exact rational **entropic-regularization (Sinkhorn) bias witness**: for the exact uniform `2×2` / `3×3` symmetric transport problem, prove exact closed-form entropic bias $\langle C, \pi_\varepsilon \rangle - W_C(\mu,\nu) > 0$ using exact rational hyperbolic/Gibbs ratios (`e^{-Δ/ε} = r ∈ Q_{>0}`!), plus certify that **Sinkhorn divergence** $S_\varepsilon(\mu,\nu) = \mathrm{OT}_\varepsilon(\mu,\nu) - \frac{1}{2}\mathrm{OT}_\varepsilon(\mu,\mu) - \frac{1}{2}\mathrm{OT}_\varepsilon(\nu,\nu)$ cancels the exact self-transport diagonal bias $\mathrm{OT}_\varepsilon(\mu,\mu) > 0$!
4. **Standalone Zero-Dependency C11 (`__int128`) Independent Verifier & Why-Peel (`WHY_ANALYSIS.md`):**
   - Implement `csrc/transport_cert.c` (`-O3 -Wall -Wextra -Werror`, `ASan/UBSan` clean, zero shared code with Python) independently verifying EVERY Kantorovich primal-dual certificate, $c$-cyclical monotonicity, 1D comonotone vs concave refutation, 2D Brenier Laguerre-cell assignment, Birkhoff–von Neumann decomposition, Monge-vs-Kantorovich splitting gap, and exact rational Gibbs/Sinkhorn bias & Sinkhorn-divergence cancellation!
   - `WHY_ANALYSIS.md`: peel WHY Monge's non-convex map problem linearizes cleanly via Kantorovich couplings, WHY $c$-cyclical monotonicity is the exact geometric dual of LP complementary slackness (and reduces to Brenier convexity under $\|x-y\|^2$), and WHY entropic Sinkhorn trades exact zero-gap sparsity for strictly positive bias unless debiased, stopping cleanly at convex-duality & polytope-vertex bedrock (Birkhoff–von Neumann total unimodularity, Rockafellar cyclical monotonicity, Fenchel–Legendre duality). Honest `N0`/`N1` accounting.

## Mandatory Verification Gates
- Clean `README.md`, `LICENSE` (MIT), `WHY_ANALYSIS.md`, pure-Python package passing `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` identically.
- Real mutation testing killing **100%** of `>=120` distinct mutants identically in Python, C11 `-O3`, and C11 `ASan/UBSan`.
- Three isolated byte-identical replays, `SHA256SUMS` verified via `sha256sum -c SHA256SUMS`, clean commit on `main`.

## Deliverable Receipt
Write a concise `<=30`-line markdown receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W5B_TRANSPORT_CERTS_DEC11.md` with repo path, commit SHA, manifest SHA-256, exact certified Kantorovich/Brenier/Birkhoff/Monge-gap/Sinkhorn-bias results, C11 parity/speed, mutant kill counts, peak RSS, and honest novelty tags (`N0`/`N1`).
