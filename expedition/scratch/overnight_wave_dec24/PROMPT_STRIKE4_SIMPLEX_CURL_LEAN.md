ALETHEIA-SCOPE: pure-lean

# Frontier Strike 4: Simplex-Curl & Multi-Kernel Metric-Integrability Obstruction Theorem (Zero-Mathlib Lean 4)

You are the Frontier Formal Mathematics Proof Architect (`claude-opus-5-6`, pure mathematics and zero-Mathlib Lean 4).
Your mission is to discover, prove, and ship a **genuinely new, self-contained, zero-Mathlib Lean 4 formalization** of the exact algebraic and cohomological obstructions to global potential integrability for row-normalized symmetric kernels and their convex mixtures on the simplex tangent space — directly elevating the exact rational witnesses discovered in our earlier spatial-choice / equilibrium-dynamics investigation (`1/45` on the 4-site path $P_4$, `0` on the 4-site ring $C_4$, `9/128` on a mixed-kernel field).

## Background & Exact Rational Witnesses to Read First
Read the compact summary & exact probes from:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1a_math_agentfound/AGENT_FOUNDATIONS_WHY_PEEL.md` (specifically Section 12, lines 113-140)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1a_math_agentfound/verification/extensions.json` (or `probe.json` — find the exact $1/45$, $0$, $9/128$ matrices!)

## Mathematical Discovery & Formalization Goals (Push Beyond Standard Textbook Results!)
We want **genuinely new structural theorems**, not mere verification of known lemmas. Investigate, sharpen, and formally prove in **zero-Mathlib Lean 4** (over `Rat` or exact rational/integer arithmetic, zero `sorry`, zero `native_decide`, std-3 axioms only: `propext`, `Classical.choice`, `Quot.sound`):

### Theorem 1 — Exact Discrete Hodge / Coboundary Characterization of Simplex Tangent Curl
Let $A \in \mathbb{Q}^{n \times n}$ be any finite linear response operator acting on the simplex tangent space $T\Delta_n = \{u \in \mathbb{Q}^n : \sum_i u_i = 0\}$.
Define the antisymmetric bilinear form $\Omega_A(u, v) := u^\top (A - A^\top) v$ on $T\Delta_n \times T\Delta_n$, and the discrete triangle 2-cocycle:
$$\omega_A(i,j,k) := (A_{ij} - A_{ji}) + (A_{jk} - A_{kj}) + (A_{ki} - A_{ik}).$$
Prove the **exact equivalence** (for all finite $n$):
1. $\Omega_A(u, v) = 0$ for all $u, v \in T\Delta_n$
2. $\iff$ $\omega_A(i,j,k) = 0$ for all $i,j,k \in \mathrm{Fin}\, n$
3. $\iff$ there exists a gauge potential $a : \mathrm{Fin}\, n \to \mathbb{Q}$ such that $A_{ij} - A_{ji} = a_i - a_j$ for all $i,j$ (i.e., $A - A^\top$ is a discrete 1-coboundary $\delta_0 a$ on $K_n$)
4. $\iff$ $A$ differs from a symmetric matrix $S$ by a rank-1 column-constant shift ($A_{ij} = S_{ij} + c_j$, wait — check the exact sign: if $A_{ij} = S_{ij} + c_i$, then $A_{ij} - A_{ji} = c_i - c_j$! Check both row-shift $c_i$ and column-shift $b_j$ and prove the exact normal form on $T\Delta_n$!).
5. **Exact Basis & Minimum Witness:** For any $i,j,k$, $\Omega_A(e_i - e_k, e_j - e_k) = \omega_A(i,j,k)$! Hence the triangle 2-cocycle $\omega_A$ is literally the evaluation of the tangent curl on elementary simplex differences.

### Theorem 2 — Row-Normalized Symmetric Kernels $A = D^{-1} B$: Exact Zero-Curl Classification & Quantitative Witnesses
Let $B \in \mathbb{Q}^{n \times n}$ be symmetric ($B_{ij} = B_{ji}$) with strictly positive row sums $d_i = \sum_j B_{ij} > 0$, and $A_{ij} = B_{ij} / d_i$.
1. Prove the **exact rational formula** for the triangle curl:
   $$\omega_{D^{-1} B}(i,j,k) = B_{ij}\left(\frac{1}{d_i} - \frac{1}{d_j}\right) + B_{jk}\left(\frac{1}{d_j} - \frac{1}{d_k}\right) + B_{ki}\left(\frac{1}{d_k} - \frac{1}{d_i}\right).$$
2. **Sufficient zero-curl families:** Prove $\omega_{D^{-1} B} \equiv 0$ whenever (a) $B$ is constant-row-sum ($d_i \equiv d$, e.g. any regular / vertex-transitive graph such as the ring $C_n$), OR (b) $B$ is rank-1 symmetric ($B_{ij} = c_i c_j$ with $c_i > 0$, even when $d_i$ is wildly non-uniform!).
3. **WAIT — Push Deeper (Find the Sharp Structural Theorem!):** On a complete positive kernel or a path/tree/bipartite kernel, what is the exact necessary-and-sufficient or sharp algebraic condition for $\omega_{D^{-1} B} \equiv 0$? For instance, on a tree or disconnected edge-pair, or a strictly positive kernel with $3$ distinct degrees — can a strictly positive non-rank-1 non-regular symmetric kernel STILL have zero Euclidean simplex curl? Either construct an explicit surprising zero-curl non-regular non-rank-1 family (prove its exact algebraic equations!) OR prove a sharp rigidity theorem!
4. **Exact Witnesses:** Prove formally in Lean 4:
   - 4-site path $P_4$ with $B_{ij} = 2^{-|i-j|}$: $d = (15/8, 9/4, 9/4, 15/8)$ and $\omega_A(0,1,2) = 1/45 \ne 0$ (no Euclidean potential on $T\Delta_4$!).
   - 4-site ring $C_4$: $\omega_A \equiv 0$ (exact Euclidean potential!).
   - **Metric-Restored Single Kernel:** Prove that for EVERY symmetric $B$ with $d_i > 0$, $D \cdot (D^{-1} B) = B$ IS symmetric, so EVERY single row-normalized symmetric kernel IS diagonally symmetrizable (reversible / admits a $D$-weighted potential)!

### Theorem 3 — Multi-Kernel Metric-Integrability Obstruction (The Genuine New Discovery!)
Every single row-normalized symmetric kernel $A^{(r)} = D_r^{-1} B^{(r)}$ is diagonally symmetrizable ($D_r A^{(r)}$ symmetric) and satisfies Kolmogorov's multiplicative 3-cycle condition:
$$A_{ij} A_{jk} A_{ki} = A_{ik} A_{kj} A_{ji}.$$
Now consider a **positive convex mixture** of two individually reversible row-normalized symmetric kernels:
$$A = w_1 D_1^{-1} B^{(1)} + w_2 D_2^{-1} B^{(2)} \qquad (w_1, w_2 > 0).$$
1. Prove **Kolmogorov's Exact Diagonal-Symmetrizability Theorem** for positive matrices $A \in \mathbb{Q}_{>0}^{n \times n}$:
   $$\exists D = \mathrm{diag}(d_1, \dots, d_n) > 0 \text{ such that } DA = (DA)^\top \iff \forall i,j,k,\; A_{ij} A_{jk} A_{ki} = A_{ik} A_{kj} A_{ji}.$$
   (Note: over $\mathbb{Q}_{>0}$, constructive proof setting $d_i = A_{0i} / A_{i0}$ is 100% elementary and zero-Mathlib!)
2. **Exact Multi-Kernel Obstruction Theorem (Two-Kernel Breakdown!):**
   - Prove the **exact polynomial obstruction invariant** $\Delta_{ijk}(A) := A_{ij} A_{jk} A_{ki} - A_{ik} A_{kj} A_{ji}$ for a 2-kernel mixture $A = w_1 A^{(1)} + w_2 A^{(2)}$!
   - Expand $\Delta_{ijk}(w_1 A^{(1)} + w_2 A^{(2)})$ in powers of $(w_1, w_2)$: the $w_1^3$ and $w_2^3$ terms vanish IDENTICALLY by single-kernel reversibility, leaving a **pure cross-term** $w_1^2 w_2 C_{21}(i,j,k) + w_1 w_2^2 C_{12}(i,j,k)$!
   - Prove **explicitly** that even when BOTH $B^{(1)}$ and $B^{(2)}$ are strictly positive symmetric kernels (each individually reversible!), their mixture $A = w_1 D_1^{-1} B^{(1)} + w_2 D_2^{-1} B^{(2)}$ **FAILS** diagonal symmetrizability ($\Delta_{ijk}(A) \ne 0$, hence NO diagonal metric $D > 0$ exists making $DA$ symmetric, AND NO Euclidean potential exists either!).
   - Prove the **exact necessary-and-sufficient compatibility condition** for two positive symmetric kernels $B^{(1)}, B^{(2)}$ so that ALL positive mixtures $w_1 D_1^{-1} B^{(1)} + w_2 D_2^{-1} B^{(2)}$ remain diagonally symmetrizable (hint: proportional degree vectors $D_1 = \lambda D_2$, OR check if proportionality of $B^{(1)}, B^{(2)}$ on triangles is also sufficient — prove the exact dichotomy!).
   - Reproduce the exact `9/128` mixed-field witness from `AGENT_FOUNDATIONS_WHY_PEEL.md` / `verification/extensions.json`, AND prove that transpose-symmetrization $A \mapsto (A + A^\top)/2$ (or Pigouvian full-transpose charge $N + N^\top$) universally annihilates $\omega$.

### Theorem 4 — Discrete Simplex Curl Energy & Cyclic Non-Convergence (3-Site Rotational Obstruction)
Prove that for any operator $A$ with nonzero triangle curl $\omega_A(i,j,k) \ne 0$:
1. There exists an explicit closed 4-step rectangular loop (or 3-vertex simplex cycle) in $T\Delta_n$ along which the discrete line integral (work / circulation) of $A$ is strictly nonzero — proving constructively that NO differentiable potential $F$ can have $\nabla_{T\Delta} F(x) = A x$ on any open neighborhood!
2. Connect the antisymmetric skew component $K = (A - A^\top)/2$ on the 3-state simplex $T\Delta_3$ (2-dimensional!) to **pure rotation**: prove that on $T\Delta_3$, every skew-symmetric matrix $K$ satisfies $K^2 v = -\frac{1}{3} \omega_K(0,1,2)^2 \cdot c \cdot v$ (compute the EXACT rational constant!), showing that the 2D simplex curl has purely imaginary eigenvalues $\pm i \mu$ and drives exact oscillatory / cyclic instability whenever the skew curl dominates symmetric damping!

## Target Repository & Shipping Instructions
Ship directly as a clean, standalone PR to **`Foundation-0/quotient-lp-bounds`** (in a new clean folder `certificates/simplex_curl_integrability/` or `SimplexCurl/` — check the repo structure first so you don't conflict with open PRs `#19` and `#20`! Branch directly off `origin/main`, e.g. `feat/simplex-curl-integrability-lean`, so it is 100% independent and `MERGEABLE`!).
- Clone into a fresh temporary worktree `/tmp/wt_simplex_curl_lean` (NEVER dirty `$HOME/Projects/*`, and delete `/tmp/wt_simplex_curl_lean` before finishing!).
- Wrap EVERY `lake build` and `leanchecker --fresh` call in `flock /tmp/aletheia_lean_build.lock ...`!
- Run an `Audit.lean` checking ALL theorems use ONLY `propext`, `Classical.choice`, `Quot.sound` (and confirm a planted `sorry` is caught, then remove the planted `sorry`).
- Run `lake env leanchecker --fresh ...` (must exit 0).
- Include a clean `README.md` with:
  1. A **plain-English, first-principles explanation** first (zero jargon, explaining why normalizing symmetric interactions breaks reciprocity, why mixing two individually fair/reversible scales creates irreversible cyclic drift, and what the theorems rule in and out),
  2. Exact theorem statements, Lean file/declaration table, and verification commands.
- Apply `apros` discipline to ALL external prose (README, comments, PR description): NO em dashes (`—`), NO internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Track S*`, `AUDIT-*`, `Wave 1A`, `Strike 4`), NO `/home/<user>` paths, NO secrets, clear honest novelty/scope accounting.
- Push branch and open PR on `Foundation-0/quotient-lp-bounds`, plus post a brief note on the repo's Breakthrough Tracker issue `#13`.
- Write a compact `<=25`-line summary with PR URL, commit SHA, Lean theorem count, `leanchecker --fresh` exit code, axiom audit receipt, and SHA-256 hashes to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike4_simplex_curl_lean/SUMMARY_STRIKE4.md`
