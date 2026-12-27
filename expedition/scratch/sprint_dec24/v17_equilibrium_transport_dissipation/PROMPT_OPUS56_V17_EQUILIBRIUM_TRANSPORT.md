# Formal Pure-Mathematics & Statistical-Physics Study: Exact Optimal Transport Duality, Detailed Balance vs Cycle-Affinity Dissipation, Discrete Gradient Flows, and Precision-Dissipation Bounds

## Mission
Build a completely self-contained, library-free (`Init`-only Lean 4.37.1, ZERO Mathlib) formalization and exact-rational certificate suite proving four foundational theorems governing **equilibrium, transport, irreversibility, and dissipative arrows of time** on finite discrete state spaces and graphs over $\mathbb{Q}$.

Every theorem must be proved over exact rational arithmetic ($\mathbb{Q}$) with zero floating-point approximations, accompanied by concrete rational witnesses on BOTH sides of every sharp boundary and explicit counterexamples to common sloppy textbook phrasings.

## Four Mathematical Pillars (Pure Mathematics & Statistical Physics over $\mathbb{Q}$)

### Pillar 1 — Exact Finite Optimal Transport Duality & Cyclical Monotonicity (Monge-Kantorovich & $W_1$)
- Formalize finite transport plans $\pi_{ij} \ge 0$ with marginals $\sum_j \pi_{ij} = a_i$ and $\sum_i \pi_{ij} = b_j$ and cost matrix $C_{ij} \in \mathbb{Q}$:
  - **Weak Duality & Complementary-Slackness Optimality Certificate:** For any dual potentials $(u, v)$ satisfying $u_i + v_j \le C_{ij}$ for all $(i,j)$, prove $\sum_{i,j} C_{ij} \pi_{ij} \ge \sum_i u_i a_i + \sum_j v_j b_j$, with equality **if and only if** every positive transport pair $\pi_{ij} > 0$ satisfies $u_i + v_j = C_{ij}$!
  - **Exact $c$-Cyclical Monotonicity Necessary & Sufficient Condition:** Prove that every optimal plan has $c$-cyclically monotone support (no negative-cost alternating cycle), and certify an exact witness where a locally greedy pairing fails optimality by a negative-cost 2-cycle / 3-cycle!
  - **Exact $W_1$ Kantorovich-Rubinstein Duality on Finite Metric Graphs:** Prove $\sum_{i,j} d(i,j)\pi_{ij} \ge \sum_i f_i (a_i - b_i)$ for every $1$-Lipschitz potential ($|f_i - f_j| \le d(i,j)$), with exact attainment witnesses.
  - **Monge Splitting Obstruction:** Prove an exact finite witness where no deterministic Monge map exists (mass MUST split across targets to achieve optimal transport, strictly beating every deterministic permutation/map!).

### Pillar 2 — Kolmogorov Cycle Criterion for Detailed Balance, Schnakenberg Cycle Affinities & Exact Algebraic Entropy Production
- Formalize finite irreducible Markov / master-equation jump rates $w_{ij} > 0$ (on symmetric support edges) and stationary distributions $\pi_i > 0$:
  - **Exact Kolmogorov Cycle Criterion (Multiplicative $H^1$ Obstruction):** Prove that positive rates satisfy detailed balance ($\pi_i w_{ij} = \pi_j w_{ji}$ for some positive $\pi$) **if and only if** every directed cycle has equal forward and reverse rate products ($\prod w_{e} = \prod w_{\bar{e}}$)! Give exact rational witnesses on BOTH sides (balanced 3-cycle and imbalanced non-equilibrium 3-cycle with nonzero cycle affinity!).
  - **Exact Rational Entropy Production Lower Bound (Algebraic / Chi-Square Dissipation Rate):** Define edge current $J_{ij} = \pi_i w_{ij} - \pi_j w_{ji}$ and traffic (activity) $A_{ij} = \pi_i w_{ij} + \pi_j w_{ji} > 0$. Using the exact rational inequality $(x - y)\ln(x/y) \ge 2(x - y)^2 / (x + y)$ (prove the exact rational quadratic dissipation functional $\Sigma_{\mathrm{alg}} = \sum_{i<j} \frac{2 J_{ij}^2}{A_{ij}} \ge 0$, AND prove the exact algebraic convexity bound $(x-y)(1 - y/x) \dots$ or rational log-bracket certifying $\Sigma_{\mathrm{alg}} \le \sigma$ strictly over $\mathbb{Q}$!):
    - Prove **$\Sigma_{\mathrm{alg}} = 0 \iff$ detailed balance ($J_{ij} = 0$ on every edge)** — exact proof that equilibrium has zero net current and zero dissipation, whereas **ANY nonzero steady-state circular current forces strictly positive dissipation $\Sigma_{\mathrm{alg}} > 0$** (impossibility of perpetual circular motion at zero dissipation!).
    - Prove **Kirchhoff Current Conservation & Cycle Decomposition:** At stationarity $\sum_j J_{ij} = 0$, every nonzero current on a finite graph decomposes into directed cycles (so a tree graph ALWAYS satisfies detailed balance — exact theorem + counterexample on the 3-cycle!).

### Pillar 3 — Discrete Gradient Flow (JKO / Proximal Step), Exact Dissipation Identity & Curl Obstruction to Gradient Structure
- Formalize exact discrete gradient flows (proximal / JKO step) on finite spaces / graphs:
  - **Exact Discrete Proximal Dissipation Identity:** For a convex (or $\lambda$-convex) energy $F$ and quadratic metric step $x_{k+1} = \arg\min_x \big(F(x) + \frac{1}{2\tau}\|x - x_k\|^2\big)$, prove the exact optimality equation $\nabla F(x_{k+1}) + \frac{1}{\tau}(x_{k+1} - x_k) = 0$ and strict monotonic energy descent $F(x_{k+1}) + \frac{1}{2\tau}\|x_{k+1} - x_k\|^2 \le F(x_k)$, with exact geometric contraction $(1 + \lambda\tau)^{-2k}$ under $\lambda$-strong convexity and **exact fixed-point halting** ($x_{k+1} = x_k \iff \nabla F(x_k) = 0$: "the flow clock halts identically at equilibrium"!).
  - **Exact Helmholtz-Hodge Gradient vs Circulation Dichotomy on Graphs:** Prove that an edge flow $J$ on a connected graph is a pure discrete gradient ($J_{uv} = \phi(v) - \phi(u)$) **if and only if** its circulation around every cycle (and every fundamental cycle of a spanning tree) is zero! Prove exact $L^2$-orthogonality between the gradient subspace and the divergence-free cycle subspace ($\langle \nabla \phi, J_{\mathrm{cyc}} \rangle = 0$), and prove the **Strict No-Periodic-Orbit Theorem for Gradient Flows**: no nontrivial closed trajectory can be realized by a strict gradient flow!
  - **Discrete Step-Size Reversal / Overshoot Wall:** Compare implicit proximal step (unconditionally dissipative for all $\tau > 0$) against explicit Euler step $x_{k+1} = x_k - \tau \nabla F(x_k)$, proving the exact sharp stability threshold $\tau < 2/L$ (exact witness where $\tau = 2/L$ oscillates forever and $\tau > 2/L$ reverses dissipation into exponential blow-up!).

### Pillar 4 — Exact Rational Precision-Dissipation Bound (Discrete Thermodynamic Uncertainty Relation) & Onsager Reciprocity
- Formalize steady-state weighted currents $J_c = \sum_{e} c_e J_e$ and linear-response transport matrices $L$ around equilibrium:
  - **Exact Rational Cauchy-Schwarz Precision-Dissipation Bound (Discrete TUR Prototype):** Define exact edge-level traffic variance proxy $V_c = \sum_{e} c_e^2 A_e$ (the exact short-time / Poissonian jump variance of edge-counting current $J_c$ in a Markov jump process!) and exact algebraic dissipation $\Sigma_{\mathrm{alg}} = \sum_{e} 2 J_e^2 / A_e$. Prove by exact rational Cauchy-Schwarz over $\mathbb{Q}$:
    $$J_c^2 \le \frac{1}{2} V_c \cdot \Sigma_{\mathrm{alg}} \quad \Longleftrightarrow \quad \frac{V_c}{J_c^2} \cdot \Sigma_{\mathrm{alg}} \ge 2$$
    with **exact equality attained** when $c_e \propto J_e / A_e$! Prove explicitly what this means: **higher current/clock precision ($J_c^2 / V_c$) requires proportionally higher dissipation $\Sigma_{\mathrm{alg}}$**, and as $\Sigma_{\mathrm{alg}} \to 0$ (approaching equilibrium), no nonzero current can maintain finite signal-to-noise!
  - **Exact Onsager Reciprocity ($L = L^\top$) from Detailed Balance & Non-Equilibrium Breakdown:** Prove that when edge conductances arise from a symmetric detailed-balance equilibrium ($\pi_i w_{ij} = \pi_j w_{ji}$), the induced linear-response conductance / Schur-complement transport matrix $L$ is **strictly symmetric ($L_{ab} = L_{ba}$) and positive semidefinite** (exact rational proof!), AND prove an explicit non-equilibrium driven 3-cycle counterexample where breaking detailed balance produces a strictly asymmetric response matrix ($L_{ab} \ne L_{ba}$)!

## Strict Engineering & Verification Requirements
1. **Directories:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/`
   - Seal final clean deliverable in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/deliverable/`
2. **Environment Constraints:**
   - Export on every shell command: `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`
   - NEVER run `pkill`, `killall`, or `leanchecker --help`.
3. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put Lean project in `deliverable/lean/` with `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.lean` (or `lakefile.toml`), `lake-manifest.json`, clean modular `EqTransport/*.lean` files, sound executable certificate checker `Checker.lean` + verified certificate suite theorems, and `check.sh`.
   - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, or warnings.
   - `check.sh` MUST run `lake build` (with `--wfail`), `leanchecker --fresh` (NEVER `--help`!), and `#print axioms` on EVERY declared theorem confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Save full output to `deliverable/lean_replay.txt`.
   - Remove `deliverable/lean/.lake/` BEFORE sealing `SHA256SUMS`!
4. **Exact-Rational Python Certificate Checker & Tamper Suite (Pure Stdlib, ZERO bare `assert`s):**
   - Write `deliverable/eq_transport_cert_checker.py` and `deliverable/verify_eq_transport.py` using ONLY Python standard library (`fractions.Fraction`, `json`, `hashlib`, etc., `0` `ast.Assert` statements!).
   - Generate `deliverable/certificates.json` covering all 4 pillars: genuine certificates (accepted by BOTH Python and the Lean kernel!), tampered certificates (rejected with exact structured fault tags matching between Python and Lean!), and malformed schema inputs (refused cleanly by Python).
   - Verify 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) byte-for-byte identical, `0` bytes stderr, saving receipt to `deliverable/receipt.json`.
   - **NO `.html` files** (CodeQL safety).
5. **External Prose & Hygiene (`apros` Gate — Mandatory):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before writing `deliverable/FINDINGS.md` (`<= 35` lines with exact theorem counts, verified Lean file:line anchors, concrete rational witnesses, honest scope/limits, and `N0`/`N1` tags), `deliverable/README.md`, and `deliverable/EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md`.
   - Enforce strict hygiene across ALL files in `deliverable/`: zero `/home/` paths, zero usernames, zero em-dashes (U+2014 `—`), zero internal tracking IDs (`V1`..`V20` word-boundary, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), zero model/vendor/CLI names, honest `N0`/`N1` attribution (zero `N2` claims).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on all 3 Markdown files until ALL THREE pass with `0 failures, 0 warnings`.
6. **Clean & Seal `SHA256SUMS`:**
   - Remove all `.lake/`, `__pycache__/`, and `.pyc` files from `deliverable/`.
   - Generate `deliverable/SHA256SUMS` (sorted relative paths, excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` passes 100% OK.
