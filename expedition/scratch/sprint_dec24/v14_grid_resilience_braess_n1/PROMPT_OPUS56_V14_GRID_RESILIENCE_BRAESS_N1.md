Conduct a rigorous **pure-mathematics, classical network-physics, and formal-verification** study of **Exact Algebraic Resilience, Braess Paradox, N-1 Outage Redistribution, Synchronization Cut-Set Walls, and Virtual-Inertia Stability Certificates for Power and Flow Networks**, producing a self-contained, formally verified deliverable.

## Scientific Context & Civilizational Problem
Modern electrical power grids and distributed flow networks sit at the boundary of four classical paradoxes and catastrophic failure mechanisms:
1. Adding transmission/road capacity can paradoxically **degrade** equilibrium performance or trigger an overload (**Braess's paradox** in selfish routing and in Kirchhoff-constrained AC/DC power networks).
2. A grid operating strictly inside every thermal limit can suffer a deterministic **multi-step cascading blackout** when a single line trips (**N-1 contingency failure**).
3. Replacing synchronous turbines with low-inertia power electronics creates sharp **Rate-of-Change-of-Frequency (RoCoF) and frequency-nadir walls** under sudden generation loss.
4. Lossless nonlinear phase-coupled (Kuramoto / AC swing) networks lose synchrony abruptly when net injection across a cut exceeds cut capacity or when phase differences cross $\pi/2$ and flip effective stiffness negative.

Build an **exact, sharp, constructive-plus-obstruction mathematical theory** in `Init`-only Lean 4 + exact rational arithmetic (`fractions.Fraction`) unifying all four mechanisms into one sound, tamper-tested certificate interface:

1. **Exact Thomson Energy Minimization, Rayleigh Monotonicity, and Constructive Braess Paradoxes:**
   - **Thomson's Principle & Exact Quadratic Slack:** For any finite resistance network $(G, r > 0)$ with boundary injections $p$, prove formally in `Init`-only Lean 4 that any Kirchhoff-potential flow $f_e = (v_u - v_w)/r_e$ strictly uniquely minimizes Ohmic dissipation $\sum_e r_e \tilde f_e^2$ among all feasible flows $\tilde f$ with identical node divergence:
     $$\sum_e r_e (f_e + \delta_e)^2 = \sum_e r_e f_e^2 + \sum_e r_e \delta_e^2 \quad (\text{exact algebraic slack for every divergence-free cycle flow }\delta!).$$
   - **Rayleigh Monotonicity (Why Braess CANNOT Happen in Unconstrained Linear Dissipation):** Prove exact algebraic monotonicity — lowering any edge resistance $r_e' \le r_e$ never increases minimum total dissipation.
   - **Constructive Braess Paradox #1 (Selfish Wardrop Routing):** Construct an explicit exact rational 4-node Wheatstone network (`s -> a -> t`, `s -> b -> t`, plus shortcut `a -> b`) and prove formally that adding the zero-cost shortcut strictly increases the unique Wardrop equilibrium latency for every unit of flow (exact rational witness, e.g. $3/2 \to 2$)!
   - **Constructive Braess Paradox #2 (Kirchhoff Power-Grid Thermal Overload):** Construct an explicit exact rational 4-bus DC power network with line thermal limits $C_e$ where the original network is strictly feasible under Kirchhoff's laws, yet **adding** a new positive-susceptance transmission line redistributes Kirchhoff flow so that an existing line strictly violates its thermal limit (exact rational proof showing WHY thermal/angle limits defeat Rayleigh monotonicity!).

2. **Exact N-1 Contingency Redistribution (`LODF`), Bridge-Cut Obstruction, and Deterministic Cascading Blackout Certificates:**
   - Formalize exact rational **Line Outage Distribution Factors (`LODF`)** on finite susceptance graphs via exact rank-1 Laplacian / Kirchhoff verification: given a pre-outage potential $v$ and flow $f$ and an outage of non-bridge line $\ell$, prove the exact rational post-outage conservation identity `f'_e = f_e + LODF_{e,l} * f_l` satisfies Kirchhoff's current and voltage laws on $G \setminus \{\ell\}$!
   - **Bridge-Cut Obstruction:** Prove formally that if $\ell$ is a bridge separating a cut $S$ with nonzero net injection $\sum_{i \in S} p_i \neq 0$, then **NO** finite potential $v'$ exists on $G \setminus \{\ell\}$ satisfying nodal power balance (exact algebraic impossibility!).
   - **Sound N-1 Security Certificate:** Formalize an exact rational certificate certifying that every intact line and every single non-bridge line outage stays within thermal bounds $|f'_e| \le C_e$.
   - **Constructive Cascading-Failure Certificate:** Construct an explicit exact rational network (e.g. 4–6 buses) that is **100% safe intact** (`|f_e| < C_e` on every line), yet losing ONE specified line causes line 2 to exceed $C_2$, tripping line 2 causes line 3 to exceed $C_3$, collapsing connectivity/feasibility in a verified multi-step deterministic cascade!

3. **Exact Lossless AC / Kuramoto Synchronization Cut-Set Obstruction vs Cohesion Locking Margin:**
   - **Exact Cut-Set Synchronization Impossibility (Necessary Condition):** For any network with edge couplings $K_e > 0$ and nodal injections $P_i$, since $|\sin(\theta_i - \theta_j)| \le 1$, prove formally in `Init`-only Lean 4 that for EVERY vertex subset $S \subset V$, any phase-locked equilibrium $\sum_{j} K_{ij} \sin(\theta_i - \theta_j) = P_i$ MUST satisfy:
     $$\left|\sum_{i \in S} P_i\right| \le \sum_{e \in \partial S} K_e.$$
     Thus a single violated cut $S$ is a short, sound **algebraic impossibility certificate** proving NO phase-locked state exists at ANY angles!
   - **Cohesive Locking & Positive-Definite Stiffness vs Angle-Collapse Inversion:** Formalize exact rational linearized Jacobian / small-signal stiffness on cohesive equilibria (where $\cos(\theta_i - \theta_j) = c_e > 0$ on every edge): prove the weighted Laplacian quadratic form $x^T L_c x = \sum_e c_e (x_u - x_w)^2 \ge 0$ is strictly positive definite on $\mathbf{1}^\perp$ whenever $G$ is connected (exact locking stability margin via spanning-tree Poincaré inequality over $\mathbb{Q}$!), AND construct an exact rational **stiffness-flip / saddle witness** where a single cut with $c_e < 0$ produces a direction $x \perp \mathbf{1}$ with strictly negative quadratic curvature $x^T L_c x < 0$!

4. **Exact Low-Inertia Frequency-Nadir & RoCoF Wall (Virtual-Inertia Sizing Theorem):**
   - Formalize the exact rational lumped & two-area swing dynamics $M \dot{\omega} + D \omega = -\Delta P$ (and discrete symplectic/exact rational step model + exact continuous-time algebraic bounds via rational Lyapunov/energy identities):
     - **Exact RoCoF Floor:** $|\dot{\omega}(0)| = \Delta P / M$ (independent of damping $D$ — proving formally that primary droop CANNOT cure initial RoCoF; only inertia $M$ lowers it!).
     - **Exact Steady-State Droop Drop:** $|\Delta \omega_\infty| = \Delta P / D$ (independent of inertia $M$ — proving formally that inertia CANNOT cure steady-state frequency error; only droop $D$ lowers it!).
     - **Exact Integral/Energy Frequency-Nadir Bound & Allocation Certificate:** For a second-order governor/turbine or two-area swing model (and exact rational discrete midpoint step), prove exact algebraic necessary-and-sufficient sizing bounds on $(M, D)$ to keep both $|\text{RoCoF}| \le R_{\max}$ and $|\Delta \omega_{\text{nadir}}| \le \Delta \omega_{\max}$ under step contingency $\Delta P$, plus explicit under-inertia violation witness!

5. **Sound Exact-Rational Certificate Checker (`grid_resilience_cert_checker.py`) + Adversarial Tamper Suite:**
   - Build a zero-dependency exact-rational (`int`, `fractions.Fraction`) certificate checker covering ALL four pillars (Thomson optimality, Wardrop Braess, Kirchhoff thermal Braess, N-1 security, bridge-cut impossibility, cascading blackout trace, Kuramoto cut-set impossibility, cohesive locking margin, negative-stiffness saddle, and virtual-inertia RoCoF/nadir sizing!).
   - Include at least 20 genuine certificates (all accepted) AND at least 30 adversarial tampered certificates (all rejected with exact predicted obstruction tags!) plus malformed inputs refused cleanly.
   - Prove the core algebraic checker soundness theorems directly in `Init`-only Lean 4 (and cross-check the certificate suite in Lean if compact!).

## Strict Technical & Verification Requirements
- **Deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/deliverable/`
- **Lean 4 (`Init`-ONLY — ZERO Mathlib!):**
  - Place modular `Init`-only Lean 4 project in `deliverable/lean/` matching installed toolchain (`leanprover/lean4:v4.37.1` — check `lean --version` first; match `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/deliverable/lean/lean-toolchain` and `lakefile.lean`).
  - Import **ONLY `Init`** (zero Mathlib!). Modularize cleanly under `lean/GridResilience/` so `lake build` and `leanchecker --fresh` run in seconds!
  - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
  - Include `lean/check.sh` running `lake build`, `lake env leanchecker --fresh <Module>`, AND explicit `#print axioms` covering **every single named theorem** (only `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero custom axioms). Save complete output to `deliverable/lean_replay.txt`.
  - **CRITICAL SAFETY RULE:** NEVER run `leanchecker --help`, `pkill`, or `killall`!
- **Exact Python Verification (3-Mode Parity):**
  - `deliverable/grid_resilience_cert_checker.py` and `deliverable/verify_grid_resilience.py` using stdlib exact `int` / `fractions.Fraction` only (ZERO floating point; ZERO bare `assert`s!).
  - Verify all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0 with empty stderr and byte-identical stdout, saving byte-reproducible `deliverable/receipt.json`.
- **Honest Novelty, Boundaries, & External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `deliverable/README.md`, `deliverable/FINDINGS.md` (`<=35` lines), and `deliverable/GRID_RESILIENCE_BRAESS_N1_REPORT.md`.
  - Honest `N0`/`N1` accounting (`N0`: Thomson 1848 / Rayleigh 1870, Braess 1968, Witthaut-Timme 2012 power-grid Braess, Wood-Wollenberg LODF, Dörfler-Bullo Kuramoto cut bounds, swing-equation RoCoF/droop; `N1`: unified `Init`-only Lean 4 formalization & exact rational tamper-tested certificate checker joining Kirchhoff optimality, Wardrop & thermal-grid Braess, N-1 LODF + bridge-cut + cascading blackout traces, Kuramoto cut/stiffness-flip certificates, and inertia-droop sizing walls; no `N2` claim). Explicitly state DC/lossless/lumped modeling boundaries!
  - Strict hygiene: ZERO internal IDs (`V6`..`V14`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names in ANY file inside `deliverable/`.
  - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/FINDINGS.md deliverable/GRID_RESILIENCE_BRAESS_N1_REPORT.md --dupes --strict` until `0` failures and `0` warnings!
- **Final Seal:** Remove `.lake/`, `__pycache__/`, `.pyc`, and temp files from `deliverable/`, generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS`), and verify `(cd deliverable && sha256sum -c SHA256SUMS)` passes `100% OK`.
