# Pure-Math & Mathematical Biology Formalization: Epidemic Thresholds, Targeted Immunization Cuts, Eigen Error Catastrophe, and Autocatalytic Hypercycle Persistence

## Scope & Intellectual Mission
Produce a self-contained, exact-algebraic, Lean 4 (`Init`-only) formalized study and exact-rational certificate checker unifying four foundational civilizational laws of epidemiology, molecular evolution, and chemical reaction networks over $\mathbb{Q}$:

### Pillar 1 — Next-Generation Spectral Threshold ($R_0$), Collatz-Wielandt Extinction/Outbreak Certificates, and Targeted Immunization Superiority
- Formalize finite multi-group compartmental transmission via nonnegative rational next-generation matrices $K \in \mathbb{Q}_{\ge 0}^{n \times n}$:
  - Prove the exact **Collatz-Wielandt / Perron-Frobenius certification theorems** over $\mathbb{Q}$:
    - **Extinction certificate:** If there exists a strictly positive weight vector $v \in \mathbb{Q}_{>0}^n$ and contraction factor $\gamma \in [0, 1)$ with $K^\top v \le \gamma v$ (componentwise), then every nonnegative infection vector $x_0 \ge 0$ satisfies $v^\top (K^t x_0) \le \gamma^t (v^\top x_0)$ for all $t \ge 0$ (exact geometric extinction, spectral radius $\rho(K) \le \gamma < 1$).
    - **Outbreak certificate:** If there exists $w \in \mathbb{Q}_{>0}^n$ and $\lambda > 1$ with $K w \ge \lambda w$, then $K^t w \ge \lambda^t w$ for all $t \ge 0$ (exact geometric outbreak growth, $\rho(K) \ge \lambda > 1$).
  - Prove the **Exact Herd-Immunity & Targeted Immunization Superiority Theorem**:
    - Under uniform immunization fraction $p$, the residual matrix $(1 - p) K$ is strictly contractive iff $p > 1 - 1/\rho(K)$ (sharp exact threshold $p_c = 1 - 1/R_0$).
    - Under heterogeneous contact networks (e.g., exact rational core-periphery / star / block-degree contact matrices), prove **strict targeted-immunization dominance**: immunizing a smaller total population fraction concentrated on high-degree hubs reduces the effective spectral radius below $1$ at strictly lower total dose budget than uniform immunization ($p_{\text{targeted}} < 1 - 1/R_0$), AND prove an exact dual **minimum-dose lower bound** via nonnegative left/right witness vectors so no immunization allocation below the certificate floor can bring $\rho(D K) < 1$!

### Pillar 2 — Nonlinear SIS Global Lyapunov Stability, Discrete SIR Conservation, and Herd-Immunity Overshoot Wall
- Formalize exact discrete-time and algebraic invariant laws for nonlinear epidemic dynamics over $\mathbb{Q}$:
  - **SIS Endemic Threshold & Exact Contraction:** For the heterogeneous discrete-time SIS map $x_{t+1} = F(x_t)$ (and homogeneous $x_{t+1} = (1 - \gamma) x_t + \beta (1 - x_t) x_t$ with $R_0 = \beta/\gamma$): prove exact disease-free global stability iff $R_0 \le 1$, exact positive endemic fixed point $x^* = 1 - 1/R_0$ for $R_0 > 1$, and exact monotonicity/invariant box preserving $x_t \in [0, 1]^n$.
  - **SIR Exact Conservation & Herd-Immunity Overshoot Theorem:** For the exact discrete-time / rational-bracketed SIR dynamics ($S + I + R = 1$, $S$ strictly decreasing while $I > 0$, $R_0 S_0 > 1$): prove that when the epidemic reaches peak prevalence at $S_{\text{peak}} = 1/R_0$, the infected pool is strictly positive ($I_{\text{peak}} > 0$), forcing **inevitable overshoot past the herd-immunity threshold**: the final susceptible fraction satisfies $S_\infty < 1/R_0$ by an exact provable positive margin (with exact rational witnesses and upper/lower brackets on both $I_{\text{peak}}$ and overshoot $1/R_0 - S_\infty$, plus exact optimal timed non-pharmaceutical intervention minimizing overshoot!).

### Pillar 3 — Eigen Quasispecies Error Catastrophe & Lethal-Mutagenesis Wall
- Formalize the exact **Eigen mutation-selection operator** over $\mathbb{Q}$ for both the sharp-peak master sequence (length $L$, per-site copying fidelity $q \in (0, 1)$, error-free copy probability $Q = q^L$, master fitness $A_0 > A_1 > 0$) and exact finite Hamming-shell quasispecies matrices:
  - Prove the **Exact Eigen Error Threshold Theorem**:
    - The master-sequence equilibrium concentration $x_0^* = \frac{Q A_0 - A_1}{A_0 - A_1}$ is strictly positive **if and only if** $Q A_0 > A_1$ (equivalently $q^L > A_1 / A_0$).
    - Prove the **Lethal-Mutagenesis / Error-Catastrophe Phase Transition**: at and below $Q A_0 \le A_1$, the master sequence is driven to zero (delocalized uniformly across sequence space — exact rational Lyapunov proof of extinction in the master-vs-cloud system, plus exact rational finite-shell witness where a tiny increase in mutation rate collapses master concentration!).
  - Prove the **Exact Sequence-Length Ceiling (Eigen's Paradox)**: at fixed copying fidelity $q < 1$ and finite fitness superiority $\sigma = A_0 / A_1 > 1$, there is an exact maximum maintainable genome length $L_{\max}$ (exact integer inequality $q^{L} > 1/\sigma \iff L \le L_{\max}$, certified over $\mathbb{Q}$ with zero floating-point logs!), proving why longer genomes cannot evolve without first raising replication fidelity!

### Pillar 4 — Reflexively Autocatalytic Sets (RAF) & Hypercycle Parasite-Takeover vs Compartmentalization Rescue
- Formalize **finite Reflexively Autocatalytic and Food-generated (RAF) reaction systems** $(X, F, R, C)$:
  - Prove the exact **Monotone Fixed-Point Characterization**: the iterative pruning operator terminates in $\le |R|$ steps at the unique maximal RAF subset (exact membership proof!), and returns $\emptyset$ **if and only if** every nonempty subset has an ungenerated reactant or uncatalyzed reaction (exact finite obstruction witness!).
- Formalize the **Eigen-Schuster Cooperative Hypercycle vs Selfish Parasite** and **Compartmentalized Group-Selection Rescue (Exact Price-Equation / Simpson-Paradox Inequality)**:
  - Prove **Uncompartmentalized Parasite Takeover**: in a well-mixed population where cooperator $C$ catalyzes replication at rate $a$ while selfish parasite $P$ receives catalysis at rate $b > a$ without reciprocating, the ratio $P/C$ grows strictly monotonically to $\infty$ (cooperator fraction collapses to $0$, killing the catalytic cycle!).
  - Prove **Exact Compartmentalization Rescue Threshold (Multilevel Selection / Price Equation over $\mathbb{Q}$):** When replicators are partitioned into finite compartments/vesicles with variance in cooperator fraction $\operatorname{Var}(p_g) > 0$, global cooperator fraction strictly increases in one growth-and-division cycle **if and only if** between-compartment covariance exceeds within-compartment parasite advantage:
    $$\operatorname{Cov}(W_g, p_g) > \mathbb{E}[W_g \cdot |\Delta p_g^{\text{within}}|]$$
    Give exact rational witnesses on BOTH sides of this exact compartmentalization threshold (one where variance is too low and parasites still win; one where compartment variance crosses the threshold and cooperators strictly expand globally despite losing inside EVERY single mixed compartment — exact algebraic Simpson's paradox!).

## Strict Engineering & Verification Requirements
1. **Working & Deliverable Directory:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v16_epidemic_error_threshold/`
   - Seal final clean deliverable inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v16_epidemic_error_threshold/deliverable/`
2. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put Lean project in `deliverable/lean/` with `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.lean` (or `lakefile.toml`), `lake-manifest.json`, modular `BioThreshold/*.lean` files, a sound executable certificate checker `Checker.lean` + verified certificate suite theorems, and `check.sh`.
   - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, or warnings.
   - `check.sh` MUST run `lake build`, `leanchecker --fresh` (NEVER `leanchecker --help`!), and `#print axioms` on EVERY declared theorem confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Save full output to `deliverable/lean_replay.txt`.
   - Remove `.lake/` from `deliverable/lean/` BEFORE sealing `SHA256SUMS`!
3. **Exact-Rational Python Certificate Checker & Tamper Suite (Pure Stdlib, ZERO bare `assert`s):**
   - Write `deliverable/bio_threshold_cert_checker.py` and `deliverable/verify_bio_threshold.py` using ONLY Python standard library (`fractions.Fraction`, `json`, `hashlib`, etc., zero `ast.Assert` statements!).
   - Generate `deliverable/certificates.json` covering all 4 pillars: genuine certificates (accepted by BOTH Python and the Lean kernel!), tampered certificates (rejected with exact structured fault tags by BOTH Python and Lean!), and malformed schema inputs (refused cleanly).
   - Verify 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) byte-for-byte identical, zero stderr, saving receipt to `deliverable/receipt.json`.
   - **NO `.html` files** (CodeQL safety).
4. **External Prose & Hygiene (`apros` gate):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `FINDINGS.md`, `README.md`, and `EPIDEMIC_ERROR_THRESHOLD_REPORT.md`.
   - Zero internal project IDs (`V1`..`V20`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`), zero `/home/` paths, zero usernames, zero em-dashes (U+2014 `—`), zero model/vendor/CLI names, honest `N0`/`N1` novelty accounting (classical Perron-Frobenius/SIR/Eigen/RAF/Price results are `N0`; unified `Init`-only Lean 4 formalization + kernel-verified certificate format is `N1`; zero `N2` claims).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on all 3 Markdown files and fix until `0 failures, 0 warnings`.
5. **Seal Checksums:**
   - Remove all `__pycache__/`, `.pyc`, and `.lake/` directories from `deliverable/`.
   - Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (except `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` passes 100% OK.
   - Keep `deliverable/FINDINGS.md` crisp (`<=35` lines) with exact theorem counts, Lean line anchors, concrete rational witness numbers, honest boundaries, and novelty tags.
