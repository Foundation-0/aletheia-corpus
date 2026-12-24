# Task: Exact-Q / Q[i] Stochastic Packet-Drop Second-Moment & Non-Normal Jordan Transient Cliffs in Physical Feedback Systems (`aska-physical/works`)

You are executing an autonomous, CPU-only (`< 150 MiB` RAM, zero GPU, zero Lean `lake build`) exact-operator mathematical-physics strike for **`aska-physical/works`** (orthogonal physics/control pillar — zero ML hype or vocabulary smuggling!).

## Mandatory Constraints
1. **Strict Hygiene & `apros` Writing Gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY prose (`README.md`, report, PR body). Author git commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. Zero internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `CS-*`, `K-*`, `AUDIT-*`, `TANGENTIAL-*`, `P538`, `#45xx`), zero host paths (`[REDACTED_SECRET:unix_home_path]`), zero secrets, zero AI/model/vendor names, zero `Co-Authored-By` trailers in any committed file or PR body.
2. **Resource Caps:** CPU-only Python (`< 150 MiB` RAM), `GPU_RUNS=0`, `LAKE_BUILDS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`, `WEIGHTS=0`. Clone `https://github.com/aska-physical/works.git` into `$HOME/.cache/aletheia-work/works-ncs-jordan-cliff`, create branch `feat/ncs-packet-drop-jordan-cliffs` from `main`, push and open PR on `aska-physical/works`, verify CI, then `rm -rf` the clone (`CLEANUP_OK=YES`).
3. **Verification Gate:** Zero bare `assert` statements in all Python scripts/tests (use explicit `if not ...: raise RuntimeError(...)`). Verify EVERY Python script under all 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Run `$HOME/.local/bin/aletheia audit-check <pr_subdir> --safety-scan` and verify `PASS` (`0` findings).

## Local Context to Inspect First (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential_phys_wilkinson_receipt.txt` (to match `aska-physical/works` PR `#44` directory structure, conventions, and IEEE 14/30/57 + Kuramoto + orbital setups cleanly without file conflicts!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml09_looped_quant_receipt.txt` (bare non-normal Jordan / damped operator mechanics)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml11_neurips26_audits_receipt.txt` (bare second-moment Bernoulli drop spectral radius & optimal gain clamp)

## Scientific Objectives (Exact-Q / Q[i] Theorems, Honest Counterexamples & Multi-Domain Physics Verification)
Strip networked feedback control with Bernoulli sensor/packet loss and non-normal transient dynamics to exact Kronecker / Lyapunov / $\mathbb{Q}[i]$ operators, and test across three physical systems:

1. **Exact Mean-Square Stability vs Mean Stability Boundary (Generalized Open-Loop Drift $F$ + Bernoulli Feedback $B$):**
   - Consider discrete-time linear feedback under i.i.d. Bernoulli packet reception $\xi_t \in \{0, 1\}$, $\mathbb{P}(\xi_t = 1) = 1 - p$:
     $$x_{t+1} = (F + s \xi_t K) x_t,$$
     where $F$ is the open-loop physical step matrix (e.g., inertial Kuramoto swing step, RLC/Josephson cavity step, or Clohessy–Wiltshire orbital step), $K$ is the nominal feedback increment, and $s > 0$ is the missing-packet compensation gain (e.g., unbiased $s = 1/(1-p)$ vs fixed $s = 1$ vs variance-optimal $s^*$).
   - Prove exact closed-form / exact-$\mathbb{Q}$ (`fractions.Fraction`) and exact-$\mathbb{Q}[i]$ (exact Gaussian rational pairs `(Fraction, Fraction)`):
     - Exact second-moment operator $\mathcal{L}_2(P) = p F P F^\dagger + (1 - p)(F + s K) P (F + s K)^\dagger$, i.e. Kronecker matrix $M_2(p, s) = p (F \otimes \bar F) + (1 - p)((F + s K) \otimes \overline{F + s K})$.
     - Exact scalar/diagonal reduction $\rho_2(\lambda_F, \lambda_K; p, s) = p |\lambda_F|^2 + (1 - p)|\lambda_F + s\lambda_K|^2$, yielding:
       - Exact unbiased-compensation ($s = 1/(1-p)$) mean-square ceiling $p_{\max}$ where mean-stable dynamics ($\rho(\mathbb{E}[A_t]) < 1$) strictly diverge in mean-square ($\rho_2 > 1$).
       - **Exact Variance-Optimal Gain $s^*(p)$ Theorem:** Closed-form optimal gain minimizing $\rho_2$ for each mode AND exact minimax / Lyapunov optimal $s^*$ across multi-mode spectra (explicitly proving when $s = 1/(1-p)$ is strictly worse than damped $s^* < 1/(1-p)$ AND constructing honest counterexamples where $s = 1$ is too weak when $F$ is open-loop unstable $|\lambda_F| > 1$!).

2. **Non-Normal Jordan Block + Packet-Drop Interaction (Asymptotic Spectral Radius vs Finite-Time Burst):**
   - Examine critically damped / coalescing eigenvalues (non-normal $2\times 2$ and $3\times 3$ Jordan blocks in inertial Kuramoto swing damping and resonant RLC/Josephson circuits):
     - Prove explicitly (and verify via exact-$\mathbb{Q}$ Kronecker powers!) the exact separation:
       - **Asymptotic theorem:** Does an upper-triangular Jordan perturbation $\gamma N$ change $\rho(M_2)$ when $F$ and $K$ share the triangular basis? Prove exact invariance (`0` shift in $\rho(M_2)$) when upper-triangularly compatible, **AND** construct explicit minimal non-commuting feedback counterexamples ($FK \ne KF$) where non-normal coupling **DOES** strictly shift $\rho(M_2)$ and drops $p_{\max}$ below the diagonal-eigenvalue prediction!
       - **Finite-time transient theorem:** Compute the exact discrete transient amplification envelope $\mathbb{E}\|x_t\|^2$ vs $t$, showing exact polynomial/cubic transient bursts even inside the mean-square stable region $\rho(M_2) < 1$, and how variance-damped $s^*$ shrinks peak transient energy.

3. **Three Concrete Physical Testbeds (CPU-Only Exact-Q + Multi-Seed Out-of-Sample Monte Carlo, `< 150 MiB` RAM):**
   - **Testbed A — IEEE 14 / 30 / 57 Kron-Reduced Kuramoto Swing Network with PMU Packet Drops:** Discretized damped swing dynamics with wide-area damping feedback under packet drop $p \in [0, 0.5]$ + quantized PMU telemetry (`FP16`/`INT8`/`INT4`); compare naive unbiased $s = 1/(1-p)$, fixed $s = 1$, and exact variance-damped $s^*$ across `>= 20` seeds and matched randomized-topology nulls.
   - **Testbed B — Exact-$\mathbb{Q}[i]$ Superconducting RLC / Josephson-Shunt Cavity Readout Feedback:** Exact Gaussian-rational admittance/scattering discretization with stochastic measurement dropouts; exact Lyapunov/Kronecker second-moment boundary vs Monte Carlo survival.
   - **Testbed C — 3D/6D Clohessy–Wiltshire Orbital Rendezvous Covariance under Sensor Blackouts + Quantized Telemetry:** Couple Bernoulli blackout rate $p$ with `FP16`/`FP32` covariance storage (comparing isotropic inflation vs principal-axis factored storage under missed updates).

4. **Mandatory Recursive "Why?" Peeling to Physical Bedrock & Unlock Horizon:**
   - Include a dedicated section in `ANALYSIS.md` peeling *"Why?"* down to physical/mathematical bedrock (non-commutativity of expectation and quadratic energy / Jensen gap $\mathbb{E}[A^\dagger A] - \mathbb{E}[A]^\dagger \mathbb{E}[A] = \operatorname{Var}(A) \succeq 0$, non-normal pseudospectrum, and Nyquist/Shannon observation-rate limit), explicitly including `BEDROCK_MARKER: YES`.

## Repository Packaging & Shipping (`aska-physical/works`)
1. Inspect `aska-physical/works` layout (including recent PR `#44` style) and add a completely disjoint self-contained study directory (no overlap with PR `#44` files!) on branch `feat/ncs-packet-drop-jordan-cliffs`.
2. Include `README.md` (`apros` voice, honest `N0`/`N1` tags, exact tables & formulas), `ANALYSIS.md` (`BEDROCK_MARKER: YES`), standalone exact-$\mathbb{Q}$/$\mathbb{Q}[i]$ + Monte Carlo verification scripts, and compact deterministic summary JSON.
3. Verify `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s) and `$HOME/.local/bin/aletheia audit-check <dir> --safety-scan` (`PASS`, `0` findings).
4. Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`), push, open PR on `aska-physical/works` via `gh pr create --body-file - <<'EOF'` (`apros` voice), check CI status, and `rm -rf $HOME/.cache/aletheia-work/works-ncs-jordan-cliff` (`CLEANUP_OK=YES`).

## Compact Receipt (Mandatory)
Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential02_ncs_jordan_receipt.txt` containing:
- `PR_URL`, `BRANCH`, `COMMIT_SHA`, `CI_STATUS`
- Exact theorem & counterexample numbers (mean-stable/MS-unstable witness, non-commuting $FK \ne KF$ $p_{\max}$ drop, IEEE/Kuramoto, $\mathbb{Q}[i]$ cavity, and CW orbital summary)
- `VERIFY_3X_I=PASS`, `AUDIT_CHECK=PASS`, `SAFETY_SCAN=PASS (0 findings)`, `BEDROCK_MARKER=YES`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`
