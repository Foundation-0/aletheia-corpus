# Task: Compile Pure-`Init` Lean 4.36.0 Formalization of `LPI-421` (`Foundation-0/continuum#103`) + `I3` Witness Verification

## Scope & Strict Guardrails
- **100% PURE-`Init` LEAN 4.36.0 FORMAL VERIFICATION ONLY** (zero ML/RL/inference/WSP!).
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`).**
- **DO NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/continuum/` OR `ship_work/continuum_draft/`** (another worker is currently updating `continuum_draft`!). Build your clean, standalone Pure-`Init` Lean 4.36.0 Lake package strictly inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/lean4_pr101/`
- Wrap EVERY `lake build` and `leanchecker` invocation with:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 -- <cmd>`
- Keep `PYTHONDONTWRITEBYTECODE=1`, zero `__pycache__`, `WEIGHTS=0`, zero `[REDACTED_SECRET:unix_home_path]` strings in `.lean` or `.md` files.

## Primary Inputs (Read Verbatim First)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_a_opus56/LEAN4_BLUEPRINT_PR101.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_a_opus56/OPUS56_LPI421_TRACK_A_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_b_astra/ASTRA_LPI421_TRACK_B_REPORT.md` (Section `S0` ONLY — specifically the exact 4D nonnegative-weight rational pole theorem: `a = x - u`, `b = y + 4*u`, `c = x + y + u`, `m_0^2 = c / (beta*(3*x+y+u))`, `m_2^2 = -2*c / (beta*(y+4*u))`, opposite signs whenever `x,y,u >= 0`, `y + 4*u > 0`, `beta != 0`!)
4. Inspect one existing Pure-`Init` Lean 4.36.0 `lakefile.toml` / `lean-toolchain` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/continuum/` (READ-ONLY!) so our package matches `Foundation-0/continuum`'s exact Lean 4.36.0 CI toolchain (`leanprover/lean4:v4.36.0`, zero Mathlib dependency, Pure-`Init`!).

## Required Pure-`Init` Lean 4.36.0 Modules to Build & Certify
Build a clean, modular, Pure-`Init` (zero Mathlib, zero `sorry`, zero custom axioms!) Lean 4.36.0 package `EntropicMadelung` inside `lean4_pr101/` formalizing ALL provable algebraic/finite-state pillars from `LEAN4_BLUEPRINT_PR101.md` + the general 4D $(x,y,u)$ pole sign theorem:

1. **`EntropicMadelung/AuxiliaryAction.lean`:**
   - Exact finite-matrix / algebraic auxiliary-action substitution identity: when $H(I+X) = I$, $\operatorname{Tr}(-H + I - HX) = 0$ identically, whereas the $(H-I)X$ variant leaves exact nonzero residual $\operatorname{Tr}(X)$ (proved constructively over any commutative ring / exact rational matrices!).
   - Explicit Culver real-matrix-log counterexample structure: $\det(\operatorname{diag}(-1,-2)) = 2 > 0$ yet $\operatorname{diag}(-1,-2)$ has distinct negative real eigenvalues (`-1 ≠ -2`, both `< 0`), proving $\det > 0$ does not imply positive definiteness; plus exact constructive verification that $R = \begin{pmatrix}0 & -1\\1 & 0\end{pmatrix}$ satisfies $R^2 = -I_2$ (showing `-I_2` sits on a real rotation one-parameter subgroup unlike `diag(-1,-2)`).

2. **`EntropicMadelung/QuadraticInstability.lean` (Exact Algebraic 4D No-Go Theorem!):**
   - Pure-`Init` exact rational/field/ordered-ring theorem for the 4D quadratic curvature reduction $a = x - u$, $b = y + 4u$, $c = x + y + u$:
     - Prove $3a + b = 3x + y + u$ identically.
     - Prove for ALL nonnegative weights $x, y, u \ge 0$ with $y + 4u > 0$: $c > 0$, $b > 0$, $3a + b > 0$, and therefore for EVERY $\beta \neq 0$, the gauge-invariant pole product
       $$m_0^2 \cdot m_2^2 = \frac{c}{\beta(3a+b)} \cdot \left(-\frac{2c}{\beta b}\right) = -\frac{2c^2}{\beta^2 b (3a+b)} < 0$$
       is **strictly negative** — proving constructively that $m_0^2$ and $m_2^2$ ALWAYS have opposite signs regardless of the sign of $\beta$!
     - Instantiate explicitly for:
       (i) Bianconi's unweighted 3-block vacuum action $(x,y,u) = (1,1,1)$: $c=3, a=0, b=5, 3a+b=5$, $m_0^2 = 3/(5\beta)$, $m_2^2 = -6/(5\beta) = -2 m_0^2$,
       (ii) The $4\times 4$ Ricci model $(x,y,u) = (0,1,0)$: $c=1, a=0, b=1, 3a+b=1$, $m_0^2 = 1/\beta$, $m_2^2 = -2/\beta = -2 m_0^2$,
       (iii) Pure scalar $f(R)$ escape ($y = u = 0, x > 0 \implies b = 0$, spin-2 pole decouples!).

3. **`EntropicMadelung/RotatingHorizon.lean`:**
   - Exact algebraic first-order inner-horizon perturbation theorem: given $\Delta_0(r_0) = 0, \Delta_0'(r_0) \neq 0$, exact linear expansion of $\Delta_0(r_0 + \epsilon) + s \Delta_2(r_0 + \epsilon) = 0$ gives the unique leading root shift $\delta r = -s \Delta_2(r_0)/\Delta_0'(r_0)$ and preserves nonzero leading slope $\Delta_0'(r_0) \neq 0$.
   - Exact discrete/polynomial odd-multiplicity theorem: for a polynomial $\Delta$ with $\Delta(0) > 0$, a simple outer root $r_+$, and a single inner root $r_- \in (0, r_+)$ with $\Delta < 0$ on $(r_-, r_+)$ and $\Delta > 0$ on $(0, r_-)$, the multiplicity of $r_-$ MUST be odd (cannot be a double root `2`, so any degenerate inner root has multiplicity $\ge 3$!).

4. **`EntropicMadelung/FiniteResolutionEquilibrium.lean`:**
   - **Discrete Mori–Zwanzig Identity (ZERO axioms!):** For ANY linear endomorphisms $U, \Pi, Q$ of an additive monoid/ring with $\Pi + Q = 1$, prove by exact induction for ALL $t : \mathbb{N}$:
     $$\Pi U^{t+1} = \sum_{s=0}^{t} \Pi U (Q U)^s \Pi U^{t-s} + \Pi U (Q U)^t Q$$
   - **Finite-Space Coarse-Graining & `P11` Commutator Telescope:** Formalize finite-state permutation invariance, exact telescoping bound for $(\pi \Phi)^T - \Phi_{\mathrm{macro}}^T \pi$ in terms of the single-step commutator defect $R = \pi \Phi - \Phi_{\mathrm{macro}} \pi$ (exact discrete algebraic `P11` bridge!), nested-projection tower $\Pi_2 \Pi_1 = \Pi_2 = \Pi_1 \Pi_2$ (exact Pythagorean inner-product/variance decomposition $\|f - \Pi_2 f\|^2 = \|f - \Pi_1 f\|^2 + \|\Pi_1 f - \Pi_2 f\|^2$ in Pure-`Init` exact arithmetic!), and time-reversal symmetry (if $J^2 = 1$, $J \Phi = \Phi^{-1} J$, $J \Pi = \Pi J$, $J \mu_0 = \mu_0$, then resolved observables are even in $t$!).
   - **GENERIC / Symmetric Gradient-Flow Obstruction:** Pure-`Init` finite-dimensional algebraic proof that if $M$ is symmetric positive-semidefinite ($v^\top M v \ge 0$) and $S(x_{k+1}) - S(x_k) \ge \langle \nabla S, M \nabla S \rangle$ with strictly positive drift, no non-constant periodic orbit exists; AND if $L^\top = -L, M \succeq 0$ satisfy the GENERIC degeneracy $L \nabla S = 0$ and $M \nabla E = 0$, then $\langle \nabla E, L \nabla E + M \nabla S \rangle = 0$ (exact energy invariance) and $\langle \nabla S, L \nabla E + M \nabla S \rangle = \langle \nabla S, M \nabla S \rangle \ge 0$ (exact entropy monotonicity)!
   - **Exact-Variation Free-Period Obstruction:** On a cycle graph / discrete circle $\mathbb{Z}/N\mathbb{Z}$, adding an exact 1-form $\delta \theta(i+1) - \delta \theta(i)$ leaves the winding sum $\sum_{i=0}^{N-1} \omega_i$ identically invariant (`= 0` change!), proving exact local variations cannot fix topological winding numbers!

## Mandatory Verification (ALL MUST PASS!)
1. `lake build --wfail` (under `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300`) -> `RC=0`, ZERO warnings, ZERO `sorry`.
2. `leanchecker --fresh` on the compiled root module `EntropicMadelung` -> `RC=0`!
3. `#print axioms` audit across EVERY theorem -> strictly `[]` (or subset of `{propext, Classical.choice, Quot.sound}` — aim for `[]` pure constructive wherever possible; **ZERO `sorryAx` or custom axioms**!).
4. Run our newly hardened Aletheia **`claims-lock`** with `--satisfiable-hypotheses lean` (from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` via `PYTHONPATH=... python3 -B -m aletheia`) over `lean4_pr101/EntropicMadelung` -> include clean non-vacuous `_satisfiable_witness` companions where required so **100% of theorems pass `aletheia` Invariant `I3` in real `lean` mode (`RC=0`, ZERO vacuous hypotheses!)**!
5. Write `SHA256SUMS` inside `lean4_pr101/`.

## Required Deliverable
Write a crisp, verifiable technical report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/lean4_pr101/OPUS56_LEAN4_PR101_REPORT.md`
Start line 1 with `# VERDICT: PASS_LEAN4_CERTIFIED` (or `# VERDICT: BLOCKED`). Include:
- Exact theorem count per module, exact `#print axioms` breakdown (`[]` count vs standard-axiom count, `0 sorryAx`),
- Exact `lake build --wfail`, `leanchecker --fresh`, and hardened `aletheia --satisfiable-hypotheses lean` receipts,
- Exact file list + `SHA256SUMS` ready to copy cleanly into `Foundation-0/continuum#103`, `gravity`, `physics0`, `definition`, and `math0`.
