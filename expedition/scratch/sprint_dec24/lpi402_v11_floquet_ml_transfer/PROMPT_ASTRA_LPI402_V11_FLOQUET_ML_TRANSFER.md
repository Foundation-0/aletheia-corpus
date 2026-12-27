Execute a rigorous **Stage-2 Exact-Operator Transfer Study into Machine Learning, Optimization, and Sequence Dynamics** from the formally verified pure-mathematics/physics operator study at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v11_floquet_gyroscopic_escape/deliverable/` (read `FINDINGS.md` and `FLOQUET_GYROSCOPIC_ESCAPE_REPORT.md` as source operator definitions ONLY; do NOT modify any file there and do NOT cite local filesystem paths or internal shorthand in your deliverable).

## Source Exact Operators (Verified Pure-Math Map to Transfer — ZERO Vocabulary Smuggling!)
The companion pure-mathematics study proved four exact structural operator laws:
1. **Non-Commuting Floquet / Alternating-Focus Stabilization & Commutator Floor:**
   - Two individually unstable $2\times 2$ operators $A, B$ can yield a strictly Schur-stable period map $BA$ with exact quadratic contraction (`BA^T P BA = (9/16) P`); under area preservation, `(tr(A)^2 - 4)(4 - tr(AB)^2) <= -4 det[A, B]`; alternating focusing window `(1-r)^2 <= r k < 1 + r^2`; and commuting diagonal maps can still escape when non-unimodular (`diag(2, 1/4)`, `diag(1/4, 2)`).
2. **Gyroscopic Stabilization, Merkin Stationary-Damping Destabilization, & Rotating-Damper Cure:**
   - Skew-symmetric coupling $g$ stabilizes two statically unstable directions $(a, b)$ iff $ab > 0$, $q = g^2 - a - b > 0$, $q^2 > 4ab$; adding ANY ordinary stationary damping $D > 0$ destroys stability (`dissipation_destroys`); **letting the damper co-rotate at rate $w$ makes all orbits settle asymptotically iff `k + g w + w^2 < 0`** (`turning_damper_iff`, witness `k = 1, g = 3, w = -3/2`)!
3. **Pulsed Driving Convexity Obstruction vs Saturating Escape:**
   - Pulsing never beats constant driving iff the hazard/cost is convex (`no_pulse_iff_convex`, quadratic slack = curvature $\times$ variance), whereas a strictly concave/saturating cost $j/(1+j)$ with peak $J$ achieves exact optimal duty-cycled gain $(1+J)/(1+j_0)$!
4. **Dynamic Switching Beyond Static Equilibrium vs Work Cost Floor:**
   - Periodic parameter oscillation beats static equilibrium ceilings only when paying strictly positive switching/affinity work (zero-cost switching cannot beat the static optimum under distinct energies).

## Stage-2 ML / Optimization / Sequence-Model Research Mandate (Adversarial, Preregistered, Honest!)
Test **THREE concrete exact-operator transfers** in ML optimization and sequence modeling under **strict matched compute/parameter budgets**, **16 paired seeds**, **strong classical baselines (steelman every baseline!)**, and a **focused preregistered primary Holm family (`<= 16` tests total, $\alpha = 0.05$)** — explicitly reporting BOTH what **SURVIVES** AND what gets **FALSIFIED**:

### Pillar 1 — Alternating Non-Commuting / Alternating-Focus Recurrence & Step-Size Cycling (Floquet ML Transfer)
- **Hypothesis vs Falsifier:** Does a Floquet alternating-step linear/nonlinear state-space recurrence (or alternating-step gradient/momentum schedule operating inside the exact focusing window `(1-r)^2 <= r k < 1 + r^2`, or alternating two individually expansive layers/step sizes whose period map is Schur-contractive) outperform:
  - Matched static Schur-stable diagonal SSM / matched constant step-size GD / matched Nesterov momentum / matched Polyak heavy-ball on:
    - (1a) **Ill-conditioned multi-scale long-horizon tracking & regression** (condition number $\kappa \in \{16, 64, 256\}$);
    - (1b) **Step-size/stability edge stress** (where single-step rates exceed static stability yet alternating steps stay bounded).
  - **Honest Null / Falsifier Check:** Explicitly test whether optimal static Chebyshev / tuned Polyak / tuned diagonal SSM still beats alternating steps on well-specified stationary tasks!

### Pillar 2 — Merkin Stationary-Damping Trap vs Co-Rotating Damper (`k + g w + w^2 < 0`) in Minimax / Saddle-Point Optimization & Skew-Recurrent Sequence Models
- **Hypothesis vs Falsifier:** Bilinear / indefinite minimax games $\min_x \max_y L(x, y)$ (the exact algebraic backbone of adversarial training, GANs, primal-dual RL/Lagrangians, and skew-coupled oscillatory SSMs!) have indefinite stiffness (`k > 0` unstable radial direction!) coupled by skew-symmetric gradient interaction $J = \begin{pmatrix}0 & g\\ -g & 0\end{pmatrix}$:
  - Test **exact Merkin destabilization in ML optimization:** show quantitatively AND prove in `Init`-only Lean 4 that adding standard isotropic weight decay / stationary damping (`-\gamma \theta`) to a gyroscopically stabilized indefinite saddle/oscillator **accelerates divergence** (or fails to stabilize inside the Merkin regime)!
  - Test the **Co-Rotating / Phase-Shifted Damper Optimizer** (`k + g w + w^2 < 0` translated into an exact discrete skew-coupled update rule!) head-to-head against **ALL strong classical minimax baselines**:
    1. Simultaneous GDA (undamped & weight-decayed);
    2. **Extragradient (Korpelevich)**;
    3. **Optimistic GDA (OGDA)**;
    4. **Hamiltonian Gradient Descent (HGD) / Consensus Optimization**!
  - Match **exact gradient evaluations per iteration** (`2x` gradient cost for Extragradient/HGD properly accounted in equal-gradient-eval AND equal-step panels!). Measure convergence rate, contraction radius, noisy-gradient robustness across 16 paired seeds, and exact boundary where the rotating damper beats OR loses to Extragradient / OGDA / HGD!

### Pillar 3 — Convex-vs-Saturating Schedule Pulsing Law in Training & Inference Budgeting
- **Hypothesis vs Falsifier:** Translate `no_pulse_iff_convex` & `saturation_escape` directly into an exact law for **pulsed learning-rate / batch-size / compute-budget allocation across training steps or inference queries**:
  - **Convex-Cost Regime (Falsification of Naive Pulsing):** Prove formally and confirm across 16 seeds that on convex quadratic / strongly-convex risk objectives at fixed average step-size / FLOP budget, ANY pulsed/cyclical schedule incurs strictly nonnegative variance excess (`curvature * variance`) and CANNOT beat the optimal constant schedule!
  - **Saturating / Concave-Utility Regime (Constructive Escape):** On a saturating-return / thresholded-progress objective (e.g., escaping flat plateaus / saturating per-step information gain $u(b) = b/(1+b)$ or multi-task compute routing with saturating accuracy-vs-depth curves), prove & verify across 16 seeds that optimal duty-cycled pulsing (`duty = (j0*(1+J))/...`) beats uniform allocation at matched average FLOP/step budget — AND verify the exact analytical upper bound `(1+J)/(1+j0)`!

## Strict Technical & Verification Requirements
- **Deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi402_v11_floquet_ml_transfer/deliverable/`
- **Preregistration FIRST:** Write `deliverable/PREREGISTRATION.json` + `deliverable/PREREGISTRATION.sha256` BEFORE running experiments, locking all 16 seeds, exact matched budgets, baselines, kill gates, and the focused primary Holm family (`<= 16` tests, two-sided exact paired seed sign test across 16 seeds, $\alpha = 0.05$).
- **Lean 4 (`Init`-ONLY — ZERO Mathlib!):**
  - Place in `deliverable/lean/` matching installed Lean toolchain (`leanprover/lean4:v4.37.1`).
  - Prove exact `Init`-only ML-transfer theorems covering ALL THREE pillars (alternating-focus contraction vs commuting/static bounds; exact discrete Merkin destabilization under stationary weight decay vs co-rotating damper stability condition `k + g w + w^2 < 0` + exact comparison against discrete Extragradient/OGDA contraction; exact convex-objective no-pulsing variance penalty vs saturating-utility duty-cycle gain!).
  - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
  - Include `lean/check.sh` running `lake build`, `lake env leanchecker --fresh`, AND explicit `#print axioms` covering EVERY single named theorem (only `[propext, Classical.choice, Quot.sound]`). Save output to `deliverable/lean_replay.txt`.
  - **CRITICAL SAFETY RULE:** NEVER run `leanchecker --help`, `pkill`, or `killall`!
- **Pure-Stdlib Python (CPU-Only, 3-Mode Parity, Zero Bare `assert`):**
  - Use pure Python stdlib (`int`, `fractions.Fraction`, `math`, `random`, `json`, `csv`) — or `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""`) ONLY if NumPy is needed (prefer pure stdlib so 3-mode replay is instant and dependency-free!).
  - ZERO bare `assert` statements (`ast.Assert == 0` in all `.py` files)!
  - Verify `verify_exact_oracle.py` and `check_modes.py` exit 0 with empty stderr and byte-identical stdout across `-I -B`, `-I -O -B`, and `-I -B -W error`, saving `oracle_replay.txt` and `mode_checks.json`.
- **NO `.html` files** (CSV/JSON/Markdown only!).
- **Honest Novelty, Scope, & External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `deliverable/README.md`, `deliverable/FINDINGS.md` (`<=35` lines), and `deliverable/FLOQUET_ML_TRANSFER_REPORT.md`.
  - Honest `N0`/`N1` accounting, explicit reporting of EVERY hypothesis that FAILED or was tied by classical baselines (Chebyshev/Polyak/Extragradient/OGDA/HGD/constant LR), ZERO internal IDs (`V6`..`V14`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names.
  - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/FINDINGS.md deliverable/FLOQUET_ML_TRANSFER_REPORT.md --dupes --strict` until `0` failures and `0` warnings!
- **Final Seal:** Remove `.lake/`, `__pycache__/`, `.pyc`, generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS`), and verify `(cd deliverable && sha256sum -c SHA256SUMS)` passes 100% OK.
