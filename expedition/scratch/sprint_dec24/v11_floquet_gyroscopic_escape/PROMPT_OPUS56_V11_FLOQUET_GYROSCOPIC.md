Conduct a rigorous pure-mathematics, classical-physics, and formal-verification study of **non-autonomous switching, Floquet escape, and gyroscopic-metriplectic stabilization beyond static Lyapunov barriers**, producing a self-contained, formally verified deliverable.

## Scientific Context & Open Boundary
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/deliverable/` (you may inspect `FINDINGS.md` and `lean/UniversalCertUnification.lean` as background context ONLY; do NOT modify any file there, and do NOT cite local filesystem paths or internal shorthand in your deliverable), static safety certificates of the form `scale * (margin - reserve) = sum(price * slack)` hit four sharp structural walls:
1. **Sign-changing / switching regimes** break single static certificates.
2. **Rotation / skew-symmetric reversible flow** (`A^2 = -omega I`, `J^T = -J`) defeats every strict quadratic dissipation/Lyapunov storage.
3. **Reversible-irreversible (metriplectic) motion** (`F = J e + M s`) requires the paired operator `(J, M)`, not a scalar margin alone.
4. **Fast periodic switching** leaves the envelope of static steady-state bounds (e.g., dynamic catalysis escaping the static Sabatier volcano ceiling, Kapitza/Paul-trap stabilization of statically unstable equilibria, and pulsed driving in electrochemistry or plasma heat-flux management).

## Core Research Mandate (Exact Mathematics + Physics + Formal Proofs)
Invert those four static walls into an **exact, sharp, constructive-plus-obstruction theory** of **when periodic switching, non-commutativity, or gyroscopic coupling genuinely escapes a static bound versus when time-averaged conservation or commutativity still forbids escape**:

1. **Exact Commutativity Obstruction vs Non-Commuting Escape (Discrete Switched / Floquet Systems):**
   - Formalize exact algebraic criteria in `Init`-only Lean 4 (and exact rational arithmetic `fractions.Fraction` in Python) proving:
     - **Obstruction (Commuting / Shared-Eigenbasis or Shared-Lyapunov Regime):** When switched operators commute (or share a common quadratic/linear certificate or convex invariant), periodic switching **cannot** beat the best static regime (sharp lower/upper no-escape theorem).
     - **Constructive Escape (Non-Commuting / Commutator Gain):** Explicit exact rational matrices $A_1, A_2$ (e.g. $2\times 2$ discrete Paul-trap / Kapitza / alternating-gradient focusing maps) where **each individual map is unstable** (spectral radius $> 1$ or trace/determinant outside the unit stability triangle, proved exactly without floating point), yet the switched product $A_2 A_1$ is **strictly Schur-stable** (proved via exact Jury / trace-determinant inequalities AND an explicit positive-definite discrete Lyapunov certificate $P - (A_2 A_1)^T P (A_2 A_1) \succ 0$ over $\mathbb{Q}$!).
     - Prove the exact algebraic role of the commutator $[A_1, A_2] \neq 0$ (or non-shared invariant subspace) as a **necessary** condition for this escape.
2. **Dynamic Catalysis & Sabatier-Volcano Escape vs Thermodynamic Work-Dissipation Envelope:**
   - Analyze an exact rational discrete-time / two-state (or multi-state) catalytic microkinetic cycle oscillating between binding-energy states $E_1, E_2$:
     - Prove formally that under static steady-state occupation, turnover is bounded above by the exact static volcano ceiling (the Brønsted-Evans-Polanyi / adsorption-desorption trade-off).
     - Construct an exact rational periodic switching protocol whose cycle-averaged turnover **strictly exceeds** the static volcano ceiling (explicit rational proof of strict inequality!).
     - Prove the **exact thermodynamic counter-bound (second-law / dissipation-cost floor)**: escaping the static ceiling requires strictly positive external driving work / affinity-shift cost per cycle (zero-cost equilibrium switching obeys detailed balance and collapses back below or equal to the static bound). Give exact rational witnesses on both sides!
3. **Pulsed Driving Obstruction vs Escape in Linear-Conservation vs Nonlinear/Relaxation Regimes (Electrochemical & Thermal Wall Inversion):**
   - Formally separate TWO mechanisms that are routinely confused in engineering:
     - **Linear/Convex Time-Average Obstruction (No-Pulse-Escape Theorem):** Whenever the hazard constraint is linear or convex in the instantaneous flux/state and the target quantity is the time-average over a period, Jensen's inequality / exact finite-sum convexity proves that **no periodic waveform** (square, pulsed, rest-period, or multi-level) can improve the best average flux at fixed peak/integrated hazard — with exact rational slack identity showing equality iff constant!
     - **Non-Convex / Relaxation-Timescale Escape (When Pulsing DOES Beat DC):** Prove formally when a strictly concave/saturating or two-timescale relaxation mechanism (e.g., slow diffusion recovery vs fast local depletion, or nonlinear rate-limiting transport) allows a duty-cycled protocol to strictly outperform continuous DC at matched time-averaged hazard, with exact rational witness AND exact upper limit on the achievable gain!
4. **Gyroscopic & Metriplectic (`J + M`) Stabilization Beyond Pure Quadratic Storage:**
   - Formalize why pure symmetric-dissipation storage fails under skew-symmetric reversible flow (`J^T = -J`), and prove constructively how **Energy-Casimir / modified-Lyapunov certificates** (`V(x) = H(x) + C(x)` or gyroscopic quadratic forms with cross-terms `K` satisfying exact algebraic Sylvester/Schur positivity over $\mathbb{Q}$) certify **strict stability of statically indefinite potentials** (the exact algebraic Kelvin-Tait-Chetaev / gyroscopic stabilization mechanism: an inverted/indefinite stiffness matrix $K$ stabilized by skew gyroscopic coupling $G$ in a discrete/continuous exact rational model!), PLUS the exact **Merkin / dissipation-induced destabilization obstruction** (when adding weak pure damping $D \succ 0$ to a gyroscopically stabilized indefinite system *destroys* stability — proved with an exact algebraic certificate!).
5. **Sound Exact-Rational Certificate Checker (`floquet_cert_checker.py`) + Adversarial Tamper Suite:**
   - Build a zero-dependency exact-rational (`fractions.Fraction`) certificate checker covering all four pillars above (commuting no-escape, non-commuting Floquet/Jury Lyapunov escape, dynamic-catalysis Sabatier escape + thermodynamic work floor, linear-average no-pulse obstruction vs relaxation escape, and gyroscopic Energy-Casimir stabilization + dissipation-induced destabilization).
   - Include genuine certificates (all accepted) AND an adversarial tampered certificate suite (all rejected with exact predicted obstruction tags!).
   - Prove the core algebraic checker soundness theorems directly in `Init`-only Lean 4.

## Strict Technical & Verification Requirements
- **Deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v11_floquet_gyroscopic_escape/deliverable/`
- **Lean 4 (`Init`-ONLY — ZERO Mathlib!):**
  - Place Lean project in `deliverable/lean/` using the exact installed Lean toolchain (`leanprover/lean4:v4.37.1` — check `lean --version` first; match `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/deliverable/lean/lean-toolchain` and `lakefile.lean`).
  - Import **ONLY `Init`** (zero Mathlib dependency so builds and `leanchecker --fresh` run in seconds!).
  - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `Float`.
  - Include `lean/check.sh` that runs `lake build`, `lake env leanchecker --fresh <Module>`, AND an explicit `#print axioms` check covering **every single named theorem** (only standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero custom axioms). Save complete output to `deliverable/lean_replay.txt`.
  - **CRITICAL SAFETY RULE:** NEVER run `leanchecker --help` (it replays Mathlib and exhausts RAM!). NEVER run `pkill` or `killall`.
- **Exact Python Verification (3-Mode Parity):**
  - `deliverable/floquet_cert_checker.py` and `deliverable/verify_floquet_escape.py` using stdlib exact `fractions.Fraction` / `int` only (ZERO floating point in proofs/certificates; ZERO bare `assert` statements — use raising checks!).
  - Verify all 3 Python modes exit 0 with empty stderr and byte-identical stdout:
    1. `python3 -I -B verify_floquet_escape.py`
    2. `python3 -I -O -B verify_floquet_escape.py`
    3. `python3 -I -B -W error verify_floquet_escape.py`
  - Save structured exact JSON receipt to `deliverable/receipt.json` (reproducible byte-for-byte).
- **Honest Novelty, Scope, & External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing `README.md`, `FINDINGS.md`, and `FLOQUET_GYROSCOPIC_ESCAPE_REPORT.md` inside `deliverable/`.
  - Tag novelty honestly (`N0` classical Floquet/Jury/Jensen/Kelvin-Tait-Chetaev/Merkin/dynamic-catalysis ingredients; `N1` exact unified rational/Lean certificate interface & machine-checked sharp escape-vs-obstruction duals; do NOT inflate novelty). Document exact boundaries where hypotheses fail!
  - Hygiene: ZERO internal IDs (`V6`, `V8`, `V9`, `V10`, `V11`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names in any file inside `deliverable/`.
  - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md deliverable/FINDINGS.md deliverable/FLOQUET_GYROSCOPIC_ESCAPE_REPORT.md --dupes --strict` and fix all failures/warnings until `0` failures and `0` warnings!
- **Final Seal:**
  - Ensure ZERO `.lake/`, `__pycache__/`, `.pyc`, or temporary files exist inside `deliverable/`.
  - Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS` itself) and verify `(cd deliverable && sha256sum -c SHA256SUMS)` passes `100% OK`.
  - Keep `deliverable/FINDINGS.md` crisp (`<=35` lines) with exact theorem counts, Lean line anchors, exact rational witness numbers, honest boundaries, and verification receipts.
