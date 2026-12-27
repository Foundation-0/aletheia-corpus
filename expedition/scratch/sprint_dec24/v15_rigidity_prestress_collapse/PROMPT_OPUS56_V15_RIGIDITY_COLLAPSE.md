# Pure-Math & Classical Mechanics Formalization: Structural Rigidity, Prestress Stabilization, Buckling Sign-Reversal, and Zero-Lateral-Drift Vertical Collapse

## Scope & Intellectual Mission
Produce a self-contained, exact-algebraic, Lean 4 (`Init`-only) formalized study and exact-rational certificate checker unifying four classical-to-modern structural-mechanics laws into a single certified algebraic framework over $\mathbb{Q}$:

### Pillar 1 — Exact Maxwell-Calladine Index Theorem & Linearized Rigidity
- For a bar-joint framework $(G=(V,E), p)$ in $\mathbb{Q}^d$ ($d \in \{2, 3\}$) with rigidity matrix $R(p) \in \mathbb{Q}^{|E| \times d|V|}$:
  - Formalize infinitesimal motions $\ker R(p)$, trivial Euclidean motions (translations + skew-symmetric infinitesimal rotations, dimension $d(d+1)/2$ for affinely spanning configurations), internal flexes $m$, and equilibrium self-stresses $s = \dim \ker R(p)^\top$.
  - Prove the **exact rank-nullity Maxwell-Calladine law** over $\mathbb{Q}$:
    $$m - s = d|V| - |E| - \dim(\text{trivial})$$
    (and its exact finite-dimensional matrix rank-nullity form valid for EVERY graph and dimension without smooth-manifold handwaving).
  - Prove **exact rigidity vs redundancy witnesses**: a certificate giving a basis of $\ker R(p)^\top$ and a basis of $\ker R(p)$ (or full column rank modulo trivial motions) certifies exact $(m, s)$ with zero floating-point ambiguity.
  - Contrast a minimally rigid Laman framework ($K_3$, $K_{3,3}$ generic vs special bipartite position!) with a singular/degenerate embedding where generic count predicts $m = 0$ yet a geometric coincidence creates BOTH a finite/infinitesimal flex AND a self-stress ($m = s = 1$ — the classical **conic / Bolker-Roth singularity** witness!).

### Pillar 2 — Connelly Prestress Stability & Second-Order Rigidity (Floppy-to-Stiff Transition)
- Formalize the **stress matrix** $\Omega(\omega)$ for an equilibrium self-stress $\omega \in \ker R(p)^\top$ and the **geometric stiffness / energy quadratic form** $Q_\omega(v) = \sum_{e=(i,j)\in E} \omega_e \|v_i - v_j\|^2 = v^\top (\Omega(\omega) \otimes I_d) v$.
- Prove the exact **second-order rigidity / prestress-stability theorem**:
  - When $m > 0$ (a first-order floppy mechanism exists!) yet there is an equilibrium self-stress $\omega \in \ker R(p)^\top$ whose stress quadratic form is strictly positive definite on all non-trivial infinitesimal flexes ($Q_\omega(v) > 0$ for every non-trivial $v \in \ker R(p)$), the framework is **strictly second-order rigid** (every non-trivial analytic/quadratic finite-motion extension is obstructed: exact algebraic certificate via exact rational LDL'/Sylvester positivity on the flex subspace!).
  - Prove the **sign-reversal instability dual**: flipping the sign of the prestress ($\omega \mapsto -\omega$, tension to compression in the same cables/struts) flips $Q_\omega(v)$ from strictly positive definite to strictly negative definite on the flex subspace, turning a stabilized tensegrity into an immediately unstable collapsing mechanism!
  - Include concrete exact-rational witnesses (e.g., 2D Snelson-type prestressed cable/strut polygon or spider-web / 1D-in-2D prestressed collinear chain $p_0=(0,0), p_1=(1,0), p_2=(2,0)$ under tension $\omega > 0$ vs compression $\omega < 0$, plus a 2D cyclic tensegrity prism/square with diagonal struts & perimeter cables!).

### Pillar 3 — Discrete-Chain Buckling, Cusp Catastrophe & Force Sign-Reversal
- Formalize the exact discrete elastic rod / jointed column equilibrium energy (e.g., 2-link & 3-link rigid-bar column with rotational spring stiffness $k > 0$ under axial compressive load $P$ and lateral imperfection $\epsilon$):
  - Prove the exact **Euler discrete buckling threshold** $P_c$ (exact rational critical load where the Hessian of potential energy crosses zero): for $P < P_c$ the upright equilibrium is strictly convex (restoring force opposes displacement), while for $P > P_c$ the quadratic stiffness flips sign (repulsive upright equilibrium, lateral buckling!).
  - Formalize the exact **algebraic cusp catastrophe** potential $V(x; a, b) = \frac{1}{4} x^4 - \frac{a}{2} x^2 - b x$ over $\mathbb{Q}$:
    - Prove that the number of critical points changes sharply across the exact **discriminant curve** $\Delta(a, b) = 4 a^3 - 27 b^2 = 0$:
      - When $4 a^3 < 27 b^2$ (or $a \le 0$), $V'(x) = x^3 - a x - b$ is strictly monotone / has a unique real root (no snap-through jump).
      - When $4 a^3 > 27 b^2$ (and $a > 0$), $V$ has two local minima separated by a barrier and an exact saddle/fold snap-through jump at $|b| = \sqrt{4 a^3 / 27}$ where the equilibrium branch disappears discontinuously!
  - Prove exact rational witnesses on BOTH sides of the discriminant wall and exact energy release at the fold snap.

### Pillar 4 — Controlled Vertical-Collapse Algebra & Zero-Lateral-Drift Conservation
- Formalize a rigid-body / multi-bay skeletal frame collapse model over $\mathbb{Q}$: a stacked or multi-bay frame of masses with support reactions, hinge cuts (scheduled removal of load-bearing members at times $t_k$), and linear/angular impulse balance.
- Prove the exact **Zero-Lateral-Drift Theorem**:
  - Under gravity alone (vertical external force $-M g \hat{y}$) and internal pairwise Newton-third-law forces/moments, the horizontal momentum $P_x$ and net overturning torque $\tau_z$ about the center of mass remain identically zero **if and only if** the time-integrated horizontal ground reaction impulse $\int R_x \, dt = 0$ and net base moment $\sum_j (x_j - x_{\text{cm}}) R_{y,j} = 0$.
  - Prove the **Symmetry-Preserving Cut-Schedule Theorem**: for a symmetric multi-bay frame, removing columns in mirror-symmetric pairs (or inward-first symmetric wave where outer supports hold balanced counter-moments while center drops) preserves exact $P_x = 0, \tau_z = 0$ at every step, yielding strictly vertical collapse with zero lateral footprint expansion.
  - Prove the **Asymmetric-Cut Drift Lower Bound (Sharp Obstruction)**: removing a single off-center support column at offset $d > 0$ while the remaining support resists vertical motion generates an unavoidable exact non-zero overturning torque $\tau \ge m g d > 0$ (and non-zero horizontal impulse once the rigid link rotates), certifying why any asymmetric cut forces lateral toppling — and compute the exact minimum compensating counter-cut or delay bound!

## Strict Engineering & Verification Requirements
1. **Working & Deliverable Directory:**
   - Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/`
   - Seal final clean deliverable inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/deliverable/`
2. **Lean 4.37.1 (`Init`-only, ZERO Mathlib):**
   - Put Lean project in `deliverable/lean/` with `lean-toolchain` (`leanprover/lean4:v4.37.1`), `lakefile.lean` (or `lakefile.toml`), `lake-manifest.json`, modular `RigidityCollapse/*.lean` files, a sound executable certificate checker `Checker.lean` + verified certificate suite theorems, and `check.sh`.
   - ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, or warnings.
   - `check.sh` MUST run `lake build`, `leanchecker --fresh` (NEVER `leanchecker --help`!), and `#print axioms` on EVERY declared theorem confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Save full output to `deliverable/lean_replay.txt`.
   - Remove `.lake/` from `deliverable/lean/` BEFORE sealing `SHA256SUMS`!
3. **Exact-Rational Python Certificate Checker & Tamper Suite (Pure Stdlib, ZERO bare `assert`s):**
   - Write `deliverable/rigidity_collapse_cert_checker.py` and `deliverable/verify_rigidity_collapse.py` using ONLY Python standard library (`fractions.Fraction`, `json`, `hashlib`, etc., zero `ast.Assert` statements!).
   - Generate `deliverable/certificates.json` with a rich suite covering all 4 pillars: genuine certificates (accepted by BOTH Python and the Lean kernel!), tampered certificates (rejected with exact structured fault tags by BOTH Python and Lean!), and malformed schema inputs (refused cleanly).
   - Verify 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) byte-for-byte identical, zero stderr, saving receipt to `deliverable/receipt.json`.
   - **NO `.html` files** (pure Markdown, JSON, Python, Lean, shell only).
4. **External Prose & Hygiene (`apros` gate):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `FINDINGS.md`, `README.md`, and `RIGIDITY_PRESTRESS_COLLAPSE_REPORT.md`.
   - Zero internal project IDs (`V1`..`V20`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`), zero `/home/` paths, zero usernames, zero em-dashes (U+2014 `—`), zero model/vendor/CLI names, honest `N0`/`N1` novelty accounting (classical mechanics & Connelly/Maxwell-Calladine theorems are `N0`; unified `Init`-only Lean 4 formalization + kernel-verified certificate format is `N1`; zero `N2` claims).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on all 3 Markdown files and fix until `0 failures, 0 warnings`.
5. **Seal Checksums:**
   - Remove all `__pycache__/`, `.pyc`, and `.lake/` directories from `deliverable/`.
   - Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (except `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` passes 100% OK.
   - Keep `deliverable/FINDINGS.md` crisp (`<=35` lines) with exact theorem counts, Lean line anchors, concrete rational witness numbers, honest boundaries, and novelty tags.
