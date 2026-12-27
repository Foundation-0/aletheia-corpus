# Exact Packing Geometry, Golden-Ratio Diophantine Optimality, Gyroscopic Instability (Dzhanibekov & Explorer-1), & Additive-vs-Reductive Fabrication Obstructions (Init-Only Lean 4.37.1)

You are building a self-contained, 100% pure-mathematics, classical-mechanics, and computational-geometry formal verification package over exact $\mathbb{Q}$ and $\mathbb{Z}[\varphi]$ inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v19_packing_gyro_fabrication/deliverable`

## Scope & Strict Scientific Purity
- Pure mathematics, lattice geometry, rigid-body mechanics, and discrete computational fabrication ONLY (exact rational and quadratic-integer algebra; ZERO floating-point heuristics).
- Every theorem proved in `Init`-only Lean 4 (`leanprover/lean4:v4.37.1`, check `lean --version`, ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom axioms).
- Actively hunt for and formally **falsify** loose textbook claims / folklore shortcuts with minimal exact rational counterexamples!

## Four Required Mathematical Pillars
1. **Pillar 1 — Golden-Ratio $\mathbb{Z}[\varphi]$ Diophantine Optimality & Steinhaus Three-Distance (Phyllotaxis) Law:**
   - Exact algebraic ring $\mathbb{Z}[\varphi]$ ($\varphi^2 = \varphi + 1$, conjugation, norm $N(a + b\varphi) = a^2 + ab - b^2$), exact Fibonacci recurrence, Cassini identity $F_{n+1}F_{n-1} - F_n^2 = (-1)^n$, and exact unit-norm theorem $N(F_{n-1} + F_n\varphi) = (-1)^n$ (or matching shift).
   - Exact rational Diophantine approximation bounds: prove the exact convergent error identity $|F_n \varphi - F_{n+1}| = \varphi^{-n}$ (squared rational form avoiding irrationals!) and prove exact **badly-approximable advantage** of $\varphi$ vs rational angles $p/q$ (which collapse to gap `0` at $N = q$) and explicit comparison against $\sqrt{2}$ Pell convergents (`2\sqrt{2}` vs `\sqrt{5}`).
   - Exact **Three-Distance (Three-Gap) Law** on finite rational circle rotations (exact rational step $p/q$ and Fibonacci convergent approximations $F_k/F_{k+2}$): prove that gap lengths take at most 3 distinct values, collapse to at most 2 values at Fibonacci counts, AND **falsify the loose folklore claim** "the golden angle minimizes max/min gap ratio for every fixed $N$" (for fixed known $N$, $1/N$ gives uniform gap ratio `1`, and even at $N = F_k + 1$ the golden-angle ratio jumps above $\varphi$!).
2. **Pillar 2 — Exact Sphere Packing Density Ratios, Lattice Kissing Certificates, & Rolling-Contact / Discretization Bounds:**
   - Exact integer/rational lattice Gram matrices and exact squared packing density ratios (completely rational, zero $\pi$ approximation needed for ratios!):
     - 2D hexagonal $A_2$ vs square $\mathbb{Z}^2$: exact ratio $\Delta(A_2)^2 / \Delta(\mathbb{Z}^2)^2 = 4/3$, exact kissing number `6` vs `4` (verified by exact minimal-norm integer vector enumeration & Gram inner-product angle obstruction!).
     - 3D FCC ($D_3$) vs BCC vs simple cubic $\mathbb{Z}^3$: exact squared density ratios $\Delta(\mathrm{FCC})^2 / \Delta(\mathbb{Z}^3)^2 = 2$, $\Delta(\mathrm{BCC})^2 / \Delta(\mathbb{Z}^3)^2 = 27/16$, $\Delta(\mathrm{FCC})^2 / \Delta(\mathrm{BCC})^2 = 32/27$, and exact FCC kissing number `12` vs BCC `8` vs cubic `6`!
     - 4D $D_4$ exact minimal-norm & kissing-number `24` certificate (and exact squared density gain over $\mathbb{Z}^4$: $4$!).
   - Exact **Ball-Bearing Epicyclic Rolling-Contact & Clearance Packing Constraints**: exact no-slip cage angular velocity $\omega_c = (\omega_i r_i + \omega_o r_o) / (r_i + r_o)$, exact pitch-circle ball-clearance inequality (`N` balls of radius `r` on pitch radius `R` require exact chord-length bound preventing jamming, proving strict upper bound on ball count!), plus exact **polygonal vs circular discretization defect** (an $n$-gon inscribed in a circle has strictly nonzero chord-sagitta deficit & piecewise-flat curvature, falsifying any smooth-approximation identity at finite $n$).
3. **Pillar 3 — Rigid-Body Euler Dynamics, Dzhanibekov Intermediate-Axis Instability, & Explorer-1 Dissipative Major-Axis Rule:**
   - Exact algebraic Euler equations for torque-free rigid body with principal inertias $0 < I_1 < I_2 < I_3$:
     $\dot L_1 = (I_2^{-1} - I_3^{-1}) L_2 L_3$, $\dot L_2 = (I_3^{-1} - I_1^{-1}) L_3 L_1$, $\dot L_3 = (I_1^{-1} - I_2^{-1}) L_1 L_2$.
   - Prove exact algebraic conservation of BOTH $L^2 = L_1^2 + L_2^2 + L_3^2$ and $2T = L_1^2/I_1 + L_2^2/I_2 + L_3^2/I_3$ ($\dot{(L^2)} = 0$ and $\dot{(2T)} = 0$ identically as polynomial derivatives!).
   - Prove the exact **Poinsot Energy-Momentum Sandwich** $L^2 / I_3 \le 2T \le L^2 / I_1$ with equality iff aligned with the major ($I_3$) or minor ($I_1$) principal axis!
   - Prove exact **Lyapunov Stability of Major ($I_3$) and Minor ($I_1$) Axes** via exact positive-definite quadratic Casimir functions $V_3 = 2T - L^2/I_3$ and $V_1 = L^2/I_1 - 2T$ (zero ONLY on the axis, conserved identically along flow!).
   - Prove the **Dzhanibekov / Intermediate-Axis Instability Theorem ($I_2$):** exact hyperbolic saddle factorisation $2T - L^2/I_2 = (I_1^{-1} - I_2^{-1}) L_1^2 - (I_2^{-1} - I_3^{-1}) L_3^2$, proving exact non-trivial heteroclinic flip planes where $L_1, L_3$ grow exponentially (linearized eigenvalue squared $\lambda^2 = (I_1^{-1}-I_2^{-1})(I_2^{-1}-I_3^{-1}) L_2^2 > 0$!) and bounding exact excursion away from the $I_2$ axis!
   - Prove the **Explorer-1 Dissipative Major-Axis Theorem (Falsification of "Both Extreme Axes Are Stable in Real Rigid Bodies"):** when ANY small internal energy dissipation lowers $2T$ at constant $L^2$ ($\dot T < 0$, $\dot{(L^2)} = 0$), the minor-axis Lyapunov function $V_1 = L^2/I_1 - 2T$ STRICTLY INCREASES (destabilising minor-axis spin!), whereas $V_3 = 2T - L^2/I_3$ STRICTLY DECREASES toward `0` (global stability of major-axis spin ONLY!). Also prove symmetric-top ($I_1 = I_2 \neq I_3$) exact precession frequency and neutral stability!
4. **Pillar 4 — Exact Additive vs Reductive Manufacturing Geometric Obstructions & Non-Containment Duality:**
   - Formalize exact discrete/rational 2D/3D solids on integer grids:
     - **Support-Free Additive Buildability (Overhang Cone Closure):** along build axis $d$ with exact overhang slope limit $m \in \mathbb{N}$, a voxel/cell at height $z > 0$ is supported iff some cell of $S$ lies at $z-1$ within horizontal distance $\le m$. Prove exact **upward-cone monotonicity**, exact **re-orientation rescue** (witness solid unbuildable along $+z$ that becomes 100% buildable along $+x$), AND exact **intrinsic overhang obstruction** (witness solid with NO support-free axis among $\pm x, \pm y, \pm z$!).
     - **External Reductive Machinability (Ray-Visibility & Morphological Tool-Radius Opening):** a void cell is 3-axis reachable along direction $d$ iff its entire ray to the bounding exterior stays outside $S$; a solid $S$ is machinable by a tool footprint $B_r$ iff its exterior is a union of translates of $B_r$ disjoint from $S$ (exact morphological opening condition!). Prove exact **internal-cavity impossibility** (no ray from ANY exterior direction reaches an enclosed void!) and exact **concave-corner tool-radius fillet obstruction** (a sharp $90^\circ$ internal corner cannot be cleared by a radius-$r$ tool, leaving exact strictly-positive uncut residue area/cells!).
     - **Exact Additive vs Reductive Non-Containment & Hybrid Dominance Theorem:** prove BOTH separations on explicit verified solids:
       1. Witness `A_only` (arch-roofed hollow shell / self-supporting cavity): 100% support-free additive-buildable along $+z$, yet **strictly impossible** by external reductive machining from ANY combination of exterior directions!
       2. Witness `R_only` (cantilevered T-overhang / opposing flanges with wide exterior clearances): 100% external multi-axis reductive-machinable, yet **strictly impossible** for 1-direction support-free additive at slope $m=1$!
       3. Prove **Hybrid Additive+Reductive Composition** strictly dominates both pure classes (can fabricate a witness combining an internal arch-cavity AND an external steep overhang that NEITHER pure process alone can make!).
     - **Falsification of Loose Folklore:** "Any convex solid is support-free additive buildable along some axis" $\to$ FALSE if steep bottom faces exceed overhang slope $m$ on all axes (prove explicit counterexample!). "Multi-axis reductive machining can reach every exterior-connected void" $\to$ FALSE for non-line-of-sight L-channels / curved internal passages (prove explicit connected-exterior yet ray-unreachable counterexample!).

## Strict Verification & Sealing Requirements
- **Lean 4.37.1 (`Init`-only) (`deliverable/lean/`):**
  - Clean modular structure (`PackingGyroFab/*.lean`, `Checker.lean`, `Examples.lean`, `CertificateSuite.lean`, root `PackingGyroFab.lean`, `check.sh`).
  - Prove certificate soundness theorems (`accepts -> claim`) for all certificate families across all 4 pillars.
  - Run `lake build` (RC=0, ZERO warnings/errors), `$HOME/.local/bin/leanchecker --fresh` (NEVER pass `--help` to `leanchecker`!), and an independent `#print axioms` audit confirming ZERO `sorry`, ZERO `admit`, ZERO `sorryAx`, ZERO custom axioms. Save `deliverable/lean_replay.txt`.
- **Independent Zero-Shared-Code Exact-Rational Python Checker (`deliverable/python/`):**
  - Exact `int` / `fractions.Fraction` checker (`check_packing_gyro_fab.py`) + adversarial test suite (`test_packing_gyro_fab.py`) with genuine, tampered, and malformed certificates across all 4 pillars + randomized alterations verifying **exact fault-tag parity** with Lean (`Checker.lean`).
  - Zero bare `assert`s; deterministic `deliverable/python/receipt.json`; verify byte-identical execution across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`PYTHONDONTWRITEBYTECODE=1`, zero `__pycache__`).
- **Publication-Grade External Prose (`apros` Gate):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
  - Write `deliverable/FINDINGS.md`, `deliverable/PACKING_GYRO_FABRICATION_REPORT.md`, and `deliverable/README.md` with exact theorem names, exact `file:line` anchors, exact rational numbers, honest `N0`/`N1` tags, and explicit finite/discrete limits.
  - **ZERO internal tracking IDs** (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), **ZERO `/home/` paths**, **ZERO em-dashes (U+2014)**, **ZERO `.html` files**.
  - Verify `0` failures and `0` warnings on ALL three markdown files via:
    ```bash
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/FINDINGS.md --dupes --strict
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/PACKING_GYRO_FABRICATION_REPORT.md --dupes --strict
    PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict
    ```
- **Seal `deliverable/SHA256SUMS`:** Exclude `.lake/` and `__pycache__/`; verify `(cd deliverable && sha256sum -c SHA256SUMS)` exits 0 with 100% `OK`.
