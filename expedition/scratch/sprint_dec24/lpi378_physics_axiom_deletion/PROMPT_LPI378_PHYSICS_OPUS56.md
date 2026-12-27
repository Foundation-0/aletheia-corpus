# LPI-378 Track 2 (Physics): Axiom-Deletion Physics Lab — Deleting "Force" & External Clock t

You are executing **Track 2 (Physics)** of the Anti-Prior Discovery Program for `[REDACTED_SECRET:private_org_ref]`: systematically deleting invisible textbook assumptions from foundational physics and using exact mathematics + Lean 4 machine-checked proofs to separate **true coordinate illusions** from **sharp mathematical obstructions**.

## Prior Work Check (Zero Duplication!)
First inspect existing studies in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/definition_convergence/` (and `gh api repos/[REDACTED_SECRET:private_org_ref]/contents/studies 2>/dev/null` if available, read-only) so your study builds strictly BEYOND existing PRs (e.g. grid-forming inverters, desalination, cold chain, universal cert, rail interlocking, electrocatalysis) without duplicating prior work.

## Core Scientific Objective (Four Systematic Axiom Deletions)
Delete FOUR deep invisible assumptions embedded in textbook physics and training corpora, encoding each stripped system in its own bare operators FIRST (no handwaving, no metaphysics):

1. **Deletion 1 — Delete "Force" as Primitive (Equilibrium-First Geometry vs Active-Force Fallacy):**
   - Classical language ("gravitational force", "magnetic force") creates the persistent misconception of continuous active energy expenditure to sustain static fields.
   - Reformulate static gravity and electromagnetism strictly as **equilibrium / extremal / metric-gradient & polarization-neutralization geometry**:
     - Metric/conformal-potential equalization across spatial extension (including the exact codimension-1 slicing theorem: a strictly 2D submanifold orthogonal to a gravitational potential gradient experiences zero tangential pull; pull emerges strictly from projection/extension across the spatial gradient!).
     - Electrostatic/magnetostatic polarization neutralization & free-energy minimization (demagnetization as thermodynamic equilibration of aligned dipole domains, zero continuous power required to sustain static equilibrium fields).
   - **CRITICAL SHARP OBSTRUCTION CHECK:** Test where pure scalar gradient-flow equilibrium ($\dot{x} = -M \nabla V$, symmetric $M \succeq 0$) **FAILS**! Prove rigorously as an exact **No-Go Obstruction Theorem** that pure gradient flow CANNOT produce conservative magnetic Lorentz force ($q v \times B$), gyroscopic precession, or Liouville phase-space volume conservation (exact antisymmetric curl obstruction!), AND prove that the **GENERIC / Metriplectic structure $(J, M)$** ($J^\top = -J$, $M^\top = M \succeq 0$, degeneracy $J \nabla S = 0, M \nabla E = 0$) is the **unique minimal obstruction-breaker** separating reversible equilibrium-preserving geometry ($J$) from irreversible equilibrium-seeking relaxation ($M$) — completely without any "force expenditure" primitive!

2. **Deletion 2 — Delete External Background Clock $t$ as Primitive (Quotient-Time & Degenerate-Metric Collapse):**
   - Replace external parameter $t$ with **relational / quotient-time clocks**:
     - Jacobi / Maupertuis arc-length clock $\mathrm{d}\tau_{\mathrm{mech}} = \sqrt{2(E - V)\, g_{ij}\mathrm{d}q^i\mathrm{d}q^j}$,
     - Relativistic gravitational clock-rate lapse $\alpha(r) = \sqrt{1 - r_s/r}$ vanishing identically at the event horizon $r \to r_s^+$,
     - Thermodynamic / dissipative clock $\mathrm{d}\tau_{\mathrm{th}} = \sqrt{\sigma}\,\mathrm{d}\lambda$ driven by entropy production $\sigma = \langle \nabla S, M \nabla S \rangle \ge 0$, vanishing identically at thermodynamic equilibrium / heat death ($\nabla S \in \ker M$).
   - Prove the **Unified Clock-Cessation Theorem**: both black-hole horizon freezing AND thermodynamic heat-death time cessation are exact manifestations of the **same degenerate-metric / kernel-vanishing operator** on quotient space, and characterize the exact obstruction separating reversible Jacobi reparametrization from irreversible Lyapunov monotonicity!

3. **Deletion 3 — Delete Scale-Invariant Monotonicity & Sharp/Smooth Dichotomy (Reversal Criticality & Equidistant-Shell Curvature):**
   - Model exact **sign-reversal potentials** (two-scale competing short-range attraction vs medium/long-range repulsion, or vice versa, analogous to nuclear Yukawa/core-shell/Morse/Lennard-Jones transitions): prove the **exact rational/algebraic crossover criticality theorem** where the interaction switches sign sharply across a critical scale $r_*$ and quantify its universal bifurcation exponent.
   - Test the **Equidistant-Shell Curvature Emergence Postulate**: formalize a discrete set of $N$ equidistant points around a single origin (polygonal/geodesic shells on a lattice or $S^{d-1}$), proving the exact $O(1/N^2)$ discrete-to-continuum curvature defect bound and the dual microscopic-rounding vs macroscopic-gravitational-rounding scale crossover!

4. **Deletion 4 — Delete "Perpetual Closed Orbit & Lossless Vacuum Wave":**
   - Analyze exact **ambient-space non-recurrence** of an orbiting body whose attractor translates at nonzero velocity $v_{\mathrm{cm}} > 0$ (helical non-self-intersecting worldline in $\mathbb{R}^3$: exact minimum spatial return separation bound!), plus dissipative medium / observation-induced **finite wave-energy decay** vs the singular lossless-vacuum limit ($\gamma \to 0^+$ non-uniform convergence obstruction!).

## Exact Verification & Machine-Checked Lean 4 Proofs
1. **Zero-Shared-Code Exact-Q / Rational Python Verification Suite (`deliverable/run_all.py` + `deliverable/verify_exact_q.py`):**
   - Use exact `fractions.Fraction` and `int` arithmetic (zero float-only claims!) for EVERY algebraic witness, counterexample, GENERIC degeneracy check, curl obstruction witness, reversal crossover bound, horizon/equilibrium clock-rate collapse check, equidistant-shell defect check, and helical non-recurrence lower bound!
   - Include matched controls/nulls (e.g., testing pure gradient flow vs GENERIC $(J,M)$ vs perturbed non-degenerate brackets violating $J\nabla S = 0$ or $M\nabla E = 0$, proving violations immediately destroy energy conservation or the Second Law!).
   - Must pass strict 3-mode parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (zero bare `assert`, byte-identical JSON output across all 3 modes!).
   - CPU-only (`CUDA_VISIBLE_DEVICES=""`, max 4 threads).
2. **Machine-Checked Lean 4 Formalization (`deliverable/lean/AxiomDeletionPhysics.lean`):**
   - Check local Lean toolchain (`which lean lake leanchecker`) and configure a self-contained Lean 4 project (`lakefile.lean` / `lean-toolchain`).
   - Prove **at least 18-25 non-trivial, zero-`sorry` theorems** covering ALL FOUR deletions & obstructions:
     - Codimension-1 orthogonal-slice zero-tangential-pull theorem,
     - Gradient-flow vs antisymmetric-curl No-Go Obstruction theorem (explicit finite-dimensional linear-algebraic proof that no symmetric $M$ generates nonzero skew-symmetric $B$ / nonzero curl),
     - GENERIC / Metriplectic exact First & Second Law theorems ($\dot{E} = 0$ and $\dot{S} \ge 0$ from $J^\top = -J$, $M \succeq 0$, $J \nabla S = 0$, $M \nabla E = 0$), plus strict failure witness when degeneracy breaks,
     - Quotient-time reparametrization invariance & unified horizon/equilibrium clock-cessation kernel theorem,
     - Two-scale sign-reversal exact crossover theorem,
     - Discrete equidistant-shell curvature / chord-to-arc defect inequality,
     - Helical translating-orbit strict spatial non-recurrence theorem ($v_{\mathrm{cm}} > 0 \implies x(t_2) \neq x(t_1)$ for all $t_2 > t_1$ under exact bound!).
   - Must pass `lake build` AND `leanchecker --fresh` with **ZERO `sorry`**, ZERO `native_decide`, ZERO `Float`, ZERO `#eval`/`#reduce`, and ZERO `Classical.choice` leakage.
3. **Recursive Why-Peel (`T1-T4` False-Bedrock Sieve):**
   - Write `deliverable/WHY_PEEL_AND_THEOREMS.md` peeling every deletion down to certified mathematical bedrock (stopping cleanly at proven theorems/obstructions — ZERO metaphysics!).

## Deliverables Required in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_physics_axiom_deletion/deliverable/`
- `FINDINGS.md` (`<= 40 lines`: exact theorem inventory, obstruction summary, exact-Q witnesses, Lean theorem count, `file:line` anchors)
- `README.md` (clean public-ready study overview; ZERO `/home/` paths, ZERO internal IDs like `LPI-*`/`Track S*`/`SOP-*`, ZERO model/vendor/CLI names, ZERO em-dashes U+2014)
- `WHY_PEEL_AND_THEOREMS.md`
- `run_all.py` & `verify_exact_q.py` (3-mode R4 parity, zero bare `assert`)
- `lean/` (complete Lean 4 project passing `lake build` & `leanchecker --fresh`)
- `results.json`
- `SHA256SUMS` (all deliverable files, NO `.lake/` build caches or `__pycache__/`; verify `sha256sum -c SHA256SUMS` exits `0`).
