# Local ULTRA Frontier Brief: Door 54 — Theoretical Physics & GR Deep Dive: Adversarial Stress-Testing & Axisymmetric/Kerr-Newman Extension of `orda-aska`'s Clock-Wall Regular Black Holes (`Foundation-0/continuum` PR #102/#104 × PR #103 × `physics0#26`)

**Mode:** Frontier Theoretical Physics, General Relativity & Mathematical Physics (`SOP-28` Tangential Aperture — active collaboration ping-pong with `orda-aska`!). CPU-only (`CUDA_VISIBLE_DEVICES=""`). DO NOT invoke `lake` or `lean` inside this worker (write pure-`Init` Lean `v4.37.1` source only; compilation runs separately under `--pool lean`).

## Context & Live Collaboration Portals (FETCH & READ FIRST!)
Clone or fetch `Foundation-0/continuum` (into a local subdirectory `./continuum_ref/`, NOT `/tmp`, and exclude it from staging) and inspect the latest commits/diffs/files of ALL FOUR active PRs:
- **PR #101** (original equilibrium/entropy/continuum foundation)
- **PR #102** (`orda-aska`, updated `2026-12-29T15:50:05Z`: *"Entropic Madelung follow-up: curvature walls fail beyond spherical symmetry; a clock wall gives charged black holes a healthy, regular interior"*)
- **PR #103** (`ahrazzle`, our draft: *"entropic Madelung obstructions, finite-resolution identities and Lean blueprint"*)
- **PR #104** (`orda-aska`: *"entropic Madelung connections, a saturation exponent for the wall, and a sharper coarse-graining bound"*)
- Also inspect our shipped `Door 38` reversible coarse-graining & symplectic integrator study (`../door38_symplectic_coarse_grain/`, `Foundation-0/physics0#26`) and `Foundation-0/gravity` (read-only inspection via `gh api` / shallow clone) to identify exact mathematical bridges!

## Mission: Steelman, Stress-Test, and Push `orda-aska`'s Clock-Wall Breakthrough Beyond Spherical Symmetry!
Follow **Laws 2, 3, 4, and 5 strictly** (zero handwaving, zero vocabulary smuggling, exact symbolic + numerical + algebraic proofs):

### Pillar 1 — Exact Symbolic & Geometric Audit of `orda-aska`'s Clock-Wall Charged Regular Black Hole (PR #102)
1. **Extract the exact metric, clock-wall lapse/potential, stress-energy tensor $T_{\mu\nu}$, and field equations** from PR #102 & PR #104.
2. **Exact Curvature & Energy-Condition Verification (`SymPy` exact rational/symbolic):**
   - Compute exact closed-form expressions for the Ricci scalar $R$, Ricci-squared $R_{\mu\nu}R^{\mu\nu}$, Kretschmann scalar $K = R_{\mu\nu\rho\sigma}R^{\mu\nu\rho\sigma}$, and Weyl-squared $C_{\mu\nu\rho\sigma}C^{\mu\nu\rho\sigma}$ across the entire regular interior ($r \to 0$, inner/Cauchy horizon $r_-$, outer horizon $r_+$, and asymptotic infinity $r \to \infty$).
   - Audit EVERY classical energy condition (NEC, WEC, SEC, DEC) and sound speed $c_s^2 = dp/d\rho$ across all radii — identify EXACTLY which energy conditions hold, which (if any) fail in the regular core (recall Penrose/Borde/Dymnikova singularity theorems require SEC violation or topology/causality shift!), and whether any superluminal or ghost instability appears.

### Pillar 2 — The Ultimate Stress Test: Beyond Spherical Symmetry (Mass Inflation & Axisymmetric Kerr-Newman Rotation!)
`orda-aska` proved in PR #102 that *curvature walls fail beyond spherical symmetry* and proposed a *clock wall* instead. Now ask the **million-dollar GR question**:
1. **Cauchy-Horizon Mass-Inflation Stability (Poisson–Israel / Ori / Carballo-Rubio–Di Filippo–Liberati–Visser):**
   - Compute the exact surface gravity $\kappa_-$ at the inner horizon $r_-$ of the clock-wall charged black hole!
   - Remember the classic regular-BH crisis: if $\kappa_- \neq 0$, linear/nonlinear ingoing null perturbations suffer **exponential mass inflation** $m(v) \sim e^{\kappa_- v}$ at the Cauchy horizon (making the regular interior unstable!), UNLESS the inner horizon is **extremal / degenerate ($\kappa_- = 0$, inner-extremal regular BH)** OR the clock wall dynamically enforces $\kappa_- = 0$ / finite backreaction!
   - **Determine definitively (exact analytical proof + high-precision numerical Ori/Poisson-Israel null-shell integration):** Does `orda-aska`'s clock wall have $\kappa_- \neq 0$ (triggering mass inflation) or $\kappa_- = 0$? If $\kappa_- \neq 0$, **construct the exact minimal clock-wall deformation / saturation-exponent law (bridging PR #104's saturation exponent!) that enforces $\kappa_- = 0$ (degenerate inner-extremal clock-wall regular BH) WITH finite Kretschmann & Weyl scalars AND healthy exterior weak-field limit!**
2. **Axisymmetric Kerr-Newman / Newman-Janis Extension (Rotating Clock-Wall Black Hole!):**
   - Lift `orda-aska`'s static spherical clock-wall metric to an **axisymmetric stationary rotating metric** (via exact Gurses–Gursey / Newman–Janis / Boyer–Lindquist modification of the clock factor $\Phi(r, \theta)$).
   - Test **ring-singularity resolution at $(r=0, \theta=\pi/2)$**: compute exact symbolic Kretschmann $K(r, \theta)$ and Weyl $C^2(r, \theta)$ along BOTH the polar axis ($\theta = 0$) AND the equatorial plane ($\theta = \pi/2$)!
   - **Discover & prove cleanly:** Does the spherical clock wall remain regular on the equatorial ring $(r=0, \theta=\pi/2)$ when $a \neq 0$, OR does an exact **anisotropic ring obstruction** appear (just like curvature walls failed beyond spherical symmetry!), and what exact $(r, \theta)$-covariant clock-wall invariant resolves the rotating ring singularity cleanly?!

### Pillar 3 — Exact Finite-Resolution Coarse-Graining & Entropic Madelung Bridge (`PR #103` × `PR #104` × `physics0#26`)
1. Bridge `orda-aska`'s **sharper coarse-graining bound & saturation exponent** (PR #104) with our **exact finite-resolution Madelung identities** (PR #103) and **reversible symplectic coarse-graining** (`physics0#26`):
   - Prove the exact inequality relating coarse-graining scale $\varepsilon$, Fisher information / Bohm quantum-potential curvature $\nabla^2\sqrt{\rho}/\sqrt{\rho}$, local apparent entropy production $\Delta S_{\text{app}}(\varepsilon)$ (from deterministic fine-grained Hamiltonian flow — zero microscopic entropy increase!), and the clock-wall lapse saturation bound!
   - Deliver an exact-rational (`fractions.Fraction` / `SymPy`) proof + **pure-`Init` Lean `v4.37.1` theorem module** (`ClockWallObstructions.lean`, `import Init` only, zero `sorry`/`axiom`/`native_decide`, marked `uncompiled_source`) formalizing the exact algebraic identities (inner-horizon surface gravity criterion, saturation-exponent inequalities, discrete reversible coarse-graining entropy identity, and NEC/SEC algebraic bounds)!

### Verification & Deliverables (in current working directory)
- Write `verify_door54_clock_wall.py` (exact `SymPy` symbolic + `int`/`Fraction` + deterministic high-precision numerical Ori/geodesic checks, zero bare `assert`s) and run **R4 3-mode parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout saved to `R4.txt`).
- `DOOR54_CONTINUUM_CLOCK_WALL_REPORT.md` (required `--expect` output; Law-4 honest `N0`/`N1`/`N2` tags, clear section directly addressing `orda-aska`'s PR #102 & PR #104 ready to merge into PR #103 and cross-post to `Foundation-0/gravity`, zero em dashes, zero host paths)
- `ClockWallObstructions.lean`, `lakefile.toml`, `lean-toolchain`
- `verify_door54_clock_wall.py`, `R4.txt`, `SHA256SUMS`, `STAGING.md`.
