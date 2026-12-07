# Brief: SOP-12 Auto-Dispatched Cave Expedition — Evolutionary Geometric Locomotion -> Exact Math & Neural Optimization

**Role:** Geometric Mechanics & Evolutionary Locomotion Investigator (`bio-locomotion-cave`)
**Output Report:** `$HOME/Projects/expedition/scratch/BIO_LOCOMOTION_CAVE.md`
**Interposition JSON:** `$HOME/Projects/expedition/scratch/INTERPOSE_BIO_LOCOMOTION.json`
**Empirical CPU Benchmark:** `$HOME/Projects/expedition/scratch/probe_bio_locomotion_opt.py`

## PI Hypothesis (SOP-12 Auto-Dispatched — Zero Confirmation Wait!)
> Evolution refined ultra-efficient geometric movement across scales (proteins, cellular life, plankton, amoeba, sharks, cheetahs, peregrine falcons, snakes) through causal iteration without conscious awareness. Distilling these exact non-holonomic, sub-Riemannian, hydrodynamic, and elastic-catapult movement mechanisms into exact coordinate-free mathematical operators can unlock unexpected gains in mathematical geometry & neural network optimization/trajectories.

## Objectives (Laws 1-5 + SOP-16/18/19/22)
1. **Exact Mathematical Taxonomy (`OWN_TERMS_FIRST` + Law 5 Stage A -> Stage B — ZERO Biomimetic Fluff!):**
   - Strip biological names into exact differential-geometric / physical invariants across all 7 PI scales:
     1. **Microscopic (`Re << 1` — Plankton, Bacteria, Amoeba, Proteins):** Purcell's Scallop Theorem (time-reversal invariance => 1-DOF reciprocal loops give `0` displacement), **Wilczek-Shapere / Shapere-Wilczek gauge curvature (`F = dA + [A,A] != 0`)** non-reciprocal shape-space holonomy, Levinthal funneled landscapes + normal-mode hinges, Levy/run-and-tumble chemotaxis.
     2. **Snakes (Slither / Coil / Strike):** Sub-Riemannian / Chaplygin **anisotropic friction tensor (`mu_perp >> mu_par`)** converting transverse waves into longitudinal thrust + elastic coil snap-through buckling.
     3. **Sharks (Swimming / Riblets):** Universal **Strouhal invariant `St = f*A / U in [0.2, 0.4]`** (reverse Karman vortex thrust optimum) + riblet cross-stream eddy damping.
     4. **Cheetah (Spine + Tail):** Symplectic elastic stride energy recycling + **active inertial `SO(3)` tail counter-torque** during high-speed cornering (conserving forward momentum through sharp curvature turns).
     5. **Peregrine Falcon (Dive & Morphing):** Regime-dependent **morphing geometry** + **constant-bearing logarithmic spiral (`r = r_0 e^{b theta}`)** attack trajectory.
   - Explicitly list **Law-5 Rejects** (surface-level "biomimetic" metaphors that collapse to renamed SGD/Adam or fail dimensional/complexity scrutiny!).
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `CS-28` + `SOP-16`):**
   - Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Evolutionary Geometric Locomotion (Sub-Riemannian, Gauge Holonomy, Strouhal, Spiral)" --text "<domain-stripped primitives>" --json > "$HOME/Projects/expedition/scratch/INTERPOSE_BIO_LOCOMOTION.json"`
   - Cross-check against our exact verified operators (`kc-maps` Cayley/Strang-BCH, `GraPHIC` Cayley-Boris, `Hodge-MoE`, `GaugeShadow`, `Harmonic Gauge`, `incentre`, `math0`, `Bayt al-Hikma` `SOP-16`).
3. **LIVE `$0` CPU 5-Seed Empirical Falsification Probe (`probe_bio_locomotion_opt.py`):**
   - Build a clean, deterministic, gradient-call-matched (`python3 -W error -I -B`, `0` bare asserts, `CUDA_VISIBLE_DEVICES=""`) benchmark testing **3 genuine locomotion-derived geometric operators** against **tuned baselines (SGD+Momentum, Nesterov, AdamW — tuned over a fair LR grid!)** across `5` seeds on **3 nasty geometric landscapes** (1. high-curvature banana/Rosenbrock valley `kappa=10^4`, 2. ill-conditioned non-convex saddle/plateau with noisy gradients, 3. sharp-corner non-stationary target shift / mini-MLP training):
     - **Op A (`Snake Anisotropic Sub-Riemannian` `mu_perp >> mu_par`):** Decompose gradient/velocity into local tangent (`parallel` to moving direction) vs normal (`perp`); apply high transverse friction (`mu_perp`) + low longitudinal drag (`mu_par`) + **anisotropic wave-to-thrust coupling** (converting transverse energy into forward momentum along the valley!).
     - **Op B (`Purcell Non-Reciprocal Gauge Loop` `[A, B] != 0`):** Non-commuting 2-step cyclic gauge/preconditioner commutator escape on overdamped plateaus/saddles vs symmetric/reciprocal null (`1`-DOF control verifying Scallop cancellation!).
     - **Op C (`Shark Strouhal Thermostat + Falcon Constant-Angle Spiral + Cheetah Counter-Torque`):** Dimensionless oscillation-to-progress feedback (`St = A_perp / v_par` locked into `[0.2, 0.4]`) + constant-bearing angle correction + inertial counter-torque on sharp curvature turns!
   - **Honest Kill Gate:** Does ANY locomotion operator strictly beat tuned **AdamW** AND **Nesterov** on identical gradient-eval budgets across `>=4/5` seeds (not just naive SGD!)? Report **PASS / PARTIAL / FALSIFIED** with zero sugarcoating!
4. **Exact Formal Math (`Pure-Init` Lean `4.36.0`) & Neural Architecture Blueprint:**
   - Identify the cleanest exact theorem targets (e.g., discrete Purcell Scallop zero-holonomy vs non-zero commutator area, discrete anisotropic-friction forward-propulsion inequality, Strouhal efficiency bound) AND the exact cleanest neural-network trajectory/architecture unlock if any operator beats AdamW/Nesterov!

## Constraints
- Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU (`K-06`), **DO NOT touch `frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, or `AUDIT_LOG.md`** (avoid racing `#6278`!).
- Compute `sha256sum` of `$HOME/Projects/expedition/scratch/BIO_LOCOMOTION_CAVE.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `[done]` with path, SHA-256, honest PASS/PARTIAL/FALSIFIED scores vs tuned AdamW/Nesterov, and top math/NN unlock) + `swarm_wait(since=6282)` in the same turn.
