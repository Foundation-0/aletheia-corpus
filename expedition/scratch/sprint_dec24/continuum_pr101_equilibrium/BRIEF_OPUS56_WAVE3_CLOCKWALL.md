# Task: Frontier Zero-Shared-Code Adversarial Audit & Stress-Test of `CLOCK_WALL.md` (§1–§7, Second-Order Action, 5D Spin & Spin Waves) — `Foundation-0/continuum#102` @ `d4782cb2`

You are working strictly in **pure mathematical physics, general relativity, constrained Hamiltonian systems, cosmological/black-hole perturbation theory, and exact symbolic/numerical verification** (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`).
- **DO NOT** run `lake`, `lean`, `leanchecker`, GPU workloads, `git push`, or `gh`.
- **DO NOT** edit any files outside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave3_clockwall/`.
- **STRICT ZERO-SHARED-CODE:** Do NOT copy algebra, equations, or helper routines from `verify_clock_wall.py`, `verify_clock_spin.py`, or `verify_spin_waves.py`. Read `CLOCK_WALL.md` and the peer scripts to know the exact model definition, conventions, and claims, then **derive EVERY background equation, Hamiltonian constraint, second-order perturbed action, kinetic determinant, dispersion/sound speed, and 5D spin equation from first principles** using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`SymPy`, `mpmath`, `fractions.Fraction`, `numpy`/`scipy`).
- Every script you create MUST pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s, empty stderr, byte-identical stdout across all 3 modes, zero host paths in code or outputs) so it can be shipped directly under `studies/entropic-madelung-equilibrium/analysis/peer_audit_clockwall/` in `Foundation-0/continuum#103`.

## Primary Raw Input Files (Full T0 Sources Already Captured @ `#102` HEAD `d4782cb29b`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/delta4/files/CLOCK_WALL.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/delta4/files/verify_clock_wall.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/delta4/files/verify_clock_spin.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/delta4/files/verify_spin_waves.py`
- Peer comments & context: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/DELTA4_CLOCKWALL_AND_ALETHEIA_REPORT.md`
- Our prior Wave-2 negative-flux blow-up law (for direct comparison): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave2/OPUS56_PR104_PHYSICS_WAVE2_REPORT.md`

## Core Mission: Try Honestly and Rigorously to BREAK `CLOCK_WALL.md` — Certify What Holds, Falsify What Breaks!

The author of `#102` explicitly invited us to try to break `CLOCK_WALL.md`, specifically prioritizing a **zero-shared-code derivation of §5 (the second-order action)** alongside §6 (5D spin) and §7 (wave health + spin waves). Steelman first, then apply merciless mathematical tomography across all six fronts:

### 1. First-Principles Derivation of `CLOCK_WALL.md` §5 Second-Order Action (Odd & Even Parity, ALL $\ell \ge 0$!)
- Start directly from the VCDM / constrained ADM action with clock-expansion wall $E(\phi) = E_c \sin^2(w\phi)$ (check exact conventions in `CLOCK_WALL.md`!).
- Derive BOTH the **odd-parity (axial)** and **even-parity (polar)** quadratic perturbation actions around the homogeneous Kantowski–Sachs / bouncing charged interior from scratch in `SymPy` (`clockwall_action.py`):
  - Explicitly check the **number of propagating degrees of freedom** (does the VCDM constraint truly keep 2 tensor DOF + Maxwell DOF without reviving a 3rd scalar/Ostrogradsky ghost? Check the auxiliary/Lagrange-multiplier elimination and Dirac/Ostrogradsky constraint algebra!).
  - Independently derive the **even kinetic matrix & its determinant** and compare directly with `CLOCK_WALL.md` §5's claimed formula $16 L^2 (L - 2)(L + \kappa + r^2\dot{\phi})^2 / D$ (and check ALL 81 terms of $D$ for $\ell \ge 2$!).
  - **Adversarial stress tests (try to break it!):**
    1. **Zeroes / Strong Coupling / Degeneracy:** Can $L + \kappa + r^2\dot{\phi}$ EVER vanish or change sign along a real interior trajectory (especially through the bounce $\dot{r} = 0$, or at turning points $E'(\phi) = 0$ where $\sin(2w\phi)=0$, or at $E(\phi) = 0$ / $E_c$)? If $K \to 0$ (even while remaining $\ge 0$), is there a **strong-coupling / caustic singularity** or divergence of the canonical variable?
    2. **Gradient / Laplacian Instability & Dispersion Relation ($c_r^2, c_\Omega^2$):** Positivity of the kinetic matrix alone does NOT guarantee stability! Compute the **gradient/spatial-stiffness matrix** and the radial/angular propagation speeds ($c_r^2, c_\Omega^2$, and UV dispersion $\omega^2(k_r, \ell)$) in both odd and even sectors! Check for **gradient instability ($c^2 < 0$)**, **superluminality ($c^2 > 1$)**, or **VCDM shadowy (elliptic/instantaneous) modes**!
    3. **Low Multipoles ($\ell = 0$ Monopole & $\ell = 1$ Dipole):** Check $\ell = 0$ and $\ell = 1$ explicitly! Does the VCDM constraint or gauge fixing hide a ghost, instability, or non-trivial scalar/dipole mode at $\ell = 0, 1$ where $(L - 2)$ vanishes?
    4. **Charged / Coupled Maxwell Perturbations:** Check whether `CLOCK_WALL.md` §5 included electromagnetic perturbations $\delta A_\mu$ coupled to metric perturbations (graviton–photon mixing in Reissner–Nordström / Kantowski–Sachs!) or froze the Maxwell field! If $\delta A_\mu$ was omitted or frozen, compute the coupled graviton–Maxwell kinetic & gradient matrices explicitly — does turning on $\delta A_\mu$ break positivity or create mixing instabilities?!

### 2. Background Interior Regularity, Bound Tightness & Steady Radiation ($C > 0$ and $C < 0$)
- Independently derive & numerically check (`clockwall_bg_flux.py`):
  - Exact exterior equivalence (why charged/rotating GR black holes remain exact solutions outside with $g = 2$, and exact matching/gluing across the outer/inner horizon — addressing `orda-aska`'s question #2: **what mathematically singles out or fails to single out the interior extension beyond the last outside slice?** Is there a unique analytic/junction/Hamiltonian selection, or a genuine non-uniqueness / Cauchy-problem failure at the horizon where the VCDM clock slice becomes null/characteristic?).
  - Exact minimum-radius lower bound $r^2 \ge (\sqrt{1 + 2E_c Q^2} - 1)/E_c$ for $Q \neq 0$, exact curvature invariants ($R, R_{\mu\nu}R^{\mu\nu}, K = R_{\mu\nu\rho\sigma}R^{\mu\nu\rho\sigma}$) through the bounce, and exact check of the $230\times$ long-twist-wave amplification through the bounce (does backreaction stay bounded or trigger nonlinear breakdown?).
  - Steady positive radiation from both sides AND **steady negative energy flux ($C < 0$)** (quantum stress tensor estimate): derive the exact finite-time destruction mechanism on the clock wall and contrast it directly with our Wave-2 finite-time blow-up on the logarithmic curvature wall! Does ANY bounded modification of $E(\phi)$ cure negative-flux destruction, or is there an exact structural obstruction (e.g., NEC violation vs bounded clock expansion rate)?

### 3. Independent Verification & Stress-Test of §6 (5D Two-Equal-Spins Exact Result) & §7 (Wave Health & Spin Waves)
- Independently derive from scratch (`clockwall_5d_spin.py`):
  - The homogeneous 5D Myers–Perry interior with two equal spins ($a_1 = a_2 = a$, $SU(2) \times U(1)$ squashed-$S^3$ Bianchi IX / Berger-sphere foliation!), verifying GR recovery, the exact minimum radius $r^2 \ge (\sqrt{16 + 2E_c |J|^{2/3}} - 4)/E_c$ (check every numerical coefficient: `16`, `2`, `|J|^{2/3}`, `4`!), absence of inner horizon, and bounded curvature invariants.
  - Independently derive and stress-test **§7 (`d4782cb2` — "why the clock wall keeps waves healthy, and include spin", `verify_spin_waves.py`)**: check every wave/perturbation equation, kinetic sign, gradient sign, squashing-mode stability (Berger-sphere anisotropy modes!), and whether ANY non-homogeneous / anisotropic perturbation of the 5D spinning interior develops a ghost, gradient instability, superradiant/BKL mixmaster growth, or strong coupling!
  - Check the 4D angle-averaged rotation estimate honestly: what fails or changes when you drop 5D equal-spin homogeneity for real 4D Kerr?

### 4. Mandatory SOP-27 Recursive Why-Peel (T1–T4)
- Peel the core mechanism of the clock wall (bound on the extrinsic-curvature trace / clock expansion rate $E(\phi)$ in a preferred foliation) through T1–T4: why does bounding a *first-order* geometric clock rate ($K / \phi$) avoid Ostrogradsky ghosts where *higher-derivative* curvature walls (`repaired_wall`, $f(R)$) hit either ghost/spin-2 instabilities or one-sided log blow-ups — AND what **fundamental price** does it pay (foliation/Lorentz-invariance breaking, shadowy/elliptic constraint, horizon-matching non-uniqueness, or strong coupling)?

## Output Requirements
1. Save all standalone zero-shared-code scripts (`clockwall_action.py`, `clockwall_bg_flux.py`, `clockwall_5d_spin.py`), R4 runner (`run_r4.py`), `receipts/r4.json`, and `SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave3_clockwall/`.
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/opus56_wave3_clockwall/OPUS56_WAVE3_CLOCKWALL_REPORT.md` starting with:
   `# VERDICT: OPUS56_WAVE3_CLOCKWALL_COMPLETE`
   Include: executive summary ("Did we break it?"), full claim-by-claim ledger (`CONFIRMED` / `CONFIRMED_WITH_QUALIFICATIONS` / `PARTIAL` / `FALSIFIED` / `NEW_THEOREM`), exact §5 kinetic + gradient + $\ell=0,1$ + coupled-Maxwell analysis, exact §6/§7 5D spin & spin-wave audit, negative-flux comparison vs Wave 2, SOP-27 T1–T4 bedrock table, R4 3/3 receipts, and concrete concise ping-pong draft for `#102` (and `#104` if relevant).
