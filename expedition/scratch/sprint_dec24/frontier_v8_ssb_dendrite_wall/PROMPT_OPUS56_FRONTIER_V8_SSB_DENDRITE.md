# FRONTIER V8 — Breaking the Solid-State Battery Critical Current Density (CCD) Wall via Exact Coupled Chemo-Mechanical Fracture Theory

You are an independent frontier researcher (`claude-opus-5-6 --thinking xhigh`). Your mission is a **genuine vertical civilizational and scientific breakthrough** in all-solid-state lithium-metal batteries (ASSBs): attacking the **chemo-mechanical dendrite fracture wall** that prevents fast charging (`> 2–5 mA/cm^2`) in ceramic solid electrolytes (e.g. LLZO, argyrodite LPSCl).

## Working Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall`
Put all final shipped artifacts cleanly inside `deliverable/`. Cap any multiprocessing/OpenMP to `<= 4` workers so host load stays healthy.

## Scientific Problem & First-Principles Physics
Classical Monroe–Newman linear stability predicts that any solid electrolyte with shear modulus $G_{\text{SE}} > 2 G_{\text{Li}}$ should suppress dendrites — yet LLZO ($G_{\text{SE}} \approx 60\text{ GPa} \gg 2 G_{\text{Li}} \approx 6.8\text{ GPa}$) fractures at `0.5–2 mA/cm^2`! The true mechanism is **electro-chemo-mechanical coupling inside microscopic surface flaws** (Porz et al. 2017, Klinsmann et al. 2019, Shishvan / Fleck / Deshpande 2020):
1. **Electrochemical Driving Force:** Local plating overpotential $\eta_{\text{loc}}$ creates hydrostatic pressure $p_{\text{Li}} \le \frac{F \eta_{\text{loc}}}{\bar{V}_{\text{Li}}}$ inside a surface flaw of depth $a_0$ and half-width $w_0$ (with $\bar{V}_{\text{Li}} = 1.30 \times 10^{-5}\text{ m}^3/\text{mol}$).
2. **Viscoplastic Lithium Extrusion / Creep Relief:** Lithium flows out of the flaw by power-law creep ($\dot{\varepsilon} = A_{\text{cr}} \sigma^n$, $n \approx 6.6$) / Poiseuille viscous-plastic channel flow, relieving internal pressure when current density $j$ is below a critical flow-vs-plating threshold.
3. **Linear Elastic Fracture Mechanics (LEFM):** Internal pressure profile $p(x)$ along the flaw walls generates Mode-I stress intensity factor $K_I = \int_0^a G(x, a) [p(x) - \sigma_{\text{comp}}(x)]\,dx$. Fracture propagates catastrophically once $K_I \ge K_{Ic}$ (LLZO $K_{Ic} \approx 1.0\text{ MPa}\sqrt{\text{m}}$).
4. **The Dual-Ceiling / Stripping Void Trap:** Pushing stack pressure $\sigma_{\text{stack}}$ higher helps close stripping voids ($j_{\text{strip}}^{\text{void}}$) but drives lithium extrusion/shorting through pre-existing flaws; softening the interlayer lowers stress concentration but can drop interfacial contact or ionic conductance!

## Required Breakthrough Deliverables (`deliverable/`)
1. **First-Principles Coupled PDE/ODE Engine (`coupled_ccd_solver.py`):**
   - Solve the **exact coupled nonlinear boundary-value problem** along a surface flaw (and multi-flaw defect distribution): nonlinear Butler–Volmer plating with stress-shifted chemical potential ($\Delta \mu = \bar{V}_{\text{Li}} p$), power-law viscoplastic Li extrusion / lubrication flow along the flaw channel, elastic crack-opening displacement (integral equation / BVP), Mode-I $K_I$ weight-function integration, AND coupled **stripping-side void formation** (vacancy diffusion + creep replenishment under stack pressure $\sigma_{\text{stack}}$).
   - Verify spatial grid refinement convergence ($N$ vs $2N$, `< 1e-4` relative delta) and exact mass/charge/force conservation!
2. **Invention — Breaking the Plating-vs-Stripping CCD Wall:**
   - Systematically test and invent **non-trivial physical mechanisms** that simultaneously raise **BOTH plating fracture CCD AND stripping void-free CCD** on matched LLZO/LPSCl flaw distributions:
     - Baseline A: Monolithic uncoated ceramic (LLZO / LPSCl) at varying stack pressure $\sigma_{\text{stack}}$.
     - Baseline B: Uniform soft polymer/alloy interlayer.
     - **Candidate Breakthrough Mechanisms (test honestly, keep ONLY what survives!):**
       1. *Compressive surface residual stress profile* $\sigma_{\text{comp}}(x)$ (e.g., ion-exchange / thermal-mismatch toughened surface skin of depth $d_s$ vs flaw depth $a_0$, checking the exact interior tensile balance $\int \sigma_{\text{res}} dx = 0$ so you don't cheat elasticity!).
       2. *Anisotropic / graded mixed ionic-electronic interlayer (MIEC) or spatially graded viscoplastic creep-channel / lithiophilic architecture* that shifts plating nucleation depth and decouples extrusion resistance from interfacial contact.
       3. *Pulsed / modulated current waveform* (exploiting the nonlinear power-law creep exponent $n \approx 6.6$ vs linear plating accumulation — test whether pulsed charging actually raises average CCD or strictly fails by Jensen's inequality!! Prove whichever is true!).
   - Produce a matched head-to-head table across realistic flaw distributions ($a_0 \in [0.5, 20]\,\mu\text{m}$), temperatures (`20 C` to `60 C`), and both LLZO and sulfide LPSCl parameters!
3. **Exact Analytical Theory + Lean 4 Blueprint (`THEOREM_AND_LEAN_BLUEPRINT.md` + `symbolic_theory.py`):**
   - Derive **exact dimensionless scaling laws, sharp closed-form upper/lower bounds on CCD** as functions of $(K_{Ic}, a_0, w_0, A_{\text{cr}}, n, \sigma_{\text{comp}}, \kappa_{\text{SE}})$, AND an **exact mathematical obstruction theorem** (e.g., exact Jensen/convexity theorem on whether periodic current pulsing can or cannot beat DC CCD under power-law creep, AND exact self-equilibrated residual stress optimality bound!).
   - Verify every symbolic equation in SymPy/exact rationals with zero bare `assert`s.
4. **Zero-Shared-Code Independent Verifier (`independent_verifier.py`) + Negative Controls:**
   - Independent Python/SciPy script (zero imports from `coupled_ccd_solver.py`, zero bare `assert`s) checking mass/charge conservation, stress self-equilibrium ($\int \sigma_{\text{res}} dx = 0$), $K_I$ weight-function accuracy, grid convergence, and rejecting >= 10 crafted adversarial violations (impossible $K_I$ sign, un-equilibrated compressive stress cheating, negative creep dissipation, mass imbalance).
5. **Sealing (`run_all.py`, `FINDINGS.md`, `README.md`, `SHA256SUMS`):**
   - `python3 -I -B run_all.py` completes full verification in `<= 60 s`; verify under `-I -B`, `-I -O -B`, `-I -B -W error`.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`; write honest, crisp Raz-voiced `deliverable/FINDINGS.md` (`<= 42` lines) and `deliverable/README.md` (zero em-dashes, zero internal IDs, zero `/home/` paths, honest `N0`/`N1` prior-art tagging vs Porz 2017 / Shishvan 2020 / Fincher 2022 residual-stress toughening!) passing `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
   - Generate & check `deliverable/SHA256SUMS` (`100%` OK). Finish with `exit 0` cleanly!
