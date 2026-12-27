# FRONTIER V9 — Breaking the Sabatier / BEP Electrocatalysis Scaling-Relation Wall via Dynamic Potential Resonance & Dual-Site Spillover

You are an independent frontier researcher (`claude-opus-5-6 --thinking xhigh`). Your mission is a **genuine vertical civilizational and scientific breakthrough** in electrocatalysis for carbon-free fuels and ammonia synthesis (e.g., electrochemical N2 reduction / CO2-to-C2+ / hydrogen-evolution selectivity wall): establishing the **exact mathematical and thermodynamic frontier** for breaking the static Sabatier / Brønsted–Evans–Polanyi (BEP) linear scaling wall via **dynamic periodic forcing** and **coupled dual-site spillover**.

## Working Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v9_dynamic_catalysis`
Put all final shipped artifacts cleanly inside `deliverable/`. Cap any multiprocessing/OpenMP to `<= 4` workers so host load stays healthy.

## Scientific Problem & First-Principles Physics
Static electrocatalysts obey linear scaling relations (Nørskov et al.): binding energy $\Delta G_2 = \alpha \Delta G_1 + \beta$, locking catalytic turnover frequency (TOF) beneath a universal **static Sabatier volcano ceiling**, and for eNRR / CO2RR, locking Faradaic efficiency (FE) against parasitic hydrogen evolution (HER) because strong `*N2H`/`*CO` binding simultaneously strengthens `*H` adsorption!
Dynamic catalysis (Dauenhauer et al., periodic potential/binding oscillation $\Delta G_1(t)$) and bifunctional dual-site spillover promise to break the Sabatier ceiling — **YET** the field lacks an exact, thermodynamically airtight, second-law-verified theory specifying:
1. **When dynamic forcing ACTUALLY breaks the static Sabatier & FE ceiling vs. when microscopic reversibility / capacitive charging work $W_{\text{cap}} = \frac{1}{2} C_{\text{dl}} (\Delta U)^2 f$ completely wipes out the net energy efficiency gain!**
2. **Exact optimal periodic waveform & resonance frequency** $f^*$ (and whether asymmetric square / sawtooth / multi-harmonic waves strictly beat sinusoidal forcing on BOTH net TOF AND net Gibbs energy efficiency $\eta_G$ including double-layer capacitive loss!).
3. **Exact comparison against decoupled dual-site spillover** (Site A activates intermediate, surface diffusion hops to Site B for desorption/hydrogenation, respecting strict Wegscheider / De Donder cycle-closure thermodynamic consistency so ZERO perpetual-motion-of-the-second-kind smuggling is possible!).

## Required Breakthrough Deliverables (`deliverable/`)
1. **Thermodynamically Airtight Microkinetic ODE/DAE Engine (`microkinetic_engine.py`):**
   - Implement exact nonlinear mean-field microkinetics for:
     - **Model 1 (2-intermediate catalytic cycle under BEP scaling):** Exact Butler–Volmer + Frumkin lateral interaction kinetics with **strict Wegscheider / De Donder thermodynamic cycle closure** ($\prod_j K_j = \exp(-\Delta G_{\text{rxn}} / RT)$ at every instantaneous potential $U(t)$!).
     - **Model 2 (Competing eNRR / CO2RR vs. parasitic HER selectivity network):** Coupled adsorption competition for active sites (`*`, `*H`, `*A`, `*AH`, product vs `H2`), computing exact periodic-limit-cycle TOF, Faradaic efficiency (FE), ohmic + kinetic overpotential, **AND real double-layer capacitive switching power** $P_{\text{cap}}(f, \Delta U)$ with realistic $C_{\text{dl}} \in [10, 60]\,\mu\text{F/cm}^2$!
     - **Model 3 (Bifunctional Dual-Site Spillover):** Exact coupled Site-A / Site-B ODEs with reversible spillover hopping obeying exact detailed balance!
   - Enforce strict periodic-steady-state (limit cycle) convergence (`|theta(T) - theta(0)| < 1e-10`), exact site conservation ($\sum \theta_i(t) = 1$), exact mass/charge conservation, and exact Second-Law entropy production ($\dot{S}_{\text{gen}} \ge 0$ at every timestep AND integrated over a full period!).
2. **Discovery & Honest Energy-Efficiency Audit:**
   - Map the **exact Pareto frontier of (TOF, Faradaic Efficiency, Net Gibbs Energy Efficiency $\eta_G$ including capacitive double-layer loss!)** across:
     - Optimal static single-site catalyst (the classical Sabatier volcano peak).
     - Dynamic sinusoidal, symmetric square, and optimized asymmetric pulsed waveforms across frequencies $f \in [10^{-2}, 10^6]\text{ Hz}$ and realistic $C_{\text{dl}}$.
     - Bifunctional dual-site spillover (static AND dynamically coupled!).
   - Answer cleanly and brutally honestly: **At what exact capacitive-loss-to-turnover threshold $\Gamma_{\text{cap}} = C_{\text{dl}} (\Delta U)^2 / (n F \Gamma_{\text{site}})$ does dynamic catalysis STOP yielding a net energy gain, and where does dynamic + dual-site genuinely shatter the static Sabatier + HER ceiling?**
3. **Exact Mathematical Theorems & Lean 4 Blueprint (`THEOREM_AND_LEAN_BLUEPRINT.md` + `symbolic_theory.py`):**
   - Prove exact analytical bounds (checked in SymPy / exact rationals, zero bare `assert`s):
     - **No-Free-Lunch Equilibrium Theorem:** At zero net thermodynamic driving force ($\Delta G_{\text{rxn}} = 0$), exact microscopic reversibility proves $\text{TOF}_{\text{avg}} = 0$ for ANY static catalyst, while periodic forcing MUST dissipate strictly positive work $W_{\text{in}} > 0$ per driven cycle (exact Second-Law inequality!).
     - **Exact High-Frequency & Low-Frequency Asymptotic Limits** (Jensen-averaged rate constants at $f \to \infty$, quasi-static average at $f \to 0$) AND **exact necessary algebraic condition on the BEP slope $\alpha$ and transfer coefficient $\beta$ for a finite-frequency resonance peak strictly above BOTH $f \to 0$ and $f \to \infty$ limits!**
     - **Exact Capacitive Efficiency Cutoff Inequality** bounding net Gibbs efficiency $\eta_G(f)$ in closed form!
4. **Zero-Shared-Code Independent Verifier (`independent_verifier.py`) + Negative Controls:**
   - Independent Python/SciPy script (zero imports from `microkinetic_engine.py`, zero bare `assert`s) checking exact De Donder / Wegscheider thermodynamic consistency, site/charge conservation, limit-cycle closure, Second-Law positivity, and rejecting >= 10 crafted adversarial violations (broken detailed balance creating a perpetual-motion ratcheting catalyst at $\Delta G=0$, omitted $C_{\text{dl}}$ loss, violated site conservation, non-converged transient pretending to be steady state).
5. **Sealing (`run_all.py`, `FINDINGS.md`, `README.md`, `SHA256SUMS`):**
   - `python3 -I -B run_all.py` reproduces everything cleanly in `<= 60 s`; verify under `-I -B`, `-I -O -B`, `-I -B -W error`.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`; write honest, crisp Raz-voiced `deliverable/FINDINGS.md` (`<= 42` lines) and `deliverable/README.md` (zero em-dashes, zero internal IDs, zero `/home/` paths, honest `N0`/`N1` prior-art tagging vs Ardagh/Dauenhauer 2019–2023 dynamic catalysis & Nørskov scaling theory) passing `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
   - Generate & verify `deliverable/SHA256SUMS` (`100%` OK). Finish with `exit 0` cleanly!
