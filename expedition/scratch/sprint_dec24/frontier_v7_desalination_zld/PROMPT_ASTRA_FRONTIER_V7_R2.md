# FRONTIER V7 ROUND 2 — Adversarial Verification, Lean 4 Formalization, & Sealing of Seawater Desalination / ZLD Second-Law Breakthrough

You are the independent Round 2 adversarial verifier and Lean 4 formalizer (`gpt-6.3-astra`). A Round 1 researcher produced a complete coupled OARO/ZLD solver, Second-Law / ICP theory, independent thermodynamic verifier, and Lean blueprint in `deliverable/` (10 files, `32/32` theory tests passed in `theory_results.json`, `Pitzer W_min = 1.944 kWh/m^3` at 87.04% recovery, `Pi_dT_bar = 241.21 bar`).

## Working Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v7_desalination_zld`

## Mandatory Adversarial & Upgrading Objectives
1. **Run & Attack Round 1 Deliverables First**:
   - Inspect `deliverable/run_all.py`, `deliverable/THEOREM_AND_LEAN_BLUEPRINT.md`, `deliverable/verification_results.json`, `deliverable/theory_results.json`, `deliverable/coupled_oaro_zld_solver.py`, `deliverable/second_law_icp_theory.py`, and `deliverable/independent_thermo_verifier.py`.
   - Run `python3 -I -B run_all.py` and verify whether every single conservation law (water mass, salt mass, Pitzer chemical potential / osmotic pressure, hydraulic + concentration-polarization entropy generation, Second-Law positivity $\dot{S}_{\text{gen}} \ge 0$, and $W_{\text{actual}} \ge W_{\min}^{\text{Pitzer}}$) holds to tight tolerance.
2. **Adversarial Stress & Refutation Suite (`deliverable/r2_adversarial_audit.py`, zero shared code with Round 1!)**:
   - Independently re-verify from scratch (zero imports from Round 1 code; zero bare `assert`s):
     - Pitzer NaCl thermodynamic activity / osmotic pressure / $W_{\min}$ up to `250 g/L` (~`4.5–5.5 mol/kg` near halite saturation!), checking whether Round 1's Pitzer parameters match literature Pitzer (1973)/Archer (1992) values within tight bounds and checking halite saturation / gypsum scaling ceilings!
     - Independent spatial quadrature check of the winning architecture profiles in `deliverable/profiles.json` (water balance, salt balance, local ICP mass-transfer equation $J_w = A(\Delta P - \Delta \pi_{\text{eff}})$, and exact entropy-generation decomposition: hydraulic pumping + transmembrane + ICP + ECP + stage-mixing losses!).
     - Adversarial sensitivity & failure audit: test fouling / structural parameter degradation ($S \to 2S, 3S$), salt permeability degradation ($B \to 2B$), pump efficiency drop ($\eta_p = 0.85 \to 0.75$), and feed temperature swings (`15 C` to `35 C`). Report honestly where the architecture wins vs. where it breaks!
     - Negative controls (>= 12 crafted violations: violating Second Law, negative entropy generation, broken salt balance, impossible ICP inversion, super-saturated halite breach) — confirm the verifier rejects 100% of them!
3. **Lean 4 Formalization (`deliverable/DesalinationSecondLaw.lean` + `leanchecker --fresh`!)**:
   - Formalize the core exact algebraic / rational Second-Law and ICP threshold theorems from `deliverable/THEOREM_AND_LEAN_BLUEPRINT.md` in standalone Lean 4 (zero `sorry`, zero custom axioms, compiled via `lake build` or `lean` and verified with `$HOME/.local/bin/leanchecker --fresh`!).
   - Keep the Lean file crisp and fast to compile (use pure Lean 4 / `Std` or existing project Mathlib without pulling new deps; check `$HOME/Projects/expedition/scratch/sprint_dec24/frontier_v1_gfm_grid_theorem/deliverable/GFMTheorem.lean` as a reference for clean zero-dependency fast Lean 4 style!).
4. **Hygiene, Reproducibility, & `apros 0/0` Sealing**:
   - Zero bare `assert`s in any shipped `.py` file; verify `python3 -I -B run_all.py`, `python3 -I -O -B run_all.py`, and `python3 -I -B -W error -m py_compile *.py`.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write crisp, honest, Raz-voiced `deliverable/FINDINGS.md` (`<= 42` lines) and `deliverable/README.md` (zero em-dashes, zero internal IDs, zero `/home/` paths, honest scope: NaCl Pitzer thermodynamics, scaling/fouling limits, exact prior-art OARO/LSRRO/COMRO context tagged honestly `N0`/`N1`).
   - Gate BOTH `deliverable/FINDINGS.md` and `deliverable/README.md` with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS).
   - Generate `deliverable/SHA256SUMS` covering all shipped files (excluding `__pycache__`) and verify `sha256sum -c SHA256SUMS` 100% OK.
   - Start `deliverable/FINDINGS.md` or end your output with a clear `VERDICT: PASS` / `VERDICT: PARTIAL` / `VERDICT: FALSIFIED`.
