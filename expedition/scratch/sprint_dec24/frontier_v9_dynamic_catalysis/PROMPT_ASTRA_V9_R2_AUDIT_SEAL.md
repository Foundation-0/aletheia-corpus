# Independent Cross-Family Adversarial Audit, Lean 4 Proof & Seal: Dynamic Electrocatalysis Beyond the Sabatier/BEP Wall

You are an independent physical-chemistry, dynamical-systems, and Lean 4 auditor (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, max 4 worker processes).
Attempt to BREAK every claim, kinetic ODE, thermodynamic consistency / detailed-balance check, Faradaic/energy-cost calculation, and Sabatier-wall breakthrough claim!

## Primary Deliverable Directory Under Audit
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v9_dynamic_catalysis/`
- `deliverable/catalysis_kernel.c` (32 KB)
- `deliverable/dynamic_catalysis_solver.py` (30 KB)
- `deliverable/independent_verifier.py` (41 KB)
- Reference context (original problem specification & intermediate scans): `PROMPT_OPUS56_FRONTIER_V9_DYNAMIC_CATALYSIS.md` and `work/`

## Mission (Run, Audit, Formalize in Lean 4, and Seal Cleanly in `deliverable/`)
1. **Compile, Execute & Inspect Existing Solver + Verifier:**
   - Read `deliverable/catalysis_kernel.c`, `deliverable/dynamic_catalysis_solver.py`, and `deliverable/independent_verifier.py`.
   - Compile `catalysis_kernel.c` with `-O2 -Wall -Wextra -Werror` (fix any UB, warnings, or integer/buffer bugs and document every fix honestly!).
   - Run `dynamic_catalysis_solver.py` and `independent_verifier.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (ensure ZERO bare `assert`s — replace any bare `assert`s with explicit `if not cond: raise RuntimeError(...)`).
2. **Adversarial Thermodynamic & Kinetic Audit (`deliverable/audit_verifier.py`):**
   - Write a completely independent pure-Python verifier (`deliverable/audit_verifier.py`, ZERO shared imports from existing modules, ZERO bare `assert`s) that checks:
     - **Microscopic Reversibility / Detailed Balance:** Does every periodic forcing waveform strictly obey thermodynamic path consistency (De Donder / Eyring / Butler-Volmer / BEP scaling relations) with ZERO hidden Maxwell-demon free energy injection?
     - **True Net Energy Cost (Capacitive Double-Layer Charging + Ohmic Losses + Waveform Switching Work):** Does dynamic forcing actually beat the static Sabatier/BEP peak on *net turnover per Joule* (or energy-adjusted current density), OR does capacitive charging / RC filtering (`f_c = 1/(2 pi R_s C_dl)`) / Frumkin lateral interactions / mass-transport diffusion kill the apparent turnover gain? Be brutally honest!
     - **Linearized vs Nonlinear Periodic Floquet / Limit-Cycle Convergence:** Independently verify periodic steady-state convergence, time-step sensitivity (check 2x finer step!), and compare exact nonlinear periodic TOF vs static Sabatier optimum across frequency and amplitude sweeps!
     - **Negative / Tampered Controls:** Include tampered thermodynamic-violation / broken-detailed-balance / wrong-BEP-slope controls and verify 100% rejection.
3. **Lean 4 Formal Verification (`deliverable/DynamicCatalysis.lean`):**
   - Reuse the locally installed Lean 4 toolchain (see `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable/lean` — ZERO network downloads!).
   - Formalize the core exact algebraic theorems of dynamic vs static catalysis (e.g., static Sabatier volcano upper bound for linear 2-state/3-state microkinetics, Jensen / convexity condition for when periodic modulation can exceed the static peak vs when linear/quasi-static averaging cannot, and exact thermodynamic/capacitive power lower bound).
   - Build and check with `$HOME/.local/bin/leanchecker --fresh` -> save output to `deliverable/lean_replay.txt` (`RC=0`, ZERO `sorry`, ONLY standard axioms!).
4. **Complete External-Clean Sealed Deliverables (`deliverable/`):**
   - Create `deliverable/run_all.py` (clean entrypoint running C build, solver, `independent_verifier.py`, and `audit_verifier.py` deterministically; passes `-I -B`, `-I -O -B`, `-I -B -W error` with byte-identical JSON receipts!).
   - Write (ZERO internal IDs like `V9`/`R1`/`R2`/`R4`/`Track S*`/`SOP-*`/`LPI-*`, ZERO `/home/` paths, ZERO em-dashes U+2014):
     - `deliverable/THEOREM_AND_LEAN_BLUEPRINT.md`
     - `deliverable/AUDIT_FINDINGS.md` (honest `VERIFIED` / `PARTIAL` / `OBSTRUCTION` verdict, every confirmed number, every caveat/obstruction caught, honest `N0`/`N1` novelty accounting vs Dauenhauer/Ardagh/Abdelrahman/Qi/Sabatier literature)
     - `deliverable/FINDINGS.md` (`<=35` lines executive summary with exact numbers, falsifiers, Lean theorem count, verdict)
     - `deliverable/README.md` (external-ready reproduction guide)
   - Verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` returns `0/0 PASS` on `README.md`, `FINDINGS.md`, `AUDIT_FINDINGS.md`, and `THEOREM_AND_LEAN_BLUEPRINT.md`.
   - Remove any temporary `.so`/object/build caches that aren't part of the clean source bundle (or ensure `run_all.py` builds into temp/cleanly) and generate `deliverable/SHA256SUMS` passing `sha256sum -c SHA256SUMS` (`RC=0`)!
