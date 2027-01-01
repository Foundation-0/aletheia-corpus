# STRIKE 6 (GEMINI 4 NEON XHIGH): Excavate `tristanbuckmaster/fluid_lean` (3,806 Files — 3D Euler/Boussinesq Blow-Up) & Live Audit Issues `#26-#29` of `navier-stokes`

## Ground-Truth Raw T0 Inputs
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/repos/fluid_lean/` (3,806 files — 3D Euler blow-up, Boussinesq, `AffineCore`, Lean 4 formalisations!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/repos/navier-stokes/` (especially `lean/comparator*.json`, `lean/CellLayerChallenge.lean`, `lean/Solution.lean`, `lean/NOTICE`, `lean/README.md`)
3. Read-only inspection of live GitHub issues:
   - `gh issue view 26 -R tristanbuckmaster/navier-stokes` (Comparator gaps: 8 theorems in no comparator; `CellLayerChallenge.lean` never checked against `Solution`)
   - `gh issue view 27 -R tristanbuckmaster/navier-stokes` (`small_third` weaker than (7.27); bridge silently needs epsilon <= 1)
   - `gh issue view 28 -R tristanbuckmaster/navier-stokes` (Pin-value reparametrization `target`/`targetGap` vs l_bar)
   - `gh issue view 29 -R tristanbuckmaster/navier-stokes` (`modelLabels` Nov 20 patch 3 unwritten Prop. B.14 conditions)
   - `gh issue view 2 -R tristanbuckmaster/fluid_lean`, `gh issue view 3 -R tristanbuckmaster/fluid_lean`, `gh issue view 4 -R tristanbuckmaster/fluid_lean`

**Workspace output directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_nye_strike6_fluid_lean_neon` (create it; write ALL deliverables inside it).

## Concrete Scientific Objectives
1. **Full T0 Anatomy of `fluid_lean` (3,806 Files) vs `navier-stokes` (2,468 Files):**
   - What EXACT PDE theorems are formalised in `fluid_lean` (`euler-blowup`, `AffineCore`, Boussinesq, vorticity/enstrophy)?
   - Compare the exact formal proof machinery of `fluid_lean` vs `navier-stokes` (self-similar vs rotating-DSS `W(s+P,y)=R*W(s,R^{-1}y)`, weighted energy/coercivity, cell-layer certificates, `Challenge`/`Solution`/`comparator` discipline).
2. **Forensic Audit of Live Gaps `#26-#29` (`navier-stokes`) & `#2-#4` (`fluid_lean`):**
   - Inspect the exact Lean files referenced in `#26`, `#27`, `#28`, `#29` (`CellLayerChallenge.lean`, `Solution.lean`, `comparator*.json`, `small_third`, `target`/`targetGap`, `modelLabels`) and `#2/#4` (`fluid_lean`).
   - Determine with 100% surgical precision: (a) Is `#27` (`epsilon <= 1` silent hypothesis) satisfied automatically by the certified parameters or is it a real logical gap? (b) Which EXACT 8 theorems in `#26` are unchecked by `comparator*.json`, and does `Solution.lean` actually match their types? (c) How does `#28`/`#29` affect paper-to-Lean fidelity?
   - Produce a clean, honest **Paper-to-Lean & Comparator Fidelity Closure Report** (`FLUID_LEAN_AND_GAPS_TOMOGRAPHY.md`) — strictly read-only toward upstream repos (SOP-23: ZERO upstream issues/PRs without PI approval!).
3. **Standalone Lean 4.37.1 Formalisation (`FluidBlowupFidelityBridge.lean`, `import Init` or `import Std` ONLY, zero Mathlib, zero `sorry`, zero custom axioms):**
   - Formalise:
     (a) The **Euler / Boussinesq / Navier-Stokes Self-Similar Blow-Up Structural Comparison Theorem** (exact scaling/viscosity/dissipation dichotomy separating continuous self-similar Euler/Boussinesq from rotating-DSS viscous NS `W(s+P,y)=R*W(s,R^{-1}y)`), AND
     (b) The **`small_third` (`epsilon <= 1`) Guard & Pin-Value Reparametrization (`target`/`targetGap` <-> `l_bar`) Exact Equivalence Theorem** (including sharp counterexample when `epsilon > 1` drops the guard!).
   - Compile with `lean -o` AND verify with `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh` wrapped in:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- <cmd>` (in `/tmp/strike6_lean`, clean up after) -> `RC=0`!
4. **Dual Independent Exact Verifiers (R4 3-Mode Parity):**
   - `verify_fluid_fidelity.py` + 0-shared-code `verify_fluid_fidelity_independent.py` (`int`/`Fraction`, zero bare `assert`s, byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`).
5. **Deliverables:** `FLUID_LEAN_AND_GAPS_TOMOGRAPHY.md`, `FluidBlowupFidelityBridge.lean`, `verify_fluid_fidelity.py`, `verify_fluid_fidelity_independent.py`, `SHA256SUMS.txt`, `STRIKE6_RECEIPT.md` (`<=30 lines`).
6. **Final Swarm Handback:** Post `<=8L / <=1500B` `[done]` message on the swarm board with `STRIKE6_RECEIPT.md` path, SHA-256, `leanchecker --fresh` RC=0, and exact verdict, then call `swarm_wait`!
