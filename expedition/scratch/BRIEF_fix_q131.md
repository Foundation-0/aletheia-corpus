# Brief: `@fix-q131` — Remediate All `P1` (3) & `P2` (5) Findings in `Track S263 / EXP-Q131` (STRICTLY DISK ONLY!)

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `AGENTS.md` Rules 3, 11, 20).

## Target & Audit Report (STRICTLY DISK ONLY — ZERO GitHub pushes/PRs/issues!)
- Target directory: `$HOME/Projects/expedition/track-s263-openrsi-physics-audit/pure_init_physics_theorems/`
- Blinded R1 Audit Report (`P0=0 | P1=3 | P2=5`): `$HOME/Projects/expedition/verification/reports/AUDIT_S263_Q131_R1.md` (`sha256:d67abf990bd157d9fb22a709dd9fa7f9af25a3bf89ac95c5424903a3592fa705`).

## Required Remediations (Read `AUDIT_S263_Q131_R1.md` in `<=120L` slices and close ALL 8 findings!)
1. **`P1-1` (`LogBounds.lean` formal `log` link & `pinsker_kl_bound_and_strict_gibbs`):**
   - Introduce a clean Pure-`Init` structure `LogModel` (or `OrderedLogLaw`) capturing the exact defining inequalities of `log` over `RatQ` (e.g., `val : RatQ -> RatQ` or an ordered-field embedding/abstract log interface with `log_mul : log (a*b) = log a + log b`, `log_one : log 1 = 0`, and `log_le_sub_one : 0 < x -> log x <= x - 1` [which also gives `1 - 1/x <= log x` via `x⁻¹`!], PLUS any needed midpoint/Padé monotonicity lemma derived directly from `log_mul` and `log_le_sub_one`!).
   - Derive the explicit rational bounds on `log 2`, `log 3`, `log 9` **as theorems** from `LogModel` (zero free hypothesis!). Notice the exact algebraic factorization `3 = (3/2) * (3/2) * (4/3)`: `log 3 = 2*log(3/2) + log(4/3) <= 2*(1/2) + 1/3 = 4/3`, hence `log 9 = 2*log 3 <= 8/3`! Similarly `2 = (5/4)*(5/4)*(32/25)` or `(4/3)*(3/2)` yields tight exact upper/lower rational bounds directly from `log_mul` & `log_le_sub_one`!
   - Fix `pinsker_kl_bound_and_strict_gibbs` to discharge `hy` (`1/20 < 3/56` or exact bound) cleanly with ZERO baked/unproven hypothesis!
2. **`P1-2` (`CycleRate.discrete_time_factor2_tur_obstruction`):**
   - Remove the free hypothesis `log9 <= 8/3`! Instead quantify over any `L : LogModel` (satisfying `log_mul`, `log_one`, `log_le_sub_one`), derive `L.log 9 <= 8/3` inside the theorem via `3 = (3/2)*(3/2)*(4/3)`, and prove the discrete-time factor-2 TUR obstruction (`96/125 < 32/25`) unconditionally for every `LogModel`!
3. **`P1-3` (`verify_physics_theorems.py`):**
   - Close ALL bypasses found in R1: inspect ALL files including `PhysicsPack.lean`, parse indented declarations, ban `instance`/`Classical`/`Classical.em`/`Classical.choice`/`open Classical` (and enforce full-env `collectAxioms` check + live `VerifyAxioms.lean` covering EVERY public declaration across all `.lean` files). Add a dedicated R5 negative test reproducing the exact `Classical.em` / indented-decl / `PhysicsPack.lean` bypass and verifying the verifier rejects it!
4. **All `5` `P2` Findings (`P2-1`..`P2-5`):**
   - `P2-1`: Fix Lean lexer handling of `s!"{sorry}"` interpolation blanking and mid-file/interpolated imports (per `AGENTS.md` Rule 11 `interp_stack`).
   - `P2-2`: Verify milestone theorem type signatures (not name-only!) and ban `variable`+`include` leakage.
   - `P2-3`: Upgrade 2D Abelian-Higgs `CommDerivRing` witness from disjoint `FPS1 x FPS1` (where `dx o dy = 0`) to a genuine bivariate polynomial ring `Poly2D` (or `RatQ[x,y]` truncated/exact) where `dx (dy f) = dy (dx f)` AND there exists an explicit witness with `dx (dy f) != 0` and `B != 0`!
   - `P2-4`: Export the `LogModel`-backed TUR theorem cleanly, prove both directions of Kolmogorov (or tighten prose to exact proven direction — zero overclaim!), and sync all prose in `STAGE1_REPORT.md` to actual Lean signatures.
   - `P2-5`: Close `resolve()` / double-read / dir `fsync` / missing R5 controls in `verify_physics_theorems.py`.

## Hard Verification Gates (CPU-ONLY, DISK ONLY — ZERO GPU, ZERO pushes/PRs, ZERO `.lake`/`__pycache__`/ELF leftovers!)
1. Build and verify Lean 4.36.0 in a private `/tmp` copy (`packages=[]`, `0` Mathlib, `lake build` RC=0 with 0 warnings, `VerifyAxioms.lean` RC=0 covering 100% of public decls + full-env `collectAxioms` `FORBIDDEN_CONSTS=0`, `<= [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`native_decide`/`ofReduceBool`/`trustCompiler`).
2. Run `3x` `python3 -I -B verify_physics_theorems.py --check --test` (`-I -B`, `-I -O -B`, `-I -B -W error`) -> bit-identical PASS, ALL R5 controls PASS (including new R5 controls for `P1-3` & `P2-1..5`).
3. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s263-openrsi-physics-audit/pure_init_physics_theorems --scripts verify_physics_theorems.py --lean-audit --strict-ancestors --safety-scan --include-host-hygiene --allow-project-import PhysicsPack` -> MUST PASS (`0` findings).
4. Clean up all `/tmp` dirs; verify 0 `.lake`/`__pycache__`/ELF files inside `expedition/`.
5. Update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and append a concise remediation receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. Close cleanly (`SOP-17`): `post_message` (`<=8` lines / `<=1500 B`, `@coordinator [done]` with updated decl count, closure of `P1-1..3` + `P2-1..5`, `3x -I` hash, `audit-check PASS`, key SHAs) + `swarm_wait` in the same final turn.
