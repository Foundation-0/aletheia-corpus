# Blinded 7-Gate Independent Audit: QldpcHook (Init-Only Lean 4.37.1)

You are an independent, blinded adversarial verifier. Do NOT trust any prior report or summary; verify every gate directly from files on disk and independent code.

## Target
- Deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable/`
- Output report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_AUDIT_QLDPC_HOOK.md`

## 7 Gates (ALL REQUIRED FOR PASS)
1. **Gate 1 (Integrity & Self-Containment):**
   - Verify `sha256sum -c SHA256SUMS` inside `deliverable/` (`31/31 OK`, sorted, excludes itself, `0` strays, `0` `.lake/` or `__pycache__/`).
   - Verify `lean-toolchain` pins `leanprover/lean4:v4.37.1`, `lake-manifest.json` has `packages: []` (zero external deps), zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`, zero `unsafe`/`implemented_by`/`extern`.
2. **Gate 2 (Fresh Lean Build, Axiom Audit & `leanchecker --fresh`):**
   - Run via Lean resource guard:
     ```bash
     python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
       --exec --pool lean --wait-seconds 900 --timeout-seconds 420 -- \
       bash -c 'cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/deliverable && lake build --wfail && lake env lean AxiomAudit.lean && lake env leanchecker --fresh QldpcHook'
     ```
   - Verify `RC=0` on all three, verify `AxiomAudit.lean` actually iterates over ALL project modules/constants (not a no-op!) and rejects any axiom outside `{propext, Quot.sound}` (`0` `Classical.choice`).
   - CRITICAL: after verifying, delete `deliverable/.lake/` so `deliverable/` returns to exact `31/31 SHA256SUMS OK` state (`0` strays)!
3. **Gate 3 (Anti-Vacuity & Theorem Statement Inspection):**
   - Inspect key definitions (`Proper`, `Commutes`, `Pauli`, `Circuit`, `Hook`, `TwinChar`, `Subgroup`, `LiftedProduct`, `Averaging`, `Tradeoff`, `Bicycle`, `Collision`) and main theorems (`twin_depth_four_iff_character`, `alt4_separates`, `dih4_separates`, `circuit_commutes_iff_holonomy`, `hook_effective_distance`, `five_tradeoff`, `lp_exact_depth`, `bicycle_exact_depth`, `gross_depth`, `collision_depth_six`).
   - Verify ZERO vacuous hypotheses, ZERO tautological encodings, ZERO misnamed theorems, and 100% alignment between Lean statements and every claim in `deliverable/README.md` (including cited prior art like arXiv:2509.26494 and exact theorem counts/tables).
4. **Gate 4 (Zero-Shared-Code Independent Python Oracle):**
   - Write an independent short script (delete it before exiting! `PYTHONDONTWRITEBYTECODE=1`) checking at least 5 nontrivial claims WITHOUT importing `search/hook_oracle.py`:
     (a) `A_4` and `D_4` explicit subgroup-character vs global-character separation;
     (b) binary symplectic CNOT Pauli hook propagation on an explicit depth-5 vs depth-6 twin code showing effective distance collapse `2 -> 1` vs preserved `2`;
     (c) `m + n + (mn mod 2)` averaging bound on a small non-Abelian lifted product;
     (d) depth-7 proper commuting schedule on the `[[144,12,12]]` gross code;
     (e) depth-6 schedule with repeated products over `Z_4`.
   - Also run deliverable `search/hook_oracle.py` under all three R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and verify `0` bare `assert`s (AST check) and `0` failures.
5. **Gate 5 (Hygiene & Leak Scan):**
   - Scan every file in `deliverable/` for host paths (`/home/`, username), internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-Q*`, `AUDIT-*`, `GPU_STRIKE*`, `#45*`), secrets, and broken relative links.
6. **Gate 6 (Prose Gate):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> must be `0 failure(s), 0 warning(s), RC=0`.
7. **Gate 7 (Post-Audit Cleanliness):**
   - Delete `deliverable/.lake/`, any `__pycache__/`, and any temporary scripts. Re-run `sha256sum -c SHA256SUMS` inside `deliverable/` and verify `31/31 OK` and `0` strays.

## Output Format
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook/BLINDED_AUDIT_QLDPC_HOOK.md` (`<= 55` lines).
Line 1 MUST be strictly `# VERDICT: PASS` or `# VERDICT: FAIL`. Include a 7-gate summary table and list any blocking defects with exact `file:line`.
