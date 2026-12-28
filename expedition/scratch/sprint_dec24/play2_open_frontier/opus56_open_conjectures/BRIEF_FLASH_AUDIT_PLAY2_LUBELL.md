# Blinded 7-Gate Audit — Sharp Lubell Forbidden-Triple Rigidity Lean Package

You are an independent adversarial verifier performing a blinded 7-gate pre-PR audit.
**CRITICAL EXECUTION RULE:** NEVER call `self.wait`; run synchronous bash commands only.

## Target Package
- Package directory (for `Foundation-0/math0` PR `studies/lubell-forbidden-triple-rigidity/`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/`
- **ALSO AUDIT 3RD-PARTY CANDIDATE (PI JUST APPROVED 3RD-PARTY PR POSTING!):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/held_candidate/` (`Bridge.lean` and notes for `google-deepmind/formal-conjectures` `#12704` / PR `#12705`):
  - Check live `google-deepmind/formal-conjectures` PR `#12705` / issue `#12704` + `CONTRIBUTING.md` + `LICENSE` (`Apache-2.0`) via read-only `gh api` (DO NOT post anything — audit only!).
  - Verify `held_candidate/Bridge.lean` has zero `sorry`, zero custom axioms, zero leaks/internal IDs, and matches `formal-conjectures` formatting/header conventions (report exact verdict separately as `3RD_PARTY_CANDIDATE_VERDICT: PASS/NEEDS_FIX`!).
- **TIME BUDGET & EFFICIENCY:** Cap every non-Lean command at `<= 60s`. Remove any stale `/tmp/audit_lubell_*` first (`rm -rf /tmp/audit_lubell_lean /tmp/audit_lubell_check.py`). For `lake build --wfail` and `leanchecker --fresh`, run ONE clean `lake build --wfail` inside `/tmp/audit_lubell_lean/` (wrapped in `--pool lean --timeout-seconds 300`), then run `$HOME/.local/bin/leanchecker --fresh` ONCE on the root module `LubellRigidity` (and any unimported leaf modules only, NOT redundantly re-checking already-transitively-checked submodules one by one — check `LubellRigidity.lean` imports first! Max 2 parallel processes if needed, NEVER `xargs -P5`). Aim to finish the ENTIRE audit and write `BLINDED_AUDIT_PLAY2_LUBELL.md` within `<= 12 minutes`! Clean up `/tmp/audit_lubell_*` before finishing.

## Mandatory 7 Gates (Read-Only on `deliverable/`, Re-Verify `SHA256SUMS` After Runs!)
1. **Gate 1 — Manifest & File Hygiene:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` (must be 100% OK before and after audit!).
   - Verify 1:1 census (every non-manifest file listed in `SHA256SUMS`, excluding `.lake/` if present — wait: check if `.lake/` build artifacts were accidentally left inside `deliverable/`! Flag as R1 if `.lake/` or `__pycache__` or `.pyc` or symlinks or weights exist!).
2. **Gate 2 — Leak, Secret, Host-Path & Internal-ID Scan (R1):**
   - Recursive case-insensitive scan across ALL files in `deliverable/` for `/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em dashes (`—`), `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `LPI-`, `PLAY1`, `PLAY2`, `PLAY3`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`, `sprint_dec24`, `expedition`, `open_frontier`, `../`.
   - Zero hits allowed!
3. **Gate 3 — Prose Gate (`apros`):**
   - Run `python3 -I -B $HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every `.md` file in `deliverable/` (`README.md`, `PR_BODY.md`, etc.). Must pass with 0 failures and 0 warnings.
4. **Gate 4 — Independent Lean 4.37.1 Clean Build, `leanchecker --fresh`, Axiom Audit & Statement Fidelity (R2):**
   - Copy `deliverable/` to `/tmp/audit_lubell_lean/` (so `deliverable/` stays untouched!).
   - Inside `/tmp/audit_lubell_lean/`, run clean build (`lake build --wfail`) wrapped via `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec --timeout-seconds 600 -- lake build --wfail`.
   - Run `$HOME/.local/bin/leanchecker --fresh` (under the same `--pool lean` guard) on the root/all modules and confirm RC=0!
   - Inspect EVERY Lean file for: `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `native_decide`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`.
   - Run an independent `#print axioms` check file in `/tmp/audit_lubell_lean/` on EVERY headline theorem (`strong_lubell`, `lubell_gt_one_iff`, `lubell_famM`, `famM_injective`, `lubell_eq_max_iff`, `second_value`, `whole_lattice`, `weak_lubell`, `ramsey_number`, `noTriple_iff_weak_order`, and the 5 refuted false variants)!
   - **CRITICAL ANTI-VACUITY STATEMENT AUDIT:** Read the exact Lean definitions of legal family, forbidden triple (`NoTriple` / three pairwise incomparable? Or chain/poset condition from `arXiv:2612.37543`?), Lubell weight, `F_M`, and EVERY headline theorem statement! Verify mathematically (no trusting prose!) that the Lean definitions are non-vacuous and faithfully match Conjecture 1.5 of `arXiv:2612.37543` and the claimed `lubell_gt_one_iff` classification!
5. **Gate 5 — Independent Zero-Shared-Code Computational Spot-Check & Python R4 Parity:**
   - Write an independent scratch Python script (`/tmp/audit_lubell_check.py`, delete after) directly from the mathematical definition to exhaustively verify `n = 3, 4, 5` (all legal families on `2^n - 2` proper nonempty subsets) and confirm exact counts of families with Lubell weight `> 1`, max weight `1 + 1/C(n, 2)` for `n = 4, 5`, and `≤ 1` for `n = 3`.
   - Run the deliverable's Python tests/verifier in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1` on a temp copy (or verify `deliverable/` has zero `__pycache__` after) and confirm 0 bare `assert`s.
6. **Gate 6 — Prior-Art & Scope Honesty:**
   - Verify `README.md` and `PR_BODY.md` honestly acknowledge prior written proofs (`Matthew-Eucaristo`, `Infinilux`, `LyLyTM`) and do NOT falsely claim "first proof of Conjecture 1.5", while accurately stating what is newly formalized (full `Init`-only Lean proof about actual set families + `lubell_gt_one_iff` classification + `second_value` for all `n ≥ 6` + `whole_lattice` + 5 refuted variants).
7. **Gate 7 — Final Verdict & Cleanup:**
   - Remove `/tmp/audit_lubell_lean/` and `/tmp/audit_lubell_check.py`.
   - Re-verify `sha256sum -c SHA256SUMS` inside `deliverable/`.
   - Write the complete audit report to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/BLINDED_AUDIT_PLAY2_LUBELL.md`
   - Put a clear `## VERDICT: PASS` (ONLY if `R1 = 0` and `R2 = 0`) or `## VERDICT: FAIL` at the top with a 7-gate table and exact remediation steps if anything fails.
