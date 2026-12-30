# Continuation: Finish Verification & Report for Hardened Aletheia Invariant I3 (`B1/B2/B3`)

## Context
The previous run (`BRIEF_OPUS56_I3_HARDEN.md`) implemented the hardening changes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` (`aletheia/hypothesis_witness.py`, `aletheia/claims_lock.py`, `aletheia/cli.py`, `aletheia/audit_check.py`, `tests/test_hypothesis_witness_i3.py`, `tests/test_claims_lock_r5.py`) and timed out mid-test-run right after updating `I3_INNER_PREMISES` (`test_inner_premises_are_listed_and_refused`).

## Scope & Strict Guardrails
- **Pure Lean 4 / Formal Verification / Static Verifier Engineering ONLY** (zero ML/RL/inference/WSP).
- Working repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` (branch `feat/claims-lock-and-planted-faults`).
- **DO NOT touch, revert, stash, or commit any pre-existing uncommitted files** unrelated to Invariant `I3`. **DO NOT `git commit` or `git push`**.
- Keep `PYTHONDONTWRITEBYTECODE=1` (`python3 -I -B`), zero `__pycache__`, `WEIGHTS=0`, zero `[REDACTED_SECRET:unix_home_path]` paths in repo code/tests.
- Wrap every Lean / `lake` / `ALETHEIA_LEAN_E2E=1` invocation with:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 -- <cmd>`

## Required Steps (Finish Cleanly & Quickly — Budget ~8 min)
1. Inspect the current I3 edits in `aletheia/hypothesis_witness.py`, `aletheia/claims_lock.py`, `aletheia/cli.py`, `aletheia/audit_check.py`, `tests/test_hypothesis_witness_i3.py`, `tests/test_claims_lock_r5.py` and verify every B1, B2, and B3 requirement from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/SOP27_WHY_PEEL_ALETHEIA_I3.md` and `BRIEF_OPUS56_I3_HARDEN.md` is cleanly finished.
2. Fix any remaining test failure (e.g. `test_inner_premises_are_listed_and_refused`) so ALL unit tests pass cleanly.
3. Run full **R4 3/3** parity (`python3 -I -B tests/run_all.py`, `python3 -I -O -B tests/run_all.py`, `python3 -I -B -W error tests/run_all.py`) — confirm 100% PASS with identical counts.
4. Run real **Lean 4.36.0 E2E** (`ALETHEIA_LEAN_E2E=1`) under `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300` — confirm 100% PASS.
5. Re-run the independent auditor's exact bypass probes (`scratch/sprint_dec24/aletheia_i3_opus56/adversarial_probes/probe_i3.py` and `probe_lock_and_source.py` read-only — do NOT edit those original files!) saving outputs into `scratch/sprint_dec24/aletheia_i3_opus56/harden_verify/`, proving B1, B2, and B3 are now ALL strictly refused while legitimate non-vacuous theorems pass cleanly.
6. Run `claims-lock planted-faults` (both source and real Lean mode) confirming every planted fault (including B1/B2/B3 additions) is caught.
7. Clean any stray `__pycache__` in `publish/` and `scratch/sprint_dec24/aletheia_i3_opus56/`.
8. Write the final verified report to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/OPUS56_ALETHEIA_I3_HARDENED_REPORT.md`
   Start line 1 with `# VERDICT: PASS_I3_HARDENED` (or `# VERDICT: BLOCKED`), including exact root-cause fixes for B1/B2/B3, exact SHA-256 of every modified/added I3 file, before/after results on every bypass vector from `SOP27_WHY_PEEL_ALETHEIA_I3.md`, exact R4 3/3 + Lean 4.36.0 E2E + planted-fault kill counts, and honest residual soundness scope (Law 4).
