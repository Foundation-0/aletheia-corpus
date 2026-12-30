# Task: Execute the 23-Case Round-2 Fresh Adversarial Probes for Hardened Aletheia Invariant `I3`

## Strict Guardrails
- **READ-ONLY ON `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine/`** (verify SHA-256 invariance of all 6 I3 files before and after, `0` `__pycache__` in `publish/`).
- **ZERO GPU (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`.
- Wrap EVERY Lean invocation with:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 -- <cmd>`

## Required Steps (Fast, Focused ~3–5 min)
1. Inspect and execute `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/reaudit_hy4/round2_probes/run_round2.py` under `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300` (fixing any purely harness-level typo ONLY in `reaudit_hy4/round2_probes/run_round2.py`, NEVER touching `publish/`).
2. Capture full structured output JSON + per-case table for ALL 23 fresh adversarial vectors (`Mathlib/Fake.lean` spoof, `opaque`, `Classical.choose`, `Classical.choice`, constructor index, `structure` default, `class`/`instance`, inner `↔`/`∃`/`∨`/`¬`/`if`/`match`/`let`, multi-conjunct `∧`, honest witnessed `∧`/`∃`, `generate --force` downgrade, forged `audit-check` locks).
3. Verify read-only invariance of all 6 I3 files in `publish/aletheia-s168-velocity-engine` and `0` `__pycache__` in `publish/`.
4. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/SOP27_WHY_PEEL_I3_HARDENED_REAUDIT.md` (or write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ROUND2_I3_VERDICT.md` AND update the scope note & §3 of `SOP27_WHY_PEEL_I3_HARDENED_REAUDIT.md`!) with the exact Round-2 results!

## Required Output
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ROUND2_I3_VERDICT.md` starting line 1 with:
- `# VERDICT: PASS_READY_TO_SHIP` (ONLY if ALL malicious Round-2 vectors are strictly refused AND all honest Round-2 vectors PASS!), OR
- `# VERDICT: BYPASS_FOUND_FIX_REQUIRED` (if ANY genuine bypass succeeds — give exact minimal counterexample!).
Include the full 23-case Round-2 results table and read-only SHA-256 confirmation.
