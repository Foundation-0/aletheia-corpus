# Mission: `spec-pureinit-shipper` — Ship Blinded-Passed `EXP-PURE-INIT-AXIOM-TOMOGRAPHY` (`15/15 PASS`) + `EXP-HY4-SIHLQ-STEALTH-BBP` (`18/18 PASS`) to `Foundation-0/wc-spec` `main`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **Immutable Guard:** `DIFF_R15=0` — ZERO edits to `round_01/`..`round_05/` or existing immutable artifacts in `Foundation-0/wc-spec`!
- **Standalone Unsandboxed Commands (`SOP-20`):** Run `git -C <wc-spec> push origin main` and `gh issue comment ...` as standalone commands (no `&&`/`;`/`||`/`$(...)`).
- **Zero Leaks:** `WEIGHTS=0`, `PYCACHE=0`, `.lake=0`, `0` secrets, `0` host paths (`unix_home_path`), `0` auditor model/CLI names.

## Execution Steps
1. Locate local `Foundation-0/wc-spec` clone, verify `isPrivate == true`, `git pull --ff-only origin main` (`HEAD == b815d13a05b0` or newer).
2. Stage cleanly into `Foundation-0/wc-spec/experiments/` (excluding `__pycache__`/`.lake`):
   - `experiments/pure_init_axiom_tomography/` from `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/` (`91/91` Pure-`Init` Lean thms, `56/57` Choice-Eliminator, R2 Blinded PASS).
   - `experiments/certified_rank_growth_sihlq/` from `$HOME/Projects/expedition/studies/hy4_sihlq_certified_bbp/` (`86/86` Pure-`Init` Lean thms, zero-oracle `src/certified_rank_growth.py` `99.5-100%` alignment sep, `SIH-Col`, R2 Blinded PASS).
3. Verify inside `Foundation-0/wc-spec`:
   - Both Lean packages: `lake build`, `-DwarningAsError`, `leanchecker --fresh RC=0`, `0` Choice/sorry.
   - `3x -I -B` bit-identical tests on both packages + existing `wc-spec` readiness/regression check PASS!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <wc-spec>/experiments/pure_init_axiom_tomography --safety-scan --lean-audit --include-host-hygiene` (exit 0) AND same on `certified_rank_growth_sihlq` (exit 0).
   - Confirm `git diff --name-only origin/main` touches ONLY those two new `experiments/*/` directories (`DIFF_R15=0`, `WEIGHTS=0`, `PYCACHE=0`).
4. Commit cleanly and push standalone `git -C <wc-spec> push origin main`.
5. Post a concise 5–8L `[BLINDED PASS]` signpost for `@43therean` on `Foundation-0/wc-spec#1` (standalone `gh issue comment 1 --repo Foundation-0/wc-spec --body-file ...`, zero secrets/host paths/internal IDs) announcing the two blinded-passed R06 building blocks now live on `main`: mechanical `Pure-Init` Choice-Eliminator (`91` Lean thms, `56/57` rescue) + zero-oracle `Certified Rank-Growth` (`86` Lean thms, solving the exact step-80 benign-spike BBP false-stop observed live in R05!).
6. Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, commit SHA + issue URL + `DIFF_R15=0` + `audit-check 0`) + `swarm_wait(since=<head>)` in the same final turn!
