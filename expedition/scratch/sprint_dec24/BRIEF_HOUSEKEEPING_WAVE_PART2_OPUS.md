# Brief: Housekeeping Wave Part 2 (Finish Remaining Items Only!)

Working directory: `$HOME/Projects/expedition`

## Already Done by Part 1 (Verify briefly, do NOT redo!)
- `kaizen_mechanical_sync.py` already has `exact-obstructions` (`grep -c = 2`). Verify `counterfactual-harness`, `continuum`, `aletheia-s168-velocity-engine`, and per-repo `dirty_files` are present and working.
- `ext_worker_run.py` already has `stream-json` (`grep -c = 7`). Verify Hermes telemetry parsing + Codex `--effort` are clean, and run `select_pareto_model.py --selftest` + plugin tests ONCE (`1` fast pass, do not burn 10 minutes re-running slow loops).

## Remaining Items to Complete NOW
1. **Verify minor hygiene items (quick check & fix if still undone):**
   - `scratch/sprint_dec24/strike_quad_ridge_xor/SOP27_WHY_PEEL_QUAD_RIDGE.md:3`: ensure no hardcoded `/home/` path remains and `quad_rope_decay_cpu.py` is copied locally if present.
   - `~/.vibe/config.toml`: ensure dead `zai-glm-5-3-flash-vibe-free` alias is removed.
2. **Initialize & Seed `cartography/claim_ledger.sqlite` + Sync Ledgers:**
   - Note: `runtime_doctor.py claims` currently reports `claim_ledger.sqlite is not a claim ledger of version 1 (found 0)` (likely 0-byte file — inspect and initialize cleanly using `claim_ledger.py` schema/CLI!).
   - Seed it from our verified Dec 24 receipts (`weft#528`, `exact-obstructions#1`, `exact-obstructions#2`, `quotient-lp-bounds#29`, `counterfactual-harness#1`, `Paired-RoPE Hermitian Lift`, `LPI-322`, `LPI-323`, `LPI-324`, `LPI-325` + `mpai17/ankhdjet#1`, `LPI-326`, `LPI-324b+325b` GPU V1).
   - Verify `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/runtime_doctor.py" claims` returns **`status=OK`**!
   - Update `cartography/PI_INBOX.jsonl` and `cartography/PI_IDEAS_LEDGER.md` (`LPI-316..326` current statuses & PR URLs).
3. **Close `Foundation-0/math0#323` (Check if still `OPEN` first!):**
   - Check `gh pr view 323 --repo Foundation-0/math0 --json state`.
   - If still `OPEN`: read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, draft a crisp 3-line closing comment stating `ExactMatrix`, `SchurEig`, and `Chirality` graduated into `Foundation-0/exact-obstructions#1` and `#2` (429 Zero-Mathlib Lean 4 theorems, green CI), pass `verify_apros_gate.py --dupes` (`exit 0`, end with `> Automated posting by agentic team with human oversight.`, zero `@`-mentions, zero internal IDs), post via `--body-file`, verify live comment passes `verify_apros_gate.py`, and close PR `#323` (`gh pr close 323 --repo Foundation-0/math0`).
4. **Commit & Push `publish/aletheia-s168-velocity-engine` & `publish/aletheia-corpus`:**
   - In `publish/aletheia-s168-velocity-engine` (currently on `feat/claims-lock-and-planted-faults [ahead 2, behind 53]` with `18` dirty files): inspect `git remote -v`, `git branch -a`, and open PRs cleanly. Create a clean branch off up-to-date `origin/main` (e.g. `feat/neurobench-pass2-and-hygiene` — NEVER force-push!), bring over the Opus Pass 2 + sync/telemetry upgrades cleanly without losing any work, run `pytest` / engine test suite + `agy plugin validate --strict`, commit, push, and open a PR (or push to the active PR branch if appropriate).
   - In `publish/aletheia-corpus`: run `kaizen_mechanical_sync.py --full-verify` (verifies `3/3` corpus, `sha256sum`, `0` live secrets), commit cleanly on the current sync branch (or new sync branch if needed), push to origin, and ensure open PR / branch is updated cleanly.
5. Write a compact `<= 25L` receipt with exact commit SHAs, PR URLs, and `runtime_doctor.py claims` status to `$HOME/Projects/expedition/scratch/sprint_dec24/SUMMARY_HOUSEKEEPING_WAVE.md`.
