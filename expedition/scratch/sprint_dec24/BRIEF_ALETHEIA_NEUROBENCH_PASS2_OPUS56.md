# LPI-320 + Aletheia Evolution Pass 2: NeuroBench System Transfers + Measured-Outcome ATIF Telemetry + Claim-Run SQLite Ledger (`Opus 5.6`, Non-ML)

You are building directly on top of the just-completed `LPI-318` Aletheia systems upgrade (`SUMMARY_ALETHEIA_OPUS56_UPGRADE.md` & `ALETHEIA_EVOLUTION_REPORT.md`).
**CRITICAL PRESERVATION CONSTRAINTS:**
1. **NEVER touch `rules/AGENTS.md`** (must stay exact `23,994 B < 24,000 B`).
2. **PRESERVE all `LPI-316` Nous Portal changes** (`hermes` forces `--provider nous`, fails closed `rc=2` on `openrouter`) and **ALL `LPI-318` speedups & fixes** (4 hooks `<= 165 ms`, `diagnose <= 1.2 s`, `schur_eig_router.py`, `runtime_doctor.py`).
3. **Backup every file you edit** to `~/.cache/aletheia-kaizen/backups/lpi320-neurobench-pass2/` BEFORE editing!
4. **ZERO ML/RL code or weights; 100% pure systems & verification engineering.**
5. Do NOT create or edit `Foundation-0/counterfactual-harness` (a sibling worker is building that standalone repo right now; our plugin changes live strictly in `~/.gemini/config/plugins/aletheia-research/` and `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/`).

## Primary Blueprints to Read First
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NEUROBENCH_TO_ALETHEIA_BLUEPRINT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/ALETHEIA_EVOLUTION_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kaizen_delta/KAIZEN_EPHEMERAL_REPORT_2026-12-24T141019Z.md`

## Exact Deliverables (All 5 Cleanly Implemented & Verified)
1. **NeuroBench Mandatory Zero-Label Synthetic Perturbation Self-Test in Agent Profiles (`LPI-320`):**
   - Add the concise 3-line perturbation self-test gate (`O(d)` rotation, `det=-1` mirror flip, `1.3x–3.0x` gain shift, shuffled decoy, positive-control, frame-parity) to `profiles/probe.md`, `profiles/engineer.md`, and `profiles/verifier.md` (check exact profile filenames in `~/.gemini/config/plugins/aletheia-research/profiles/`).
2. **ATIF Cached-Token/Step + Measured-Outcome Telemetry (`LPI-320` + Opus 5.6 Proposal #2):**
   - In `scripts/ext_worker_run.py`: append ONE compact JSONL telemetry record per completed/timed-out run to `~/.cache/aletheia-kaizen/atif_telemetry.jsonl` (`ts_utc`, `cli`, `model`, `rc`, `elapsed_s`, `expect_present`, `input_tokens`, `cached_tokens`, `output_tokens`, `steps`, `ctx_cliff_risk` [`>=300k`], `scope`) — fail-open (`try/except`) so telemetry can NEVER break worker execution!
   - In `scripts/select_pareto_model.py`: add `--rollup-atif` computing compact per-(cli, model) measured success rate / median latency / cache-hit ratio without bloating `data/model_pareto_db.json` (`<65,536 B`), AND **fix `select_pareto_model.py --selftest` (`23/28 -> 28/28`)** using a deterministic frozen fixture while keeping live DB validation intact!
3. **SQLite Claim-to-Run & Artifact-Hash Ledger (`Opus 5.6` Proposal #1):**
   - Add a clean pure-stdlib module `scripts/claim_ledger.py` (backed by SQLite in `$HOME/Projects/expedition/cartography/claim_ledger.sqlite` or `--db` override for tests) linking claims -> recorded run IDs -> verified SHA-256 artifact hashes -> counterfactual gate status (`decoy_passed`, `perturbation_passed`, `smoothed_slice_geomean`), with CLI subcommands (`record`, `verify`, `summary`) and a fast read-only check integrated cleanly into `runtime_doctor.py` (keeping pre-turn hooks untouched and `diagnose` fast `<= 1.3 s`!).
4. **`kaizen-delta` Bug Fixes (`#8198`):**
   - Fix `scripts/kaizen_mechanical_sync.py`: ensure `--full-verify` passes `--full-verify` through to `compile_aletheia_corpus.py`, and add active repos (`weft`, `kernels`, `quotient-lp-bounds`, `ramanujan`, `math0`) to its tracked `REPOS` list (gracefully skipping any repo not checked out locally).
   - Fix `scripts/kaizen_session_scanner.py` so `last_compaction_utc` is preserved cleanly.
5. **Full Verification Suite (Zero Regressions!):**
   - Add deterministic unit + planted-fault tests (0 bare asserts, 0 `__pycache__`) for ATIF telemetry/rollup, `select_pareto_model --selftest` (`28/28`), `claim_ledger.py` (including tampered-hash & missing-run planted faults), and `kaizen_mechanical_sync --full-verify` passthrough.
   - Run ALL plugin tests + engine tests across all 3 R4 modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`), `agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"`, `aletheia diagnose`, `reanchor_receipt.py`, and confirm hook latency stays `<= 175 ms` and `AGENTS.md` stays `23,994 B`.
   - Do NOT `git commit` or `git push` the plugin yet (keep everything cleanly verified on disk with full backup).

## Deliverable Receipt
Write a concise `<=30`-line receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_ALETHEIA_NEUROBENCH_PASS2.md`
with exact file SHA-256s, test counts (`28/28` pareto selftest + full plugin/engine 3-mode R4), latency check, and `agy plugin validate --strict` result.
