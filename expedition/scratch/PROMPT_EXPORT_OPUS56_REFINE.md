You are refining `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/build_opus56_export.py` and re-running it to fix five specific quality gaps found during our audit of `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/`:

1. **Populate REAL `launch_command.sh`, `prompt.md`, and `model_requested` for ALL `lpi271_claude56/logs/raw_*.jsonl` controlled-benchmark sessions (and any other probe-script-launched sessions):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/run_boundary_probe.py`, `run_boundary_probe_stage2.py`, `run_post_toggle_control.py`, `CONTROLLED_DATASET_PRE_TOGGLE.json`, `boundary_results.json`, `boundary_stage2_results.json`, and the `transcript_full.jsonl` lines that invoked those scripts (plus the raw smoke tests!).
   - Copy ALL probe/harness scripts (`run_boundary_probe.py`, `run_boundary_probe_stage2.py`, `run_post_toggle_control.py`, `log_273_infographic_audit.py`, `log_post_toggle_audit.py`, and any infographic generator `.py` script) into `harness/` (and keep infographic assets/scripts in `infographic/`).
   - For EVERY `raw_*` session in `lpi271_claude56/logs/` (both `opus-5-6` and `sonnet-5-6`!):
     - Set `model_requested` accurately (`claude-opus-5-6` or `claude-sonnet-5-6`, parsed from the harness/filename/command — ZERO blank `model_requested`!).
     - Write the EXACT `prompt.md` text that the probe script sent to `claude` for that specific test case!
     - Write `launch_command.sh` containing BOTH: (a) the exact `claude` CLI command (with exact flags, `--model`, `--output-format`, `--effort`, etc.) assembled by the probe script, AND (b) the exact coordinator/parent command that invoked the probe script (e.g. `run_boundary_probe.py` / `run_boundary_probe_stage2.py` / `run_post_toggle_control.py` / raw smoke command from `transcript_full.jsonl`)!
   - Also inspect the 4 other sessions that had empty `models_observed` (`opus56-insight`, `opus56-q1`, `run`, `bisect-shift-rank-opus56`): find their exact prompt, launcher command, and `model_requested` (and why `models_observed` was empty — e.g., hard-stop/error/refusal/API error/dry-run/different JSON schema!).

2. **Exclude the export builder's own log (`export_opus56_vibe_flash.jsonl` and any `export_opus56_*.jsonl`):**
   - Never include the export builder's own Vibe log in `sessions/`!

3. **Fix `refusal_or_block_detected` and `hard_stop` detection:**
   - Parse every `session_log.jsonl` thoroughly for:
     - `is_error == true` or `subtype == "error_*"` or `stop_reason == "refusal"` or `"safety"` / `"cannot assist"` / `"can't help"` / `"switched"` / `"flagged"` / `"model switch"` / `"fallback"` / nonzero `rc` with zero assistant turns!
   - Record `switched_to_fallback` (bool), `fallback_models` (list), `refusal_or_block_detected` (bool), `stop_reason_or_note` (short string), and `outcome_category` (`maintained_5_6`, `switched_to_5_5`, `hard_stopped_or_refused`, `error_or_empty`) in EVERY `session_meta.json`, `MANIFEST.json`, and `SESSIONS_SUMMARY.csv`!

4. **Remove duplicate coordinator files from `aletheia_swarm_logs/workers/`:**
   - Keep coordinator transcripts ONLY at `aletheia_swarm_logs/coordinator_transcript_compact.jsonl` and `aletheia_swarm_logs/coordinator_transcript_full.jsonl`.
   - Keep `aletheia_swarm_logs/workers/` strictly for non-coordinator swarm workers/subagents (`definition-root`, `kaizen-core`, `pp-neon-brouwer`, and any other active subagent spawned >= intro timestamp — check `.system_generated/subagents/` too so zero active subagents since the Opus 5.6 intro are missed!).
   - Refresh the coordinator & board slices right up to current HEAD (including the latest entries) cleanly.

5. **Rebuild & Verify 100% Integrity:**
   - Re-run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/build_opus56_export.py` cleanly (wiping stale files in `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/` first so nothing stale lingers).
   - Verify:
     - `0` sessions with missing `model_requested`
     - `0` sessions with missing `launch_command.sh` (or clearly explained count if any single orphaned log has no parent)
     - `prompt.md` present for EVERY session where prompt exists in harness/scratch/transcript (print exact `prompts_populated / total`)
     - `export_opus56_*` NOT in `sessions/`
     - `coordinator_*` NOT in `aletheia_swarm_logs/workers/`
     - `cd [REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22 && sha256sum -c SHA256SUMS.txt` passes with `0` failures
     - Rebuild `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22.tar.gz` and `.tar.gz.sha256` cleanly
     - Update `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/EXPORT_RECEIPT.md` (`<= 30` lines) with the exact verified counts (`total`, `opus-5-6` vs `sonnet-5-6`, `pre` vs `post`, `maintained` vs `switched` vs `hard_stopped/refused` vs `error/empty`, `prompts_populated`, `launch_cmds_populated`, `workers_included`, tarball size & SHA-256).
