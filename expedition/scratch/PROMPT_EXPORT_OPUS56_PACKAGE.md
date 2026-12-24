You are building a complete, self-contained local forensic export package for the user documenting EVERY Claude Opus 5.6 and Sonnet 5.6 session run in this workspace, the infographic showing what worked vs what forced model switches, AND the full Aletheia swarm session logs starting from when Opus 5.6 was introduced.

Output destination:
- Directory: `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/`
- Archive: `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22.tar.gz` (plus `.tar.gz.sha256`)
- Compact summary receipt (`<= 30` lines): `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/EXPORT_RECEIPT.md`

Write a clean, reusable Python script at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/build_opus56_export.py` and run it with `python3 -I -B` to produce the entire package deterministically.

### Exact Requirements

1. **Locate the EXACT Opus 5.6 introduction anchor & auto-switch-off anchor:**
   - Parse `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/e0430754-5639-4194-91e2-3172eb96863c/.system_generated/logs/transcript_full.jsonl` (and `transcript.jsonl`).
   - Find the exact line/index/timestamp of the user's message introducing Opus 5.6 (contains `"new extremely capable peer"` / `"opus 5.6"` / `"sonnet 5.6"`).
   - Also find the exact line/index/timestamp of the user's message `"claude auto switch is turned off!"` so every session is tagged as `pre_autoswitch_off` or `post_autoswitch_off`.

2. **Harvest EVERY Opus 5.6 and Sonnet 5.6 session (ZERO omissions):**
   - Search BOTH:
     (a) All `run_command` invocations in `transcript_full.jsonl` (and `.system_generated/tasks/task-*.log`) from the intro anchor onward that reference `opus-5-6`, `sonnet-5-6`, `opus56`, `sonnet56`, or `claude56`;
     (b) All files across `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/`, `lpi272_opus56_math/`, `lpi274_open_frontier/`, `lpi275_crocswap_kappa/`, `lpi276_erdos_ai/`, `lpi277_opus56_frontier/`, `lpi278_jsp_and_pingpong/`, `b3_erdos23_girth7_cascade/`, plus any other `scratch/` files modified since the intro anchor whose `.jsonl` logs contain `claude-opus-5-6` or `claude-sonnet-5-6` (or whose filename indicates Opus/Sonnet 5.6)!
   - Also check `[REDACTED_SECRET:unix_home_path]/.claude/projects/` for any native Claude Code session `.jsonl` files matching the `session_id` found inside each stream-json `.jsonl` log!
   - Deduplicate by canonical log path / command invocation and sort chronologically (`001_...`, `002_...`, ...).
   - For **EACH** session, create `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/sessions/<NNN>_<slug>/` containing:
     - `launch_command.sh`: Exact verbatim initiating oneshot command line (from `transcript_full.jsonl` or `tasks/task-*.log`, including env vars, `ext_worker_run.py`, all CLI flags, or raw `claude` invocation). If a session log exists on disk without a matching `transcript_full.jsonl` command (e.g. run from a worker), reconstruct/note its exact source honestly in `session_meta.json`.
     - `prompt.md`: Verbatim full copy of the `--prompt` file (or inline prompt text if passed inline).
     - `session_log.jsonl`: Verbatim full raw `.jsonl` session log.
     - `task_wrapper.log`: Verbatim copy of the matching `.system_generated/tasks/task-*.log` (if matched).
     - `claude_native_session.jsonl`: Verbatim copy from `~/.claude/projects/...` if a matching `session_id` file exists.
     - `outputs/`: Verbatim copies of the `--receipt` file, any `--expect` files, and any generated reports/scripts/proofs directly produced by that session (keep sizes sensible; skip huge binary caches/git objects).
     - `session_meta.json`: Structured metadata including `index`, `slug`, `campaign_dir`, `timestamp_utc`, `auto_switch_era` (`pre_autoswitch_off` / `post_autoswitch_off`), `cli`, `model_requested`, `models_observed` (dict of model -> assistant message count parsed directly from `session_log.jsonl`!), `switched_to_fallback` (bool), `fallback_models` (list), `refusal_or_block_detected` (bool + short snippet if flagged/switched/stopped), `exit_code`, `elapsed_s`, `cost_usd` (if in `result` event), `cwd`, `prompt_source_path`, `log_source_path`, `task_id`, `claude_session_id`, and `files_sha256` dict.

3. **Export Infographic, Model-Card Analysis, & Launcher Harness:**
   - `infographic/`: Copy `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/e0430754-5639-4194-91e2-3172eb96863c/claude56_controlled_audit.png` PLUS all chart-generation scripts, raw audit data tables, model-card extraction summaries, and analysis reports from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi271_claude56/` (and any other infographic scripts/assets).
   - `harness/ext_worker_run.py`: Verbatim copy of `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (so every initiating oneshot command is 100% reproducible and transparent).

4. **Export Full Aletheia Swarm Logs (starting from when Opus 5.6 was introduced):**
   - Create `aletheia_swarm_logs/`:
     - `coordinator_transcript_compact.jsonl`: Exact JSONL slice of `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/e0430754-5639-4194-91e2-3172eb96863c/.system_generated/logs/transcript.jsonl` from the Opus 5.6 introduction entry through the end of the file.
     - `coordinator_transcript_full.jsonl`: Exact JSONL slice of `transcript_full.jsonl` from the Opus 5.6 introduction entry through the end of the file.
     - `swarm_board.jsonl`: Exact JSONL slice of `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/e0430754-5639-4194-91e2-3172eb96863c/.system_generated/swarm/board.jsonl` from the Opus 5.6 introduction timestamp through the end of the file.
     - `swarm_members.json` and `swarm_config.json`: Copies of `members.json` and `swarm.json`.
     - `workers/`: Inspect ALL conversation IDs referenced in `members.json` and `.system_generated/subagents/` (e.g., `kaizen-core`, `definition-root`, `sleep-paper`, and any subagents spawned at or after the Opus 5.6 intro timestamp). For every worker/subagent whose `transcript.jsonl` / `transcript_full.jsonl` under `[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/<conv_id>/.system_generated/logs/` has entries at or after the Opus 5.6 introduction timestamp, export the exact JSONL slice (`<role>_<conv_id>_compact.jsonl` and `<role>_<conv_id>_full.jsonl`)!
     - **Privacy & Security Hygiene:** Do NOT copy `.env`, SSH keys, `chabi/*`, API tokens, or `[REDACTED_SECRET:private_org_ref]/` private files into the export! Note explicitly in `README.md` and `SWARM_EXPORT_INDEX.json` that this is a **LOCAL-ONLY personal archive** (raw swarm transcripts contain local paths and private session context and must not be uploaded publicly without scrubbing).
     - Write `aletheia_swarm_logs/SWARM_EXPORT_INDEX.json` detailing the exact cutoff timestamp/step/seq, every exported swarm log file, line counts, byte sizes, and SHA-256s.

5. **Build Top-Level Index, Integrity Checksums, & Compressed Tarball:**
   - `MANIFEST.json`: Complete machine-readable manifest of the entire export (summary stats: total sessions, Opus 5.6 vs Sonnet 5.6, pre- vs post-autoswitch-off, maintained 5.6 vs switched/blocked, list of all sessions with their `session_meta`, infographic assets, swarm log index).
   - `SESSIONS_SUMMARY.csv`: Clean CSV table (1 row per session: `index,slug,timestamp_utc,era,model_requested,models_observed,switched,refusal_or_block,rc,elapsed_s,campaign_dir,launch_cmd_file,prompt_file,log_file`).
   - `README.md`: Clear, scannable guide explaining the folder layout, exact counts & findings (maintained 5.6 vs switched/stopped across pre- and post-autoswitch eras), how to inspect any session, how to verify `SHA256SUMS.txt`, and the LOCAL-ONLY notice.
   - `SHA256SUMS.txt`: Recursive SHA-256 checksums for every file inside `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/` (excluding `SHA256SUMS.txt` itself), verified via `sha256sum -c SHA256SUMS.txt` (0 failures!).
   - `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22.tar.gz` (and `.tar.gz.sha256`): Full compressed tarball of the directory.
   - `[REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22/EXPORT_RECEIPT.md` (`<= 30` lines): Exact counts, era breakdown, swarm log files & line counts, sizes (uncompressed + `.tar.gz`), tarball SHA-256, and `sha256sum -c` verification confirmation.
