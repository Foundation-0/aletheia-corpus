# Task: Finish & Verify Kaizen Hybrid A+B (`kaizen_mechanical_sync.py` + `profiles/kaizen-ephemeral.md` + Post-Compaction Delta Trigger)

A prior worker already drafted `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py` (`41,942 B`) before timing out. Finish, audit, wire, and verify the full Hybrid A+B overhaul cleanly:

1. **Audit & Verify `kaizen_mechanical_sync.py`:**
   - Inspect `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py` for cleanliness, R4 compliance (`0` bare `assert`s, `python3 -I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`), `--dry-run`, `--skip-corpus`, `--push`, `--full-verify`, `--delta-manifest-out <PATH>`, and updating `cartography/kaizen_watermark.json` cleanly (without breaking any existing fields used by `reanchor_receipt.py` or `epistemic_health_check.py`).
   - Run all 3 Python flag modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `--skip-corpus --delta-manifest-out /tmp/test_kaizen_delta.json` (inspect JSON validity, then delete `/tmp/test_kaizen_delta.json`!).
2. **Create `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/kaizen-ephemeral.md`:**
   - Concise, razor-sharp profile for a **fresh ephemeral post-compaction epistemic Kaizen worker**:
     - NEVER runs deterministic mechanical updates (those live in `kaizen_mechanical_sync.py` with `0` LLM tokens!).
     - Reads ONLY the post-compaction delta (`delta_manifest.json`: new corpus/scratch files, new commits, new PRs, new inbox items, new board messages since last compaction watermark).
     - Audits specifically for: (a) process/code inefficiencies & system tweaks, (b) missed cross-track convergences & breakthroughs, (c) unpushed GitHub work/PRs or missing trackers, (d) any other oversights.
     - Writes compact report, posts `<=10L` `[done]` to `@coordinator`, and gets `swarm kill`ed immediately (no persistent stale context!).
3. **Wire Post-Compaction Protocol (`reanchor_receipt.py` + `post_compaction_reanchor.py`):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/reanchor_receipt.py` and any `post_compaction` hook under `$HOME/.gemini/config/plugins/aletheia-research/`.
   - Wire Turn-1 post-compaction so it:
     (a) displays the compact delta-since-last-compaction line (`kaizen_delta: new_files=N since=<ts>`), AND
     (b) instructs `@coordinator` to spawn a **fresh ephemeral `kaizen-delta` worker** (`profiles/kaizen-ephemeral.md`, non-blocking!) over ONLY that delta + run `kaizen_mechanical_sync.py` asynchronously (NEVER blocking user replies!).
   - **DO NOT touch `AGENTS.md`** (it is at `23,994 B` of `<24,000 B`!) and **DO NOT race on `profiles/kaizen-core.md`** if `task-81725` is editing it (Wait: check if `kaizen-core.md` already has the note; only add a concise 2-line deprecation pointer if safe!).
4. **Validate Plugin & Write Receipt:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/reanchor_receipt.py` (confirm `<= 35L`, clean exit 0).
   - Run `agy plugin validate --strict` and confirm `PASS` (`0` errors, `0` warnings, `AGENTS.md` `< 24,000 B`).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/KAIZEN_HYBRID_AB_RECEIPT.md` (`<= 30 lines`) with exact created/updated files + SHAs, R4 3-flag test timing, `reanchor_receipt.py` delta line, and `agy plugin validate --strict` PASS proof.
