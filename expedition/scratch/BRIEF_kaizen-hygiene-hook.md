# Brief: kaizen-hygiene-hook

Role: Plugin Kaizen engineer redesigning the coordinator context-hygiene hook per explicit PI architectural directive.

## PI Directive
"i think the current coordinator limit is way too restricting. the limit should be on incoming text/context, not tool calls or anything else so fundamental."

## Tasks
1. Inspect the context-hygiene hook implementation and tests inside `$HOME/.gemini/config/plugins/aletheia-research/` (locate `hooks/`, `scripts/`, `test_context_hygiene.py`, `plugin.json` / `hooks.json`, `SKILL.md`, `QUICK_REFERENCE.md`, `AGENTS.md`).
2. **Back up** every file you plan to touch under `$HOME/.gemini/config/plugins/aletheia-research/backups/kaizen-hygiene-hook/` (`manifest.json` + SHA-256s).
3. **Redesign the Guard Strictly Around Incoming Text / Context Bloat (NOT Tool-Call Counts!):**
   - Remove hard blocking limits on tool-call counts (`calls=0/2`, per-turn call caps, or blocking fundamental orchestration tools like `swarm`, `write_file`, `update_steps`, `send_message`, `read_board` short calls, or quick non-bloating metadata commands!).
   - Keep and refine protection strictly on **incoming text/context bytes** entering the coordinator's context window (e.g., warn/block only when an actual incoming response / read target / stdout payload would inject excessive context bytes — e.g., unbounded `read_file` without line bounds on large files, large `>16 KiB` single-tool incoming text, or excessive cumulative incoming text bytes per turn, with clear, practical headroom like `16 KiB`–`24 KiB` incoming text rather than choking at `4 KiB` / `2` calls on tiny board messages!).
   - Make sure tiny `read_board` messages (`~1–2 KiB` each), `reanchor_receipt.py`, `write_file` (brief creation!), `swarm` (`add`/`kill`), and normal multi-step orchestration NEVER trigger false-positive blocks!
   - Keep `AGENTS.md` strictly `< 24,000 B` (currently `23,942 B` — only touch `AGENTS.md` if wording conflicts, and keep `< 23,950 B`!). Update `QUICK_REFERENCE.md` / hook comments cleanly to reflect the new incoming-context-only policy.
4. **Update & Run Full Validation Suite:**
   - Update `test_context_hygiene.py` to thoroughly test BOTH:
     - Allowed: many normal orchestration tool calls (`>5` calls/turn), multiple small `read_board` messages, `write_file` briefs, `swarm` calls, short bounded `read_file` slices.
     - Guarded/blocked: genuinely bloated incoming text/context payloads (huge unbounded file reads, giant stdout/incoming dumps exceeding incoming-context byte threshold).
   - Run `3x` under `python3 -I -B`, `-I -O -B`, `-I -B -W error`.
   - Run `agy plugin validate --strict` on `$HOME/.gemini/config/plugins/aletheia-research` (`0` errors, `0` warnings).
   - Run `audit-check --safety-scan --include-host-hygiene` on every modified file (`0` leaks/paths/secrets).
   - Verify `stat -c%s AGENTS.md < 24000`.
5. Append concise **`Kaizen #65`** card to `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` and save receipt to `$HOME/Projects/expedition/scratch/KAIZEN_HYGIENE_HOOK_RECEIPT.md`.

## Constraints
- Roll back automatically from backups if `agy plugin validate --strict` or any test fails!
- Stay `<350K` context (`rg -n`, `<=120L` slices).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with exact hook behavior before/after, `AGENTS.md` byte size, test counts, validation RC, receipt path + SHA-256) + `swarm_wait`.
