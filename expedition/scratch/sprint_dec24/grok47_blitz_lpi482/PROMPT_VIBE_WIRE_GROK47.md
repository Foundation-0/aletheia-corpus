# LPI-482 Infrastructure Integration — Wire `grok` (Grok 4.7) into `ext_worker_run.py`, `vibe-swarm`, and Ledgers

## Context
PI added **Grok 4.7** via the `grok` CLI (`[REDACTED_SECRET:unix_home_path]/.local/share/mise/command-wrappers/bin/grok`, version `1.0.122 [stable]`, logged in with `grok.com`, doubled weekly usage resetting in ~9 hours; especially strong at physics, engineering, and math).

Verified CLI facts from live probes:
- Available models (`grok models`): `grok-4.7` (default), `grok-4.7-build-fast`, `grok-4.6`, `grok-4.5`.
- Effort flag: `--reasoning-effort` / `--effort` accepting `xhigh`, `high`, `medium`, `low`.
- Headless non-interactive execution: `grok --model <MODEL> --effort <EFFORT> --permission-mode bypassPermissions --no-memory --output-format json --prompt-file <PROMPT_FILE>` (or `-p <PROMPT>`).
- Note: `~/.grok/models_cache.json` shows `"context_windows": [256000, 500000]`. Inspect `grok help` / `grok inspect` / `~/.grok/` (documented CLI/config only — NEVER probe undocumented network services) to check if there is a clean CLI flag or config setting to toggle 250k vs 500k context; document whatever is verified honestly (do NOT invent fake CLI flags!).

## Concrete Tasks (Execute & Verify All)
1. **Wire `grok` into `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:**
   - Add `"grok"` to `CLIS` and implement its command builder cleanly (default model `grok-4.7`, map `--thinking` `off->low`, `low->low`, `medium->medium`, `high->high`, `xhigh|max|ultra->xhigh`, pass `--permission-mode bypassPermissions --no-memory --output-format json --prompt-file <prompt_path>` or `--cwd <cwd>` cleanly; verify exact headless behavior with a 1-second smoke run on `--cli grok --model grok-4.7 --thinking low`).
   - Make sure `ext_worker_run.py` respects all existing safety/routing/R4/0-bare-assert rules (run `grep -n -E '^[[:space:]]*assert([[:space:]]|\()'`).
   - Run existing tests for `ext_worker_run.py` in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/tests/` in 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and add a unit test covering `--cli grok` command construction and `--thinking` mapping!
   - Validate plugin with `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` (or check how plugin validate is called).

2. **Wire `grok` into `ahrazzle/vibe-swarm` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_hybrid_runtime`):**
   - Inspect `vibe_swarm/` (`vibe.py`, `supervisor.py`, `cli.py`, `tests/`) to see how cross-family ping-pongers (`vibe`, `codex`, `gemini`, etc.) are launched and parsed.
   - Add first-class `grok` (`grok-4.7`, selectable effort `low|medium|high|xhigh`) worker/ping-ponger support so Mistral Vibe swarms can natively spawn and ping-pong with Grok 4.7 workers on physics/engineering/math boards!
   - Add unit tests in `vibe_swarm_hybrid_runtime/tests/` and run the full test suite in 3-mode parity.
   - Update `README.md` (clean, apros-compliant prose if edited; zero host paths/internal IDs!) and commit cleanly on a feature branch OR keep local git status clean & ready for push (DO NOT push to GitHub yet — leave push & live `apros` audit for coordinator or report exact commit SHA so we can push cleanly).

3. **Log `LPI-482` in Ledgers & Routing Docs:**
   - Append `LPI-482` (ALIVE, Grok 4.7 Build CLI integration — physics/engineering/math frontier peer, doubled weekly limit, 9h reset, wired into `ext_worker_run.py` & `vibe-swarm`, 4 live strikes launched) to:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`
   - Update `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/references/SHIPPING_AND_OPS_CHECKLIST.md` (and a 1-line mention in `AGENTS.md` ONLY if headroom stays `<24KB` and concise — e.g. changing "All 9 external CLIs" to "All 10 external CLIs (`grok-4.7` physics/eng/math)").

4. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok47_blitz_lpi482/WIRE_GROK47_RECEIPT.md` with exact smoke-test output, 3-mode test results, `vibe_swarm` commit SHA/diff summary, and whether a documented 500k context toggle exists in `grok 1.0.122`.
