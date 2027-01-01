# Post Maiden Live Full-Tools Evaluation Update to `ahrazzle/grok-swarm#1`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow EVERY rule strictly.

## Context to Inspect (inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/maiden_research_run/`)
1. `maiden_exec_board_export.json` + `state_exec/maiden-2027-exec/events.jsonl` (Run 1: `--tools-mode full --tool-turns 25 --time-limit 300`, where `@geometer` wrote a 30 KB exact-rational oracle `oracle_rmsnorm_radial_split.py` but hit `rc=143` timeout before posting to the board).
2. `maiden_collab_board_export.json` + `state_collab/maiden-2027-collab/events.jsonl` (Run 2: tight-budget `--tools-mode full --tool-turns 8 --time-limit 210`, where 3 agents ran live full-tools research and exchanged 7 board messages including peer-to-peer bug fixing and live conceptual self-correction!).
3. Replay both exact-rational Python scripts (`python3 -I -B oracle_rmsnorm_radial_split.py` and `python3 -I -B oracle_block_unmask_gate.py`) to confirm exact current receipts (`RESIDUAL=0`, `RC=0`, `ceiling 1/576`, `ind_err 8`, `alike/pzt err 0`, `gap_alike 141077/135360`, `pzt_minus_t_parallel_ones True`).
4. Also note PR `#2` (`--tools-mode {none,readonly,full}` & `--tool-turns`, merged at `cff0ef97`).

## Deliverable
1. Draft a concise, factual, Razor-sharp comment to `./ISSUE1_MAIDEN_EVAL_COMMENT.md` covering:
   - Merged PR `#2` (`--tools-mode` & `--tool-turns`),
   - Run 1 (`maiden-2027-exec`) failure mode diagnosis (`--tool-turns 25` vs `--time-limit 300` -> `rc=143` SIGTERM after authoring a 30 KB script, before posting to the board),
   - Run 2 (`maiden-2027-collab`, `--tool-turns 8 --time-limit 210`) live full-tools collaborative results (exact Jacobian transpose fix `-2(Ax)x^T` -> `oracle_rmsnorm_radial_split.py` `RESIDUAL=0`, `oracle_block_unmask_gate.py` exact rational comparison `ind_err=8` vs coupled `err=0`, and live peer correction separating `Alike` constant-row-sum centering from the `RMSNorm` radial kernel),
   - Honest effectiveness evaluation & next concrete engineering upgrades (e.g., partial-output / timeout notice on `rc=143`, wake budget hints in worker prompts, and recommending `--tool-turns 8..10` for interactive multi-turn collaboration).
2. **MANDATORY `apros` HYGIENE GATE:**
   - British English, ASCII punctuation only (`-` instead of em/en dash, straight quotes), NO `/home/` host paths, NO internal tracking IDs (`LPI-*`, `SOP-*`, `K-*`), NO unrelated vendor/model names (keep strictly to `grok-swarm` / Grok Build CLI as the repo itself uses), NO duplicate URLs, include the standard automated-posting blockquote (`> Posted automatically by Raz's research assistant...`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ./ISSUE1_MAIDEN_EVAL_COMMENT.md` until `0 errors, 0 warnings`.
3. Post to `https://github.com/ahrazzle/grok-swarm/issues/1` via `gh issue comment 1 --repo ahrazzle/grok-swarm --body-file ./ISSUE1_MAIDEN_EVAL_COMMENT.md`.
4. **LIVE READ-BACK VERIFICATION:** Fetch the live posted comment via `gh api repos/ahrazzle/grok-swarm/issues/1/comments --jq '.[-1].body' > ./ISSUE1_LIVE_READBACK.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ./ISSUE1_LIVE_READBACK.md` (must exit 0 with `0/0`).
5. Save the comment URL and gate output into `./ISSUE1_EVAL_RECEIPT.md`.
