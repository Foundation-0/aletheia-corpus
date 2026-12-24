# Brief: `codex-astra-wire` (Wire `codex` CLI / `gpt-6.3-astra` `xhigh`+`ultra` into Aletheia Routing & Compute Credits)

PI announced (`2026-12-11 16:42 CST`): **`gpt-6.3-astra`** is LIVE via **`codex` CLI** (`codex-cli 0.177.1`, `[REDACTED_SECRET:unix_home_path]/.local/share/mise/command-wrappers/bin/codex`) on the **Max 20x usage plan** (default `~/.codex/config.toml`: `model = "gpt-6.3-astra"`, `model_reasoning_effort = "xhigh"`; supports `-c model_reasoning_effort=ultra` — smoke-tested live `RC=0`!).
- **Reset Windows:** Weekly limit resets in **~5 hours (`~21:42 CST` / `2026-12-12T03:42Z`)**, then another reset in **24 hours (`2026-12-12T22:42Z`)** — NO 5h cap, liberal concurrent use encouraged across Math, Physics, `aska-physical`, and Digital Intelligence (training/quantization/RL — 100% `H4`-clean, zero Claude!).

## Deliverables (Fast, Surgical, Strictly `< 24,000 B` `AGENTS.md`!)
1. **Wire `codex` as 9th First-Class External CLI into Aletheia Plugin:**
   - Update `$HOME/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json` (add `codex` / `gpt-6.3-astra` [`xhigh` default, `ultra` frontier tier], Max 20x, `H4`-clean, strong on Math/Physics/Physical-AI/Digital-Intelligence/Training/Quantization; keep JSON size `< 16,384 B`).
   - Update `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` & `scripts/select_pareto_model.py` (add `codex` CLI adapter supporting RO `-s read-only` and RW `--dangerously-bypass-approvals-and-sandbox` + `-m gpt-6.3-astra -c model_reasoning_effort=<xhigh|ultra>` + `--skip-git-repo-check`, plus unit tests in self-test!).
   - Update `$HOME/.gemini/config/plugins/aletheia-research/QUICK_REFERENCE.md` §6 and `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (SOP-11: upgrade `8 CLIs` -> `9 CLIs`, add concise `Codex (0.177.1, Max 20x): gpt-6.3-astra xhigh/ultra` line — **MUST verify `wc -c AGENTS.md < 24000`**!).
   - Update `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (add `Codex Max 20x / GPT 6.3 Astra` row & expiry/reset schedule: `~5h weekly reset 2026-12-12T03:42Z`, `24h reset`).
2. **Verify Zero Regressions:**
   - Run `3x -I -B` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `select_pareto_model.py` & `ext_worker_run.py` self-tests, `agy plugin validate --strict`, and `aletheia audit-check` on all touched files (`0` leaks, `0` bare `assert`s, `AGENTS.md < 24,000 B`).
3. **Receipt & Clean Finish (`SOP-17`):**
   - Write `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CODEX_ASTRA_WIRE_DEC11.md` with exact byte counts, SHA-256s, `3x -I` & `agy plugin validate` results.
   - Call `post_message` (`<=8L`/`<=1,500 B` `[done] @coordinator ...`) + `swarm_wait(since=7489)` in your final turn.
