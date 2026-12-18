# LPI-130 Routing Policy & Pareto DB Update (Non-Codex Load Shift + Claude Fable 5.2 Frontier Science)

## Objective
Update the Aletheia Pareto routing DB and documentation cleanly to enforce PI directive `LPI-130` (2026-12-18):
1. **Reduce Codex non-frontier load:** Reserve Codex primarily for frontier pure-math work on `gpt-6.3-astra` (`medium|high|xhigh|ultra`). Shift medium/light/engineering/excavation/review work away from `codex/gpt-6.2-sol` and `codex/gpt-6.1-terra` onto OpenCode (limits reset: `opencode-go/glm-5.3`, off-peak `opencode-go/deepseek-v4.1-flash`, `opencode/subq-savant-1.4-free`), Hermes (`deepseek-v4.1-flash-1017`, `solar-mini4.5`, `hy4-flash:free`, `glm-5.3`, `deepseek-v4-pro`), CommandCode (`glm-5.3`, off-peak `deepseek-v4.1-flash`, `deepseek-v4-pro`, `thinkingmachines/inkling-2-mini`), Mistral Vibe (`mistral-large-4-0`), and Qwen Code (`qwen4-max` frontier math/proving, `glm-5.3`).
2. **Add/verify `claude/fable-5-2` (`claude-fable-5-2`) in Pareto DB:**
   - First check `claude --help` or existing references to `fable` in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` to confirm the exact Claude CLI model identifier (do NOT make paid LLM calls just to test; inspect local docs/configs/CLI help only).
   - Ensure `claude/fable-5-2` is registered in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json` as Tier `P2` frontier-only, strictly non-RL (`H4` permanent ban on RL/ML/inference/quant/WSP), high-cost/sparse-use (drains limits fast), specialized for extreme frontier reasoning at Astra-level or above **especially in non-math sciences (bio, physics, materials, etc.)**, while `codex/gpt-6.3-astra` leads pure math.
   - Check whether `opencode-go/glm-5.3` and `opencode-go/deepseek-v4.1-flash` are `active` (they were just marked active) and verify `codex/gpt-6.2-sol` / `codex/gpt-6.1-terra` cost/notes accurately de-prioritize them relative to OpenCode Go / Hermes / CommandCode / Vibe on non-frontier tasks!
3. **Verify Integrity:**
   - Back up `data/model_pareto_db.json` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/model_pareto_db.backup.json` before editing.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --selftest` (and `-I -O -B`, `-I -B -W error` — 3x R4 parity!).
   - Verify `--table`, `--task fast_engineering --count 4 --utc-hour 15 --utc-weekday fri`, `--task frontier_open_problem --frontier --count 5 --utc-hour 15 --utc-weekday fri`, and `--task frontier_open_problem --domain rl_ml --frontier --count 4` (confirming `fable-5-2` NEVER appears when `--domain rl_ml`!).
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md` and append a concise dated note for OpenCode limit reset (2026-12-18) + `LPI-130` routing policy (Codex frontier-only; `fable-5-2` sparse frontier non-math sciences).
   - Run `aletheia audit-check` or `agy plugin validate --strict` if applicable (do NOT touch `AGENTS.md` — it has only 34 B headroom!).

## Output
Write a concise receipt `<=25 lines` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LPI130_ROUTING_UPDATE_RECEIPT.md` summarizing exact edits, confirmed `fable-5-2` CLI model string, and all verification RC=0 results.
