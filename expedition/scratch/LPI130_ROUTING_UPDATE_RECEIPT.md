# LPI-130 Routing Policy & Pareto DB Update Receipt — 2026-12-18

- **Backup:** `scratch/model_pareto_db.backup.json` (pre-edit, 18,283 B, sha256 `68afe985bec4e378e8871edbc122dffb05e2729b502442c2ff3732d289a62601`).
- **Pareto DB (`.../aletheia-research/data/model_pareto_db.json`, 20,785 B, sha256 `122e0b91ac148caa088999fd199a9cc92d5203f20331f5d596c2d2c9828ed6a3`):**
  - `updated` -> `2026-12-18`; confirmed `opencode-go/glm-5.3` and `opencode-go/deepseek-v4.1-flash` `active` (limit reset noted in `ro_flags`).
  - Added `claude/fable-5-2` (`model_arg="claude-fable-5-2"`, CLI string confirmed from local Claude configs/docs; `claude --help` alias `fable`): Tier `P2_heavy_frontier`, `frontier_reserve_only=true`, `relative_cost_weight=17`, `quality_band=S`, `h4_rl_allowed=false`, `avoid_for` includes `rl_ml` + all routine/non-frontier tasks, specialized for Astra+ non-math sciences (bio/physics/materials) while `codex/gpt-6.3-astra` leads pure math.
  - De-prioritized Codex non-frontier: `codex/gpt-6.2-sol` cost `4→6`, `codex/gpt-6.1-terra` cost `3→5`; `ro_flags` now state LPI-130 overflow-only / prefer OpenCode Go, Hermes, CommandCode, Vibe. Added missing route entries `hermes/glm-5.3`, `qwen/glm-5.3`, `hermes/deepseek-v4-pro`; `codex/gpt-6.3-astra` note marks frontier pure-math lead.
- **Selector R5 controls (`.../scripts/select_pareto_model.py`, 96,811 B, sha256 `19690d2bc8c720f1a04ff23b8908ea6c220ca23256631e2e08c0164f5ab20d1c`):** updated C04/C06/C12/C26 to LPI-130 active OpenCode Go, peak GLM routing, active-status atomic restore, and Codex non-frontier de-prioritization + Fable H4/P2 registration.
- **Docs:** appended §54 to `cartography/COMPUTE_CREDITS.md` (OpenCode reset 2026-12-18 + LPI-130 policy note). `rules/AGENTS.md` untouched (23,966 B, mtime 2026-12-18 00:16:44).
- **Verification (all RC=0):**
  - Selftest 3x R4 parity: `-I -B`, `-I -O -B`, `-I -B -W error` -> `PASS 26/26`, identical output sha256 `b15939d7c5a87c79e0d334387b963421dc8cefef92ba338e428e737120ec08ec`.
  - `--table`: 18 lines (<=18 limit), includes P0/P1/P2/EXHAUSTED, RC=0.
  - `--task fast_engineering --count 4 --utc-hour 15 --utc-weekday fri`: RC=0; `codex/gpt-6.2-sol`/`gpt-6.1-terra` absent; panel `muse/ember-1.1`, `hermes/solar-mini4.5`, `vibe/mistral-large-4-0`, `devin/swe-2-1`.
  - `--task frontier_open_problem --frontier --count 5 --utc-hour 15 --utc-weekday fri`: RC=0; #1 `codex/gpt-6.3-astra#xhigh`, #5 `claude/fable-5-2` (`claude-fable-5-2`).
  - `--task frontier_open_problem --domain rl_ml --frontier --count 4`: RC=0; zero `fable-5-2`/Claude entries (all-task `rl_ml` leak check = `0`).
  - `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research`: passed, RC=0.
  - `aletheia audit-check .../scripts/select_pareto_model.py --safety-scan`: RC=0, 0 safety/AST/Lean findings.
