# Audit Cloud / Remote Agent Capabilities Across All Installed CLIs (`LPI-172`)

Strictly READ-ONLY audit (do NOT launch any paid cloud jobs, do NOT print or leak any API keys/tokens/secrets!).

Inspect the `--help` output, subcommands, and non-secret config status of ALL installed agent CLIs on this host:
`codex`, `claude`, `vibe`, `hermes`, `devin`, `qwen`, `opencode`, `commandcode`, `muse`, `agy`, `gemini` (plus check `which jules` or any cloud-agent binaries in `$HOME/.local/bin` or PATH).

For EVERY CLI found:
1. Run `<cli> --help` and probe cloud/remote/background/web/teleport/env subcommands (e.g. `codex cloud --help`, `codex exec --help | grep -i cloud`, `claude --help | grep -iE "remote|cloud|teleport|web"`, `claude remote-control --help` if present, `devin --help`, `vibe --help`, `hermes --help`, `opencode --help`, `qwen --help`, `commandcode --help`, `muse --help`, `agy --help`, `gemini --help`).
2. Check read-only environment/list status where safe and free (e.g. `codex cloud list` if available, `devin` cloud status, etc. — NEVER create/start/submit a cloud job or spend money!).
3. Check `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` and `$HOME/Projects/expedition/scratch/CLI_PRICING_MASTER_MATRIX.md` (bounded slices!) to see what plans/credits already cover cloud execution vs what incurs extra paid billing.
4. Note whether each cloud mode can run headless non-interactively from CLI, whether it requires a pushed GitHub branch, whether it can build Lean 4 / run Python off-host, and whether H4 (`0` Claude on RL/ML/Inference/WSP) applies.

**Deliverables (MUST WRITE BOTH):**
- Full matrix & copy-paste verified CLI syntax: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi172_cloud_agents/CLOUD_AGENT_MATRIX.md`
- Compact executive summary (`<= 28 lines`!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi172_cloud_agents/CLOUD_SUMMARY.md`

NEVER print secrets, tokens, or `.env` values. Do NOT start any remote job.
