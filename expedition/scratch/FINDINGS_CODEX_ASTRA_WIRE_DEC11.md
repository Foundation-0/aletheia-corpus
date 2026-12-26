# Findings: `codex-astra-wire` (`codex-cli 0.177.1` / `gpt-6.3-astra` `xhigh`+`ultra` Max 20x)

- **Verdict:** `PASS` (9th first-class external CLI wired end-to-end; `$0.00` live API spend; backup `fix_id=codex-astra-wire` `10` files).
- **Live Config & Auth (`codex-cli 0.177.1`):** `codex login status` -> `Logged in using ChatGPT`; `$HOME/.codex/config.toml` sets `model = "gpt-6.3-astra"`, `model_reasoning_effort = "xhigh"`; `models_cache.json` confirms `low..persistent` incl. `ultra`; NO 5h cap, weekly reset `~5h` (`2026-12-12T03:42Z`) + `24h` reset (`2026-12-12T22:42Z`).
- **Pareto DB (`data/model_pareto_db.json`):** `12,643 B < 16,384 B` (`29` models: `26` active / `3` exhausted; sha256 `23fce6b1e780f485`). Added `codex/gpt-6.3-astra` (`P1`, `S`, `C=3`, `xhigh`, `h4_rl_allowed=true`) & `codex/gpt-6.3-astra-ultra` (`P2`, `S`, `C=10`, `gpt-6.3-astra#ultra`, `h4_rl_allowed=true`).
- **Adapter & Selector (`scripts/{ext_worker_run,select_pareto_model}.py`):**
  - `ext_worker_run.py` (sha256 `7ab184c13ac5a92c`): `CLIS` upgraded `8 -> 9` w/ `codex`; `DEFAULT_MODELS["codex"]="gpt-6.3-astra"`; RO `-s read-only` & RW `--dangerously-bypass-approvals-and-sandbox` + `--skip-git-repo-check -C <cwd> --color never --json -m gpt-6.3-astra -c model_reasoning_effort=<effort>`; supports `--thinking ultra|persistent` & `#ultra` suffix; extracts `item.completed`/`agent_message` JSONL; fail-closed `rc=2` on Anthropic/`gpt-*-luna`/`qwen4-max`/`opencode-go/*`/invalid effort.
  - `select_pareto_model.py` (sha256 `75ef5811c92500b1`): added `CLI_CANONICAL_RO["codex"]` + `C18_codex_astra_wiring_and_controls`.
  - `hooks/hygiene_policy.json` (sha256 `c294628d6f10f775`): added `codex` to `worker_clis` (`9`) & `reroute_clis` (`6`).
- **Docs, Byte Caps & Credits Ledger:**
  - `rules/AGENTS.md`: **`23,870 B < 24,000 B`** (`130 B` headroom; sha256 `81efb1e8fdd48d6c`), `9 CLIs / 14+ Families`, Codex bullet added.
  - `skills/aletheia-research/SKILL.md`: **`23,921 B < 24,000 B`** (`79 B` headroom; sha256 `b04373d18ea076ec`).
  - `skills/aletheia-research/references/QUICK_REFERENCE.md` §6/§10 (`40,147 B`, sha256 `754d1f8adf98dfe7`) + `profiles/{council-router,engineer,README,verifier}.md` + `hooks/HYGIENE.md` updated `8 -> 9` CLIs.
  - `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (sha256 `f371512070e5e015`): added `Codex Max 20x (gpt-6.3-astra)` Tier-1 entry, Matrix row, reset schedule (`2026-12-12T03:42Z` + `24h`), & §27.
- **Verification Gates (`ALL PASS`):**
  - `select_pareto_model.py --selftest` (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`): **`18/18 PASS`** across all 3 modes; `ext_worker_run.py --dry-run` `3x -I` bit-exact `PASS`.
  - Plugin test suites (`test_aletheia_mcp`: `7`, `test_context_hygiene`: `69` incl. `test_codex_argv_ro_rw_effort_guards_and_jsonl`, `test_deterministic_guards`: `8`, `test_sop12_guard`: `4`, `test_sop26_oversight_guard`: `7` = `95/95` per mode × 3 R4 modes): **`285/285 PASS`**.
  - `agy plugin validate --strict`: **`PASS`** (`skills 1 · agents 0 · rules 4 · hooks 4 · mcpServers 1 · sidecars 0`).
  - `aletheia audit-check --safety-scan --include-host-hygiene`: **`14/14` touched files `PASS`** (`0` leaks, `0` bare asserts, `0` safety findings).
