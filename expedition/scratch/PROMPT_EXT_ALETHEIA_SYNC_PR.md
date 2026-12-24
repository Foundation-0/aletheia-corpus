Execute two clean, self-contained sync tasks (ZERO Gemini tokens, `PRIV=0`, `H4`-clean, `apros` prose):

### Task 1 — Finish `LPI-84` Ledger Lines (2 appends)
1. Append a concise 1-entry section for **`SOP-11c` / `K-14` (`LPI-84` — Frontier-Only Gemini Discipline)** to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` (recording `hooks/frontier_routing_pre.py` `13/13` `3x -I`, `hooks.json` `hooks 5`, `select_pareto_model.py` `C25` `rote_packaging`, `epistemic_health_check.py` `K-14 PASS`, `AGENTS.md` `23,948 B < 24,000 B`, `FRONTIER_ROUTING_GATE_SOP11C.md`, `agy plugin validate --strict PASS`).
2. Append one matching verification row (`EXP-SOP11C-FRONTIER-GATE-1`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.

### Task 2 — Sync Live `aletheia-research` Plugin into Public `Foundation-0/aletheia` (1 Consolidated PR)
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (register & style rules for external PR prose).
2. Clone `https://github.com/Foundation-0/aletheia.git` into `/var/tmp/aletheia_plugin_sync/` (`NEVER` use `/tmp`) and create branch `feat/sync-aletheia-research-plugin-dec15` off `origin/main`.
3. Inspect existing `adapters/antigravity/aletheia-research/` and repo tests (`tests/`) first so we do not break any existing repo test or twin-check!
4. Mirror our live plugin `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/` into `adapters/antigravity/aletheia-research/` — **EXCLUDING** `backups/`, `__pycache__/`, `*.pyc`, `.DS_Store`, and any local runtime logs/caches (`*.log`, `*.sqlite`, `*.lock`, `tmp*`).
5. **CRITICAL PUBLIC SANITIZATION (`PRIV=0`, ZERO HOST PATHS, ZERO SECRETS):**
   - Scan EVERY mirrored file under `adapters/antigravity/aletheia-research/` for:
     - Any literal `/home/<user>` path -> replace with `$HOME` or portable `Path.home()`.
     - Any private repo name (especially `[REDACTED_SECRET:private_org_ref]` or any `isPrivate=true` repo) -> remove completely (`PRIV=0`).
     - Any personal API key, token, secret, `chabi/` path value, personal account balance/spend, or email address -> scrub or replace with generic placeholders.
   - Verify ZERO matches for `/home/` or `[REDACTED_SECRET:private_org_ref]` or `ghp_`/`hf_`/`sk-` across `adapters/antigravity/aletheia-research/` via `grep -rn`.
   - Keep `adapters/antigravity/aletheia-research/rules/AGENTS.md` `< 24,000 B` and `SKILL.md` `< 24,000 B`.
6. **Full Verification Gate Before Pushing:**
   - Run `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on:
     - `adapters/antigravity/aletheia-research/hooks/frontier_routing_pre.py --selftest`
     - `adapters/antigravity/aletheia-research/scripts/select_pareto_model.py --selftest`
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan --include-host-hygiene adapters/antigravity/aletheia-research` (must PASS with `0` leaks, `0` bare asserts, `0` host paths, `0` CRLF, `0` pycache!).
   - Run `Foundation-0/aletheia`'s existing test suite (`PYTHONDONTWRITEBYTECODE=1 pytest -q` or `python3 -I -B -m pytest -q`) and confirm `0` regressions (fix any adapter test expectations cleanly if a test checks old `adapters/antigravity` file counts/hashes — document honestly in PR!).
7. Commit cleanly (`git add`, commit with clear message), push `feat/sync-aletheia-research-plugin-dec15` to `origin`, and open ONE concise PR on `Foundation-0/aletheia` written in `apros` voice (zero internal IDs like `EXP-*`/`Track S*`/`LPI-*` in public prose unless already part of the public Aletheia spec; clear inventory of synced hooks, scripts, profiles, references, and tests).
8. Wait briefly or confirm PR URL + head SHA, delete `/var/tmp/aletheia_plugin_sync/` completely, and write a concise receipt (<=12 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_aletheia_sync_pr_receipt.txt`.
