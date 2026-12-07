# Brief: `setup-qualia` — Inspect, Configure & Probe Qualia Safely (Zero Secret Leaks)

## Mandate
The user wants **Qualia** set up right now because they received a **free first month** and **usage resets tomorrow at noon ET** (`2026-12-03 17:00 UTC` — so we want it configured cleanly and know the highest-ROI way to utilize the current window before the noon ET reset!).
There is a local entry at `$HOME/Documents/aletheia/setup/qualia`.

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Strict Security & Hygiene Rules (ZERO EXCEPTIONS)
- **NEVER print, echo, log, commit, or include ANY API key, bearer token, cookie, email, or secret** in stdout, stderr, files, search queries, or board posts! Read credentials strictly in-memory inside Python (`utf-8-sig` strip for UTF-8 BOM if plain text), NEVER modify files under `$HOME/Documents/aletheia/setup/`.
- **DO NOT touch local GPU** (`CUDA_VISIBLE_DEVICES=""`).
- **DO NOT send any private code, keys, or non-public data** to Qualia during setup/probing.
- **Check H4 / Policy:** Note clearly what underlying models/providers Qualia exposes (for `SOP-11` / `H4` compliance — remember 0 Claude on RL/inference/interp/quant!).

## Exact Steps
1. **Inspect `$HOME/Documents/aletheia/setup/qualia` Safely:**
   - Check file type / directory structure (`ls -la`, `file`, metadata). Read contents strictly in memory without echoing secrets, to identify what Qualia product/endpoint/CLI/docs/key format is there.
2. **Research Official Qualia Setup & CLI/API Docs (`search_web` — zero secret strings in queries!):**
   - Look up official Qualia CLI installation, OpenAI/Anthropic-compatible API endpoints, pricing/quota/reset mechanics, models available, ZDR/privacy policy, and any `mcp` or CLI integrations.
3. **Install & Configure Cleanly (If CLI/Config Needed):**
   - If Qualia has an official CLI (e.g., `npm`, `pip`/`uv`, binary in `~/.local/bin`) or clean env/config setup, install/configure it cleanly without touching `$HOME/Documents/aletheia/setup/` and without leaving plaintext secrets inside any git repo!
   - If browser OAuth / manual token / interactive login is required, capture the EXACT command or URL for the user (do NOT hang waiting for browser input!).
4. **$0 / Zero-Waste Capability & Quota Probe:**
   - If credentials/auth are already valid, run a read-only `$0` probe (e.g., `/models`, `/me`, `/usage`, `--version`, `status`) to report:
     - Active plan / quota remaining before the noon ET reset
     - Available models & context limits
     - Rate limits, ZDR/privacy terms, and exact best ways to burn today's pre-reset quota productively for **HALO (`wc-opti` / `wc-spec`)** or **Alexandria / Interpretability** (respecting `H4` and privacy rules!).
5. **Audit & Report:**
   - Write a completely secret-free report to `$HOME/Projects/expedition/scratch/QUALIA_SETUP_REPORT.md` (exact status: `READY` / `NEEDS_USER_ACTION`, CLI/endpoint path, models/quota, privacy/H4 notes, and top concrete ways to use pre-reset quota before noon ET).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/QUALIA_SETUP_REPORT.md" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
6. **Clean Handoff (`SOP-17`):**
   - Post a `<=8`-line / `<=1,500 B` `[done]` message to `@coordinator` with status (`READY` / `NEEDS_USER_ACTION`), exact capabilities/quota/models, any user step needed, top pre-noon-ET usage plan, and report path + SHA-256.
   - Call `post_message` + `swarm_wait` in the same final turn!
