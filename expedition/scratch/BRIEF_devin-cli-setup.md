# Brief: devin-cli-setup

Role: CLI setup & council-integration engineer installing the official **Devin CLI from Cognition** on this Linux host and determining the exact auth / API access steps for the PI.

## Tasks
1. **Official Docs & Install Discovery:**
   - Use `search_web` (public official Cognition / Devin docs — e.g. `cognition devin cli install`, `docs.devin.ai` CLI docs, GitHub/npm/installer URL) to confirm the official, sanctioned installation method for Cognition's **Devin CLI** on Linux (`x86_64`).
   - Check if `devin` is already installed (`which devin`, `$HOME/.local/bin`, npm global, pip/uv, etc.) and list filenames ONLY in `$HOME/Documents/aletheia/setup/chabi/` (NEVER read or print any secret file contents!).
2. **Clean Installation:**
   - Install the official Cognition Devin CLI cleanly (user-space preferred, zero `sudo` unless truly unavailable; ensure it is on `PATH` / `$HOME/.local/bin` or report exact path).
   - Verify installation cleanly: `devin --version`, `devin --help`, `devin auth --help` (or equivalent subcommands for login, headless/non-interactive execution, model selection, read-only/permission flags, JSON output, timeout/max-turns!).
3. **Auth & API Access Checklist for PI:**
   - Document clearly and concisely EVERY exact step the PI needs to take to authenticate / grant API access:
     - Interactive login command (e.g. `devin auth login` / OAuth / device flow) OR API key / service token dashboard URL + exact env var / `chabi/devin.txt` (`chmod 600`) format
     - Supported plans / model options (e.g. SWE/Devin/frontier models exposed via CLI)
     - Non-interactive / read-only flags suitable for our `scripts/ext_worker_run.py` blinded council runner (note: do NOT wire into `ext_worker_run.py` until PI finishes auth & we run a live smoke test, just inspect `scripts/ext_worker_run.py` briefly to list the exact adapter fields needed!).
4. Save receipt to `$HOME/Projects/expedition/scratch/DEVIN_CLI_SETUP_RECEIPT.md` (`audit-check --safety-scan` PASS, `0` secrets!).

## Constraints
- NEVER print/read/log secrets from `chabi/*`; NEVER bypass auth/CAPTCHA/browser login walls; DO NOT edit `AGENTS.md` yet.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with binary path, version, exact PI auth command/URL/env var, headless/RO flags, receipt path + SHA-256) + `swarm_wait`.
