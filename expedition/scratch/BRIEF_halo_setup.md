# Brief: `halo-setup` — Run Official `whitecircle/halo@competition` `competition/setup.sh` Under `ahrazzle`

## Mandate
The user (`ahrazzle@github.com`, confirmed Luma-accepted Team Lead) authorized running the official `whitecircle/halo@competition` setup script (`competition/setup.sh`) so we have submission-eligible `ahrazzle/halo-private` + `ahrazzle/halo` repos descending from `whitecircle/halo@competition`, and can immediately move our optimization (`wc-opti`) and post-training (`wc-spec`) tracks onto proper `competition`-descended branches.

## Load Profiles First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.

## Strict Rules
- **NEVER create forks or repos by hand!** Only let official `competition/setup.sh` create `ahrazzle/halo` and `ahrazzle/halo-private` (per `whitecircle/halo@competition` `AGENTS.md:15`).
- **NEVER print tokens, cookies, or secrets.** Standalone `gh`/`git push` commands (no chaining with `&&`/`;`).
- **DO NOT touch local GPU** (`CUDA_VISIBLE_DEVICES=""`).
- **Check before executing:** Read EVERY line of `competition/setup.sh` BEFORE running it so you know every prompt, directory it clones into, required `gh` scope, and whether it pauses for a browser click to install the `halo-competition` GitHub App.

## Exact Steps
1. **Inspect Official `competition/setup.sh` & `AGENTS.md`:**
   - Fetch/clone `https://github.com/whitecircle/halo` (`competition` branch) to a temp dir (e.g. `/tmp/halo-official-ref`) or read `competition/setup.sh` + `AGENTS.md` directly via `gh api`.
   - Record exact commit SHA of `whitecircle/halo@competition` (`base_commit`) and read all of `competition/setup.sh` to understand:
     - Required working directory / args / env vars
     - Exact interactive prompts (`read`, `select`, browser URLs)
     - Whether it is safe & idempotent to re-run after GitHub App installation
     - Exact repo names it creates (`ahrazzle/halo-private`, `ahrazzle/halo`) and local clone path(s).
2. **Pre-Flight Check (`ahrazzle`):**
   - Check `gh auth status` (verify active user `ahrazzle` and token scopes — never print token).
   - Check if `ahrazzle/halo`, `ahrazzle/halo-private`, or `$HOME/Projects/halo*` already exist.
   - Check if the `halo-competition` GitHub App is already installed or needs a 1-click browser install.
3. **Run Official `competition/setup.sh`:**
   - Run official `competition/setup.sh` from `$HOME/Projects` (or exact directory prescribed by `setup.sh` so the resulting local checkout lands cleanly in `$HOME/Projects/halo-private` / `$HOME/Projects/halo`, NOT scattered in `$HOME`).
   - If `setup.sh` prompts interactively for straightforward confirmations (e.g. repo visibility/name defaults matching `ahrazzle` + official defaults), inspect the exact prompts first and handle cleanly (never bypass official rules).
   - **If `setup.sh` reaches a mandatory user browser step** (e.g., installing the `halo-competition` GitHub App via `"Only select repositories"` → `ahrazzle/halo-private` & `ahrazzle/halo`, or OAuth/Luma step):
     - Do **NOT** hang polling forever! Let repo creation finish if `setup.sh` already created them, verify `isPrivate` + ancestry on GitHub, capture the **EXACT browser URL + exact click steps** needed from the user, and confirm whether re-running `setup.sh` afterward validates the installation.
   - **If `setup.sh` completes 100% end-to-end (App already installed & verified):**
     - Verify `ahrazzle/halo-private` (`isPrivate == true`), `ahrazzle/halo` (`isPrivate == false`, `isFork == true`), remotes, and exact `competition` base commit SHA.
4. **DO NOT port `wc-opti`/`wc-spec` branches or delete `wc-opti`/`wc-spec` yet** — first confirm `setup.sh` completion + exact track branch naming convention required by `AGENTS.md` / `setup.sh` (`opt-*`, `ft-*`, metadata files like `submission.yaml` / `track.yaml` if any!) so our next worker ports cleanly with 0 wasted branches (`<=50` branch cap!).
5. **Write Receipt:**
   - Write full, clean receipt to `$HOME/Projects/expedition/scratch/HALO_SETUP_RECEIPT.md` (with `base_commit`, `ahrazzle/halo-private` + `ahrazzle/halo` URLs & `isPrivate`, local path(s), exact GitHub App status & URL if user click is needed, exact track-branch / submission file schema from `AGENTS.md`, and `sha256sum` of the receipt).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/HALO_SETUP_RECEIPT.md" --safety-scan` to verify 0 leaks.
6. **Clean Handoff (`SOP-17`):**
   - Post a `<=8`-line / `<=1,500 B` `[done]` message to `@coordinator` with: status (`COMPLETE` or `NEEDS_USER_APP_CLICK`), repo URLs + `isPrivate`, exact GitHub App URL (if click needed), local checkout path, exact branch/metadata rules, and receipt path + SHA-256.
   - Call `post_message` + `swarm_wait` in the same final turn!
