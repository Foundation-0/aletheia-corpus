# Brief: `wave11-pr-publisher` — Publish Batch 3B (9 Brand-New Public Org Repositories)

## Mission
Publish 9 verified, locally committed brand-new public org repositories to GitHub (`Foundation-0`, `Moissanite-Labs`, `aska-physical`) under `SOP-11b` / `SOP-14` / `SOP-15` / `SOP-24`.

## Mandatory Gates Before Pushing Each Repo
1. Load `$HOME/.gemini/config/skills/apros/SKILL.md` (`SOP-24`) before writing any repo description, README tweak, or Breakthrough Tracker `#1` issue body.
2. Verify each local repo cleanly:
   - `git status --short` clean on `main` (never leave untracked junk or `__pycache__`).
   - Quick hygiene check: zero `/home/`, zero secrets, zero binary model blobs (`WEIGHTS=0`), zero internal IDs (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), zero model/vendor names in README/issues. If any leak appears in README/docs, patch cleanly, re-seal `SHA256SUMS`, and commit before pushing.
   - Verify `sha256sum -c SHA256SUMS` and `$HOME/.local/bin/aletheia audit-check <repo_dir>` (`PASS`).
3. Create each public org repo (`gh repo create <org>/<name> --public --description ...`, skip create if already exists), set `origin`, push `main`, and open Breakthrough Tracker issue `#1` (`SOP-15`) in crisp `apros` prose (concrete verified numbers, scope, honest limitations, open directions; zero internal IDs/host paths/model names).
4. Keep commands bounded and context `<250K`.

## Target Repositories (9 Total — Batch 3B)
1. `Moissanite-Labs/moe-routing-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5f-moe-routing-certs`
2. `Foundation-0/info-theory-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5h-info-theory-certs`
3. `Foundation-0/lie-algebra-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5i-lie-algebra-certs`
4. `Moissanite-Labs/attention-exact-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5k-attention-exact-certs`
5. `Foundation-0/nullstellensatz-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5m-nullstellensatz-certs`
6. `aska-physical/metamaterial-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5l-metamaterial-certs`
7. `Moissanite-Labs/sparse-obs-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5o-sparse-obs-certs`
8. `Foundation-0/mechanism-game-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5p-mechanism-game-certs`
9. `aska-physical/photonics-abcd-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5q-photonics-abcd-certs`

## Output & Completion Protocol
1. Write a compact receipt (`<=30` lines: repo URL, pushed `main` SHA, `SHA256SUMS` + `audit-check` status, Breakthrough Tracker `#1` URL for all 9 repos) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE11_PR_PUBLISHER_DEC11.md`
2. In your final turn, call BOTH `post_message` (`<=8` lines, `<=1,500 B`, `@coordinator [done]` + URLs + SHAs + receipt path & SHA-256) AND `swarm_wait(since=<head>)`. Never end with `tool_calls=[]`.
