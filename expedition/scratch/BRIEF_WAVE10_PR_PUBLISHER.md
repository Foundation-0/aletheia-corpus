# Brief: `wave10-pr-publisher` — Publish Batch 3A (8 Brand-New Public Org Repositories)

## Mission
Publish 8 verified, locally committed brand-new public org repositories to GitHub (`Foundation-0` and `Moissanite-Labs`) under `SOP-11b` / `SOP-14` / `SOP-15` / `SOP-24`.

## Mandatory Gates Before Pushing Each Repo
1. Load `$HOME/.gemini/config/skills/apros/SKILL.md` (`SOP-24`) before writing any repo description, README tweak, or Breakthrough Tracker `#1` issue body.
2. Verify each local repo cleanly:
   - `git status --short` clean on `main` (if not committed, commit cleanly on `main`; never leave untracked junk or `__pycache__`).
   - Quick hygiene grep: zero `/home/`, zero secrets, zero `WEIGHTS` binary blobs (`.bin`, `.pt`, `.safetensors`, `.gguf`), zero internal IDs (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), zero model/vendor names in README/issues. If any leak is found in README/docs, patch cleanly, re-seal `SHA256SUMS`, and amend/commit before pushing.
   - Run `sha256sum -c SHA256SUMS` (or regenerate `SHA256SUMS` if a doc fix changed a file) and `$HOME/.local/bin/aletheia audit-check <repo_dir>` (`PASS`).
3. Create each public org repo (skip create if already exists), add `origin`, push `main`, and open Breakthrough Tracker issue `#1` (`SOP-15`) in crisp `apros` prose (referencing concrete verified results, exact scope, and open directions — zero internal IDs/host paths/model names).
4. Check `gh api repos/<org>/<repo>/code-scanning/default-setup --jq .state 2>/dev/null` only if touching workflows (do not add duplicate `codeql.yml`).
5. Keep commands bounded and context `<250K` (use a small loop/helper script in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` if helpful; avoid dumping full file trees to stdout).

## Target Repositories (8 Total — Batch 3A)
1. `Foundation-0/galois-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5a-galois-certs`
2. `Foundation-0/elliptic-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4w-elliptic-certs`
3. `Foundation-0/modular-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5c-modular-certs`
4. `Foundation-0/polytope-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5d-polytope-certs`
5. `Foundation-0/control-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5e-control-certs`
6. `Foundation-0/p-adic-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5g-p-adic-certs`
7. `Moissanite-Labs/sub2bit-mix` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4h-sub2bit-mix`
8. `Foundation-0/clifford-stabilizer-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5j-clifford-stabilizer-certs`

## Output & Completion Protocol
1. Write a compact receipt (`<=30` lines: repo URL, pushed `main` SHA, `SHA256SUMS` + `audit-check` status, Breakthrough Tracker `#1` URL for all 8 repos) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE10_PR_PUBLISHER_DEC11.md`
2. In your final turn, call BOTH `post_message` (`<=8` lines, `<=1,500 B`, `@coordinator [done]` + URLs + SHAs + receipt path & SHA-256) AND `swarm_wait(since=<head>)`. Never end with `tool_calls=[]`.
