# Brief: `wave8-pr-publisher` (New Public Org Repos Batch 1 + Live PR CI Fixes)

**Profile:** Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory for ALL external writing: repo descriptions, README fixes if needed, PR descriptions/comments).
**Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), **0 Lean builds**, **0 GPU usage**, **0 pushes to `main` on existing repos** (only initial `main` push on brand-new repos you create with `gh repo create`), verify `gh auth status` active account (`orda-aska`). Keep context lean (`<=120L` slices, compact outputs, `0` full-tree dumps).

## Part A — Publish 6 Brand-New Public Org Repositories (`SOP-11b` / `SOP-14` / `SOP-15`)
For EACH of the 6 already-verified local repositories below:
1. Run quick hygiene + integrity gate on the local repo (DO NOT modify verified math/C11/Python code unless a hygiene leak is found):
   - Verify `git status --short` clean, `sha256sum -c SHA256SUMS` passes 100%, `WEIGHTS=0`, `0` secrets, `0` `/home/` paths, `0` internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`, `Wave *`, `#7xxx`), `0` AI/model/vendor/CLI names in tracked files (`README.md`, code, comments).
   - Run `$HOME/.local/bin/aletheia audit-check <repo_dir>` (with `--safety-scan` if supported; 1 path argument only, no `-I` flag!).
   - If `README.md` has any hygiene leak, internal ID, or un-`apros` prose, polish it cleanly in Raz's grounded technical voice (`apros`), regenerate `SHA256SUMS`, verify `sha256sum -c SHA256SUMS`, and commit cleanly on `main`.
2. Create the public GitHub repo (check first with `gh repo view <org>/<repo>` in case it already exists — never overwrite!):
   - `gh repo create <org>/<repo> --public --description "<concise apros 1-line description>"`
   - Add `origin` remote (`https://github.com/<org>/<repo>.git`), push `main` (`git push -u origin main`).
   - Open 1 concise Breakthrough Tracker issue (`SOP-15`, `apros` prose, Law-4 novelty tag `N0`/`N1`, exact SHA-256 & key verified invariants — zero internal IDs or model names).
   - Check `gh api repos/<org>/<repo>/code-scanning/default-setup --jq .state 2>/dev/null || true` and note status.

**The 6 Repos (Batch 1):**
1. `Foundation-0/stepanov-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4e-stepanov-certs` (`7198b3ebed53`, MIT)
2. `Foundation-0/ramanujan-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4f-ramanujan-certs` (`b3c7151deb4a`, MIT)
3. `Foundation-0/positivity-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4k-positivity-certs` (`f0b2e2f73fe4`, Apache-2.0)
4. `Moissanite-Labs/flash-kv-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4q-flash-kv-certs` (`118b9325cc06`, Apache-2.0)
5. `Foundation-0/tropical-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4m-tropical-certs` (`13b84ea69724`, MIT)
6. `Foundation-0/hyperbolic-certs` — `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4o-hyperbolic-certs` (`a7affa12c1ae`, MIT)

## Part B — Fix 2 Flagged Live Open PRs (`siliquant#147` & `solved-conjectures#1668`)
1. **`Moissanite-Labs/siliquant#147`** (OPEN/UNSTABLE `5/6`, `hub-check` failed because `docs/data.json` stale after `main` moved):
   - Work in a clean temporary worktree/clone (e.g., `/tmp/fix-siliquant-147`), fetch `origin/main` and the PR branch, merge `origin/main` into the PR branch, rebuild `docs/data.json` cleanly using the repo's exact hub script, run local hub check + `aletheia audit-check`, push to the PR branch, and confirm CI turns GREEN! Delete `/tmp/fix-siliquant-147` when done.
2. **`1337isnot1337/solved-conjectures#1668`** (OPEN/DIRTY merge conflict after upstream `main` moved):
   - Work in a clean temporary clone (`/tmp/fix-sc-1668`), fetch upstream `main` and the PR branch from our fork, cleanly merge/rebase upstream `main` resolving any conflict (likely index/site manifest), re-run the `brown-mol` verification + site build check + `aletheia audit-check`, push to the PR branch, and verify PR `mergeable == MERGEABLE`! Delete `/tmp/fix-sc-1668` when done.

## Deliverable & Exit Protocol (`SOP-17`)
- Write compact receipt (`<=30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE8_PR_PUBLISH_DEC11.md` with exact live URLs, commit SHAs, tracker issue URLs, `aletheia` verdicts, and CI status for `siliquant#147` + `solved-conjectures#1668`.
- Post `<=8L` / `<=1,500 B` `@coordinator [done]` summary to the swarm board with receipt path & SHA-256, and call `swarm_wait` in the same final turn (`0` `tool_calls=[]`).
