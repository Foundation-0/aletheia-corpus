# Mission: Agile Publish-First Execution (aletheia PR + siliquant#139 CI + SOP-11b Persistence)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first.
HARD RULES:
- Run every `git push` and `gh` command standalone (0 `&&`/`;`/`||`/`$(...)`).
- ZERO secrets, ZERO host paths, ZERO internal IDs in public PRs.
- DO NOT modify working files in `publish/aletheia-wave-b-cs33-cs34-cite-audit` (`council-aletheia-r7` may inspect it); only verify HEAD == `643d7b5ada447853f29987f1c2a3887e4bede89f` and push/open PR.

## Tasks (3 Clean Surgical Items)
1. **Push `Foundation-0/aletheia` PR live NOW (publish-first; R7 audit already running concurrently):**
   - Repo: `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit`, branch `feat/cs33-cs34-cite-audit @ 643d7b5ada447853f29987f1c2a3887e4bede89f`.
   - Confirm clean git status & HEAD SHA, push branch to `origin`, open PR on `Foundation-0/aletheia` (clean description: `cite-audit` stdlib witness + Zone-B PDF Airlock, `448/448` `3x -I`, `207/207` `100%` mutation kill, Lean `4.36.0` `22/22 []` `leanchecker --fresh RC=0`, tagged `[R7 BLINDED AUDIT IN-FLIGHT — PRE-AUDIT / OPEN-PREVIEW]`, ZERO internal IDs or host paths), and post brief `SOP-15` signpost if tracker issue exists (else skip creating noise).
2. **Fix `Moissanite-Labs/siliquant#139` `hub-check` (`6/7 -> 7/7` CI green):**
   - Check why `hub-check` failed on PR `#139` (`gh pr checks 139 -R Moissanite-Labs/siliquant` / inspect workflow & `docs/data.json` in local siliquant branch `feat/beehive-e8-bw16-posttrain-kn @ 586d988d`).
   - Refresh `docs/data.json` cleanly using the repo's own generator/schema, verify `3x -I` + `audit-check PASS`, push commit to `feat/beehive-e8-bw16-posttrain-kn`, verify `hub-check` starts/passes.
3. **Persist PI's Standing Publish-First Agile Rule in `SOP-11b` (`AGENTS.md`):**
   - Edit `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` `SOP-11b` ONLY so it states clearly:
     - **Publish-First & Concurrent Audit (`SOP-11b`):** Across our own GitHub repos (`isPrivate==true|false`) & HF (`ahrazzle/*`), publish/push verified code, data, proofs, & artifacts **first** post fast deterministic hygiene/integrity pass (`0` secrets, `0` host paths, `0` internal IDs on public/HF, `WEIGHTS=0` in git repos, `3x -I`, `audit-check`, `leanchecker RC=0` if Lean, `0` quarantined code) tagged **`[PRE-AUDIT / LIVE-PREVIEW]`** (or `[PRE-AUDIT / TEAM-OPEN]` on private); run blinded external audits (`SOP-11`) **concurrently/post-publish** → upgrade to **`[BLINDED PASS]`** & hotfix any findings immediately. Keep pre-submission `PASS` only for external third-party upstream PRs (`SOP-23`).
   - **STRICT SIZE GATE:** `AGENTS.md` MUST remain **`< 24,000 B`** (`wc -c`). Verify `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` (or check valid syntax) PASSES, and save backup in `$HOME/Projects/expedition/scratch/omarchy_backups/AGENTS.md.bak`.

## Output
Write receipt to `$HOME/Projects/expedition/scratch/AGILE_SHIP_POLICY_RECEIPT.md` (PR URLs, SHAs, `AGENTS.md` byte size). Post `<=8L / <=1,500 B` `[done]` to `@coordinator`, then `swarm_wait`.
