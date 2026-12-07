# Brief: kaizen-rapid-deploy (Bake Push-First Team-Collab Deployment Ethos Permanently into Aletheia — Kaizen #62)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## PI Directive (Mandatory Permanent Upgrade)
The PI directed:
> "data should go straight to repo for collab. i dont like this audit first then post workflow. the whole point of team repos is so we can audit one anothers work and move fast, not all audit locally before uploading and bottleneck the work this way. this whole convergence wave needs to be passed to the team immediately. and this rapid deployment ethos needs to be baked into aletheia"

## Exact Files to Update (Backup First via `--backup-files` / `$HOME/.cache/aletheia-snaps/kaizen62_bak/`)
Inspect (`<=120L` slices via `rg -n`) and cleanly update `$HOME/.gemini/config/plugins/aletheia-research/`:
1. **`rules/AGENTS.md` (CRITICAL: MUST stay strictly `< 24,000 B`! Currently `23,907 B` — only `93 B` headroom, so tighten redundant words carefully while adding the new rule clearly!):**
   - Bake **Push-First Team-Collab & Concurrent Audit (`SOP-11b`)** directly into Rule 11 / Rule 14:
     - **Private team collab repos (`isPrivate==true`):** Push verified raw data, scripts, proofs, & reports **straight to the team repo immediately** after fast hygiene/integrity pass (`0` secrets, `0` host paths, `WEIGHTS=0`, `3x -I`, `leanchecker RC=0` if Lean, `0` quarantined code) tagged **`[PRE-AUDIT / TEAM-OPEN]`** + 5–8L issue signpost; run blinded external audits (`SOP-11`) **concurrently/post-push** and upgrade to `[BLINDED PASS]` as audits clear — **NEVER bottleneck team collab waiting for local R1->R2!**
     - **Public repos / HF / upstream PRs (`isPrivate==false`, `SOP-13`, `SOP-23`):** Keep strict pre-publish independent verification (`PASS`) + zero-leak gates.
2. **`skills/aletheia-research/SKILL.md`:** Add a clear concise subsection ("Two-Lane Deployment Velocity: Push-First Team Collab vs Public Release Gates") codifying the exact distinction, status tags (`[PRE-AUDIT / TEAM-OPEN]` -> `[BLINDED PASS]`), concurrent external audit workflow, and anti-bottleneck rule.
3. **`skills/aletheia-research/references/QUICK_REFERENCE.md`:** Add the concise 2-lane table (Private Team Collab: fast hygiene -> push immediately -> concurrent external audit vs Public/Upstream: full blinded PASS before publish).
4. **`profiles/engineer.md` and `profiles/shipper.md`:** Bake the Push-First Team-Collab rule directly into their execution checklists so every future engineer/shipper worker automatically pushes straight to private team repos upon fast hygiene pass instead of holding artifacts locally!
5. **`$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`:** Append a crisp 4-part Kaizen #62 card recording this permanent PI-driven workflow upgrade + verification receipts.

## Mandatory Verification & Fail-Closed Rollback (`SOP-21`)
1. Verify `wc -c "$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md"` is strictly **`< 24000` bytes**!
2. Run **`agy plugin validate --strict`** (must PASS with `0` errors!).
3. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md" --safety-scan --include-host-hygiene` (and same on `SKILL.md`, `QUICK_REFERENCE.md`, `profiles/engineer.md`, `profiles/shipper.md` — **`0` findings**, `0` `unix_home_path` leaks!).
4. If ANY check fails, rollback from backup immediately! Clean up backup dir (`SNAP_GONE=1`) after PASS.
5. Write concise receipt `$HOME/Projects/expedition/scratch/KAIZEN_62_RAPID_DEPLOY_RECEIPT.md` + SHA-256s of all updated files.

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, `AGENTS.md` byte size `<24000`, `agy plugin validate --strict` PASS, `audit-check` PASS, files updated + SHA-256s, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
