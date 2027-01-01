# Off-Gemini Publishing Task: `ahrazzle/grok-swarm` + Tracking Issue `#1`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first and follow every rule strictly.

## Goal
Audit, polish, verify, and publish `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/grok_swarm_repo` as public GitHub repository `ahrazzle/grok-swarm`, mirroring `ahrazzle/vibe-swarm`, and open tracking issue `ahrazzle/grok-swarm#1`.

## Exact Steps
1. **Cleanliness & Hygiene Audit on `grok_swarm_repo/`:**
   - Verify zero secrets, zero `/home/<user>` host paths, zero internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `Track S*`), and zero unintended files (`__pycache__`, `.pyc`, temporary boards).
   - Check `README.md` with:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict README.md`
   - Fix all failures and warnings cleanly (e.g. backtick `@coordinator` and `@all`, split any paragraphs over 420 characters, keep concise British-English engineering prose, include the standard automated-posting note ONLY if required for issue/PR bodies, NOT needed inside `README.md` unless helpful — verify `verify_apros_gate.py --dupes --strict README.md` prints `PASS` with `0 failure(s), 0 warning(s)`!).
2. **Re-verify Tests:**
   - Inside `grok_swarm_repo/`, run `python3 -I -B tests/run_r4.py` and confirm exit code `0` and matching R4 SHA-256 receipts.
3. **Create & Push `ahrazzle/grok-swarm`:**
   - Copy `grok_swarm_repo/` into a clean staging dir `/tmp/stage_grok_swarm` (excluding any `__pycache__` or `.git`).
   - Run `git init -b main`, add all files, commit cleanly (`Initial release: native multi-agent swarm mode for xai-org/grok-build`).
   - Create repo if it does not exist:
     `gh repo create ahrazzle/grok-swarm --public --description "Native multi-agent swarm mode for xai-org/grok-build, interoperable with vibe-swarm"`
   - Push `main` cleanly (`git remote add origin https://github.com/ahrazzle/grok-swarm.git && git push -u origin main`).
   - Live read-back verify `README.md` directly from GitHub (`gh api repos/ahrazzle/grok-swarm/contents/README.md --jq .content | base64 -d > /tmp/live_readme.md`) with `verify_apros_gate.py --dupes --strict /tmp/live_readme.md` -> MUST PASS `0/0`.
4. **Open Tracking Issue `ahrazzle/grok-swarm#1`:**
   - Draft `/tmp/grok_swarm_issue1.md` in crisp, honest, British-English engineering prose (with the standard automated-posting blockquote from `apros/SKILL.md`, zero internal IDs, zero `/home/` paths, unique clickable URLs to `ahrazzle/grok-swarm`, `xai-org/grok-build`, and `ahrazzle/vibe-swarm`) summarizing:
     - Architecture (stdlib Python swarm engine + typed Rust CLI patch for `xai-org/grok-build` + MCP coordinator bridge + full board compatibility with `ahrazzle/vibe-swarm`),
     - Verification summary (R4 3-mode deterministic verification, 6 fault-injection mutation groups, cross-CLI `vibe-swarm` interop, Rust harness 4/4 tests + `git apply --check`, live 2-agent smoke receipt `rc=0`),
     - Next milestone (running live multi-agent research swarms and tracking scientific outputs here).
   - Gate `/tmp/grok_swarm_issue1.md` with `verify_apros_gate.py --dupes --strict` (`0/0 PASS`).
   - Open issue with `gh issue create -R ahrazzle/grok-swarm --title "Swarm rollout, verification receipts, and live research log" --body-file /tmp/grok_swarm_issue1.md`.
   - Live read-back verify the posted issue body via `gh issue view 1 -R ahrazzle/grok-swarm --json body --jq .body > /tmp/live_issue1.md` and `verify_apros_gate.py --dupes --strict /tmp/live_issue1.md` (`0/0 PASS`).
5. **Write Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_swarm_lpi487/PUBLISH_GROK_SWARM_RECEIPT.md` with repo URL, commit SHA, issue #1 URL, R4 exit code, and both live read-back `verify_apros_gate.py` outputs.
