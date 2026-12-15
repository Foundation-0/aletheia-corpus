[SOP-11c / Codify SOP-29 (LPI-87) into Aletheia Plugin + Sync Foundation-0/aletheia#156]
Hard constraints:
- PRIV=0, H4 (0 Claude), 0 chabi/ access, 0 host-path leaks (`[REDACTED_SECRET:unix_home_path]`) in plugin or repo files!
- CRITICAL BYTE LIMIT: BOTH `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` AND `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` MUST stay strictly `< 24,000` bytes! (Currently `AGENTS.md` is 23,948 B, `SKILL.md` is 23,834 B — tighten ~200 B of redundant words/whitespace in each WITHOUT deleting any Law 1-5 or SOP 6-28!)

Mission (finish within 5 minutes):
1. Read `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/BREAKTHROUGH_CASCADE_PROTOCOL.md` (already written!).
2. Add a concise numbered rule `29. **Tiered Breakthrough Cascade (`SOP-29`/`LPI-87`, Levels `B1`–`B4`):**` to `AGENTS.md` (referencing `references/BREAKTHROUGH_CASCADE_PROTOCOL.md`, summarizing `B1` local PR/ledger -> `B2` Why-peel+symbolic audit+unlock -> `B3` forensic timeline+first-person solver self-meta-reflection+Palomar spec/sheet+AlphaXiv draft+blinded cross-family audit -> `B4` multi-peer flagship/HF/PI gate; `SOP-11c` off-Gemini packaging + 5 reliability rules) while keeping `AGENTS.md` strictly `< 24,000` bytes!
3. Add the matching `SOP-29` reference entry to `SKILL.md` while keeping `SKILL.md` strictly `< 24,000` bytes!
4. Register `LPI-87` (`ALIVE`) cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and add a concise `SOP-29` entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` (do NOT touch `EXPERIMENTATION_QUEUE.md` WIP cap `25/25`).
5. Validate:
   - `wc -c "$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md" "$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md"` (BOTH strictly `< 24000`!)
   - `agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"` (PASS!)
   - `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` (`HEALTHY`, `alerts=0`!)
   - `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check "$HOME/.gemini/config/plugins/aletheia-research" --safety-scan --include-host-hygiene` (PASS, `0` leaks/paths!)
6. Sync the updated plugin files (`rules/AGENTS.md`, `skills/aletheia-research/SKILL.md`, `skills/aletheia-research/references/BREAKTHROUGH_CASCADE_PROTOCOL.md`) into the open Draft PR **`Foundation-0/aletheia#156`** (clone/update in `/var/tmp/aletheia_sop29_sync` on the PR #156 branch, run `aletheia audit-check`, commit, push, and post a short factual `apros` update comment on `Foundation-0/aletheia#156`).
7. Write a <=12-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_sop29_codify_receipt.txt` with exact byte counts of `AGENTS.md` & `SKILL.md`, `agy plugin validate --strict` result, `epistemic_health_check` status, `aletheia audit-check` verdict, and updated `Foundation-0/aletheia#156` commit SHA.
