# Close 1-Line Prose P1 + Text-Only R2 Confirm + Open `SOP-23` Upstream PR on `79jke/radius-three-parity`

You are a shipper + council verifier (`$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` & `council-router.md`).
**Context:** `council-radius3-r1` (`#6630`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_RADIUS3_PR_R1_DEC05.md`) verified **ALL Lean 4 code (`ahrazzle/radius-three-parity @ 8c2661929b5494a979aa2356872c4c956c1ad80b`, `4` files `+905/-3`) at `0 P0 | 0 P1`!**
The **ONLY** blocker (`P1-1`, UNANIMOUS) was 1 sentence in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_DRAFT_RADIUS3_PARITY.md` (`:50`):
1. Unattached `L<=25` (`33,554,432` states) C-check claim (drop it — cite ONLY the Lean-proved theorems + exact verified scope in the PR!).
2. Formula `max(0, floor((L-3)/2))` at `L=5` gave `1` instead of proved `0` (`0` for `L=5`, `floor((L-3)/2)` for odd `L >= 7` — verify exact Lean theorem statement in `FourRuleSwitching.lean` / `AUDIT_RADIUS3_PR_R1_DEC05.md`!).

**PI HAS EXPLICITLY APPROVED OPENING THIS PR (`approved to flip both repos public and open the PR!`).**

## Mandatory Steps (Do NOT Touch the Already-Audited Lean Commit `8c266192`!)
1. **Load `apros` (`SOP-24`) & Inspect `AUDIT_RADIUS3_PR_R1_DEC05.md`:**
   - Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/SKILL.md` + `references/source-examples.md`.
   - Read `AUDIT_RADIUS3_PR_R1_DEC05.md` (bounded slice on `P1-1` and prose `P2`s) and `PR_DRAFT_RADIUS3_PARITY.md`.
2. **Surgically Fix `PR_DRAFT_RADIUS3_PARITY.md` (`apros` voice):**
   - Remove the unattached `L<=25` C-check claim completely (state ONLY what is formally proved in the PR's Lean files and verified by `lake build` / `leanchecker`!).
   - Fix the exact round-count formula so `L=5` matches the proved Lean theorem (`0` rounds for `L=5`, and exact proved formula for odd `L >= 7`!).
   - Clean up any prose P2s noted in `AUDIT_RADIUS3_PR_R1_DEC05.md`.
   - Verify `0` internal IDs (`P454`, `SOP-*`, `AUDIT-*`, `KG-*`, `Track *`, `expedition`, `gem-meridian`, host paths `[REDACTED_SECRET:unix_home_path]`), `0` license mentions, `0` AI fluff, crisp respectful Raz-voice prose!
   - Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_DRAFT_RADIUS3_PARITY.md --safety-scan --include-host-hygiene`.
3. **Fast Blinded R2 Delta Confirmation on Updated PR Text (`SOP-11 / SOP-23`, Pure Math Non-RL):**
   - Stage a tiny RO snapshot `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/radius3_pr_r2_audit/` with `PR_DRAFT_RADIUS3_PARITY.md` + `AUDIT_RADIUS3_PR_R1_DEC05.md` + exact `Theorem.lean`/`FourRuleSwitching.lean` theorem signatures (from fork `8c266192`).
   - Run 2 distinct Tier-P1 CLIs via `scripts/ext_worker_run.py` (`hermes/deepseek-v4.1-flash-1017` + `claude/claude-sonnet-5-5` RO, Clean-Prompt Rule: 0 model/vendor/CLI names in prompt!) verifying `P1-1` is 100% closed with `0 P0 | 0 P1`!
   - Delete snapshot immediately (`SNAP_GONE=1`).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_RADIUS3_PR_R2_DEC05.md` and update `AUDIT_LOG.md`.
4. **Open Live Upstream PR ONLY IF R2 Verdict is `PASS (0 P0 | 0 P1)`:**
   - Verify `gh repo view 79jke/radius-three-parity --json isPrivate,licenseInfo` (`isPrivate: false`, `MIT`) and `gh pr list --repo 79jke/radius-three-parity --state open` (`0` dup PRs!).
   - Run standalone `gh pr create --repo 79jke/radius-three-parity --base main --head ahrazzle:fix/kernel-alternating-and-fourth-rule --title "<clean apros title>" --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_BODY_RADIUS3_FINAL.md`.
   - Verify live PR URL via `gh pr view <url> --json state,mergeable,url,title,headRefOid` (`OPEN`, `MERGEABLE`, `8c2661929b5494a979aa2356872c4c956c1ad80b`).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/RADIUS3_PR_LIVE_RECEIPT.md` with live URL, SHA-256 of R2 report & PR body, `SNAP_GONE=1`.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
