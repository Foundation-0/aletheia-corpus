# Assignment: Kindelia PR3 R4 Final Delta Audit (Pareto Tier-P1) & Live Auto-Submit (`3/3`)

## Scope
- **PR3 Fork Branch:** `ahrazzle/Kindelia` `feat/lean4-consensus-laws @ 34756b6190cb26a36f7a24115b85549b5102f7af` (rebased on `upstream/main @ 034f4b09...`; `LEAN_CODE_NONCOMMENT_DIFFS=0`; PR1 `#332` & PR2 `#333` ALREADY LIVE!)
- **R4 Receipt:** `$HOME/Projects/expedition/scratch/KINDELIA_PR3_HOTFIX_R4_RECEIPT.md` (`sha256: 0b2d5b2f...`)
- **PR Drafts (`apros`):** `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: 95be4ff4...`)
- **Prior R3 Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_KINDELIA_PR3_R3_DEC05.md` (`3/3 P1 + 13/13 P2` to verify closed; `0` P0!).

## Hard Rules (`SOP-11`, `SOP-23`, `SOP-24`, Pareto Model DB)
1. **Pareto Tier-P1 Panel:** Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task non_rl_systems --domain general --count 2 --json` (clean neutral prompts, ZERO model/vendor/CLI names!).
2. **Ephemeral Snapshot & Containment:** Stage ONLY PR3 files + PR3 draft into `$HOME/.cache/aletheia-snaps/kindelia_pr3_r4_audit/` (`0` upstream files in `expedition/`, `0` license mentions); delete post-verdict (`SNAP_GONE=1`).
3. **Verify & Auto-Submit Live (`PI greenlit 3/3`):**
   - Confirm `P1-1` (`"119 public theorems"`), `P1-2` (rebased on latest `upstream/main` `034f4b09`, 0 `9ea000c4`), `P1-3` (`exec.c:335`), `13/13 P2` closures, `119/119 []` axioms, `leanchecker --fresh 8/8 RC=0`, `apros` voice, `0` internal IDs/host paths/license mentions, and `0` dup PRs on `kindelia/Kindelia`.
   - **IF `P0 == 0` AND `P1 == 0` ACROSS BOTH AUDITORS + HOST CHECKS:** Immediately run standalone `gh pr create -R kindelia/Kindelia --base main --head ahrazzle:feat/lean4-consensus-laws ...` using the `apros`-verified PR3 title & body from `KINDELIA_PR_DRAFTS.md`, record the live PR URL, AND cleanly remove `$HOME/.cache/aletheia-snaps/kindelia_pr_work/`!
4. **Report & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_KINDELIA_PR3_R4_DEC05.md` (`audit-check PASS`), append verdict to `verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `PASS` or `HOLD`, `P0|P1|P2` per auditor, live PR3 URL on `kindelia/Kindelia`, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
