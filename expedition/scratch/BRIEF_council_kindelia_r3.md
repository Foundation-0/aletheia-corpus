# Assignment: Kindelia PR3 R3 Delta Verification (Pareto Tier-P1 Panel) & Live Auto-Submit (`3/3`)

## Scope
- **PR3 Fork Branch:** `ahrazzle/Kindelia` `feat/lean4-consensus-laws @ 7aa69e715aef197360d802149cc508e0319f3ceb` (PR1 `#332` & PR2 `#333` ALREADY LIVE — untouched!)
- **R3 Hotfix Receipt:** `$HOME/Projects/expedition/scratch/KINDELIA_PR3_HOTFIX_R3_RECEIPT.md` (`sha256: a4af0b9c...`)
- **PR Drafts (`apros`-styled):** `$HOME/Projects/expedition/scratch/KINDELIA_PR_DRAFTS.md` (`sha256: 740f5a89...`)
- **Prior R2 Report:** `$HOME/Projects/expedition/verification/reports/AUDIT_KINDELIA_PRS_R2_DEC05.md` (`2/2 P1 + 10/10 P2` to confirm closed; proofs already `0|0`!).

## Hard Rules (`SOP-11`, `SOP-23`, `SOP-24`, Pareto Model DB)
1. **Pareto Panel Selection:** Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task non_rl_systems --domain general --count 2 --json` to pick the optimal 2-arch Tier-P1 Pareto panel (0 `opencode-go`, 0 `grok`; clean neutral prompts with ZERO model/vendor/CLI names!).
2. **Ephemeral Snapshot & Containment:** Stage ONLY PR3 files + PR3 draft into `$HOME/.cache/aletheia-snaps/kindelia_pr3_r3_audit/` (`0` upstream files in `expedition/`, `0` license mentions); delete post-verdict (`SNAP_GONE=1`).
3. **Verify & Auto-Submit Live (`PI already greenlit 3/3`):**
   - Confirm `P1-1` (`main` `9ea000c4` + `#332` accurate, 0 `"pre-fix"`), `P1-2` (`PAPER.md` §1.4/§5 accurate, 0 `"single typechecker"`), `10/10 P2` closures, `119/119 []` axioms, `leanchecker --fresh 8/8 RC=0`, `apros` voice, `0` internal IDs/host paths/license mentions, and `0` duplicate PRs on `kindelia/Kindelia`.
   - **IF `P0 == 0` AND `P1 == 0` ACROSS BOTH AUDITORS + HOST CHECKS:** Immediately run standalone `gh pr create -R kindelia/Kindelia --base main --head ahrazzle:feat/lean4-consensus-laws ...` using the `apros`-verified PR3 title & body from `KINDELIA_PR_DRAFTS.md`, record the live PR URL, AND cleanly remove `$HOME/.cache/aletheia-snaps/kindelia_pr_work/`!
4. **Report & Clean Handoff:**
   - Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_KINDELIA_PR3_R3_DEC05.md` (`audit-check PASS`), append verdict to `verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `PASS` or `HOLD`, `P0|P1|P2` per auditor, live PR3 URL on `kindelia/Kindelia`, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
