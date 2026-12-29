# Fast Peer Status & Portal Scout (<= 90s)

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

Fetch the following live GitHub states (read-only `gh api` / `gh issue` / `gh pr` commands — ZERO writes to GitHub!) and write a compact summary (`<= 38` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/NANO_PEER_POLL_DIGEST.md`

1. **`Infinilux/xiaoti-kuangzuo` open issues (especially `#1`):**
   - Run `gh issue list -R Infinilux/xiaoti-kuangzuo --state open --limit 10` and `gh issue view 1 -R Infinilux/xiaoti-kuangzuo --comments`.
   - Save the full text of issue `#1` + comments to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/infinilux_xiaoti_issue1.md` and summarize the exact mathematical question, referenced file paths in `Infinilux/xiaoti-kuangzuo`, and whether any break/proof has already been posted.
2. **Apple Silicon M1 Max ping-pong (`Moissanite-Labs/weft-loom#88`):**
   - Check latest comments on `Moissanite-Labs/weft-loom#88` and recent PRs by `orda-aska` across `Moissanite-Labs` / `Foundation-0` since `2026-12-28T16:00:00Z`.
3. **Our 4 Play 2 `Foundation-0/math0` PRs (`#438`, `#439`, `#440`, `#441`):**
   - Check `state`, `mergeable`, review/comment count, and rollup check status (`gh pr view ... --json state,comments,statusCheckRollup`).
4. **Our 5 live 3rd-party contributions:**
   - Check new peer comments/reviews/merges on:
     - `heht24-cyber/fmm-oblique-records#1`
     - `dronperminov/FastMatrixMultiplication#46`
     - `Cyphrme/factoring-trust#2`
     - `google-deepmind/formal-conjectures#12705` (latest 3 comments)
     - `jschmied/slrn#135` (confirm our comment `8160547556` is visible and check if any newer comment arrived)
5. **Log `jschmied/slrn#135#issuecomment-8160547556` into `cartography/UPSTREAM_PR_QUEUE.md`?**
   - NO! Read-only poll ONLY; do NOT edit any ledger file. Just write `NANO_PEER_POLL_DIGEST.md` and `infinilux_xiaoti_issue1.md`.
