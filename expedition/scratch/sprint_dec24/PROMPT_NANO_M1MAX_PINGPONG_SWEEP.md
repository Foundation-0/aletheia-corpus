# Cross-Silicon M1 Max (`orda-aska`) GitHub Ping-Pong & Org PR Check

You are a fast GitHub collaborator and coordinator (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Before posting ANY GitHub comment, MUST read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and verify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0 PASS`).

## Exact Task (Read-Only Scan + Report; Post ONLY if `orda-aska` Explicitly Asked a Question or Opened a New Unreviewed PR!)
1. **Scan Recent Activity by `orda-aska` Across Our Orgs:**
   - Check open PRs and recent comments (last 24h) across `Foundation-0/{definition,math0,silic0n,bayt-al-hikma,aletheia-corpus}`, `Moissanite-Labs/{kernels,weft-loom,sense}`, `siliconcordat`, `aska-physical`, `Proven-Commons` using `gh search prs --author orda-aska --state open` and `gh search issues --commenter orda-aska --updated '>=2026-12-26'` (plus `gh pr list` on the main active repos: `[REDACTED_SECRET:private_org_ref]`, `Foundation-0/math0`, `Foundation-0/silic0n`, `Moissanite-Labs/kernels`, `Moissanite-Labs/weft-loom`, `Moissanite-Labs/sense`).
2. **Check CI Status of Our Newly Opened Org PRs:**
   - Check `gh pr checks` on `[REDACTED_SECRET:private_org_ref]#39`, `#40`, `#41`, `#42`, `#43`, `Foundation-0/math0#366`, `#368`, and `Foundation-0/silic0n#22` (note any red check!).
3. **Check `orda-aska` Replies on PRs We Reviewed (`definition#38`, `math0#365`, `kernels#63`, `weft-loom#55/#56`, `silic0n#11`):**
   - Check if `orda-aska` responded to our x86_64 reviews or posted a new PR waiting for review/directives!
   - If `orda-aska` is parked/asking for next M1 Max tasks on an active coordination issue/PR thread (look for recent `orda-aska` messages), check if there is already a live directive from us after their last post; do NOT double-post! If they posted something NEW since `2026-12-27T08:00:00Z` waiting for x86_64 response or opened a brand-new unreviewed PR, summarize it cleanly in the receipt (and do NOT blindly post speculative comments — flag exact PR/issue numbers and what verification is needed!).
4. **Write Compact Receipt (`<=35L`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANO_M1MAX_PINGPONG_RECEIPT.md` summarizing:
     - All open `orda-aska` PRs & whether each already has our x86_64 review;
     - Any new `orda-aska` comments/commits since `2026-12-27T08:00:00Z`;
     - CI health of our open `Foundation-0` PRs (`definition#39-#43`, `math0#366/#368`, `silic0n#22`);
     - Recommended next Apple Silicon M1 Max ping-pong tasks (e.g., Metal/unified-memory verification of Paper 7's exact SRAM gather formula $W(F_h) = k + \mathbf{1}_{d+t<h}$ on `kernels#63`, `silic0n` `2,105,353` FWHT rounding split on M1 Max NEON/Metal, or `Nemotron-3.5-Decision-8B` MLX/Metal companion check!).
