# W13-C5 · Finalize 100% Zero-Pending `Moissanite-Labs/weft` Markdown Report & Batch 5 Plan (`vibe/mistral-5-0-nano`)

## Context
`W13-C4` (`subq-savant-1.4-free`) ALREADY completed the 100% local classification over ALL `67` open PRs, ALL `136` merged PRs, and ALL `128` branches (`50` unmatched + `78` PR-matched) and wrote:
- `scratch/lpi206_ml_campaign/w13c_weft/dispositions.json` (`113,406 B`)
- `scratch/lpi206_ml_campaign/w13c_weft/build_dispositions.py`
- `scratch/lpi206_ml_campaign/w13c_weft/full_digest.json`
- `scratch/lpi206_ml_campaign/w13c_weft/flagged_bodies_stripped.txt`
- `scratch/lpi206_ml_campaign/w13c4_weft_local_savant.log`

It timed out right while formatting the final Markdown deliverables!

## Mission (Finish cleanly in <=3 minutes, ZERO `gh api` calls, ZERO pending rows!)
1. Write a small Python script (`scratch/lpi206_ml_campaign/w13c_weft/render_final_weft_reports.py`, run with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`) to inspect `dispositions.json` and `build_dispositions.py` and verify:
   - Exact total counts: `open = 67`, `merged = 136`, `branches = 128` (`pending = 0`!).
   - Exact breakdown across all categories (`NET_NEW_ENTRY`, `UPGRADE_EXISTING_ENTRY`, `CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH`, `BLOCKED_OR_DUPLICATE`, `NON_INFERENCE_INFRA_OR_SWARM` — or whatever exact labels `dispositions.json` uses, mapped cleanly to those 5 buckets!).
2. Spot-check EVERY item classified as `NET_NEW_ENTRY`, `UPGRADE_EXISTING_ENTRY`, or `CONDITIONAL*` against `flagged_bodies_stripped.txt` and `scratch/lpi206_ml_campaign/lxe_inference_opt_repo/techniques/` (`902` files), `LXE_PR_DRAFT_READY.md` (`lxe#25`), and `LXE_BATCH_2_3_4_MERGE_AND_POST_PLAN.md` so there are ZERO false positives, ZERO missing caveats, and ZERO unverified claims (`Law 4`!).
3. Generate the final, 100%-complete, zero-pending deliverables (overwriting cleanly):
   - `scratch/lpi206_ml_campaign/REPORT_W13C_WEFT_TO_LXE.md` — full audited summary, exact corpus totals (`67/67` open, `136/136` merged, `128/128` branches, `0` pending!), detailed candidate cards for EVERY `NET_NEW_ENTRY`, `UPGRADE_EXISTING_ENTRY`, and `CONDITIONAL` lead (exact PR#/branch/SHA, bare operator, measured numbers, hardware, honest caveats, target `lxe` file/category), PLUS complete rendered 1-line disposition tables for all `67` open PRs, `136` merged PRs, and `50` unmatched branches!
   - `scratch/lpi206_ml_campaign/LXE_BATCH_5_WEFT_PLAN.md` — finalized team-review-ready merge-and-post checklist (either clean Batch 5 rows for Raz's team to merge, OR an explicit `HOLD / CONDITIONAL ONLY — ZERO READY-TO-POST REAL-MODEL LXE ENTRIES IN WEFT` verdict listing the exact conditional leads like `#242`/`#403`/`#275` and what real-model benchmark would unlock them!).
   - `scratch/lpi206_ml_campaign/RECEIPT_W13C_WEFT_LXE.md` (`<=25` lines) — exact `67/67` open, `136/136` merged, `128/128` branches (`0` pending), exact category totals summing to 100%, top leads with exact numbers/PR/SHA links, and the final Batch 5 verdict!

## Hard Constraints
- **STRICTLY READ-ONLY against GitHub** (ZERO pushes, PRs, comments, or API calls).
- **ZERO pending rows!** Every count must reconcile exactly.
