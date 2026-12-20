# W13-C2 · Finish & Synthesize Full-Pagination `Moissanite-Labs/weft` Sweep for `lxe/inference-optimization` (`codex/gpt-6.1-terra`)

## Context
`W13-C` (`opencode/subq-savant-1.4-free`) just harvested **`1,007,907 B` (`1.0 MB`)** of full-pagination GitHub & PR data from `Moissanite-Labs/weft` into:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w13c_weft_lxe_savant.log`
and timed out at `600s` right while enumerating the tail of the branches list before writing the final report.

Your mission is to **finish cleanly in <=6 minutes** with ZERO lost work:
1. Write a fast Python script (run with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`) to:
   - Extract ALL already-fetched PR/branch/diff/benchmark facts from `scratch/lpi206_ml_campaign/w13c_weft_lxe_savant.log` (JSONL/text trace).
   - Verify complete, zero-truncation enumeration of `Moissanite-Labs/weft` via `gh api --paginate`:
     - ALL open PRs (`repos/Moissanite-Labs/weft/pulls?state=open&per_page=100`),
     - ALL merged PRs (up to 200 most recent via `gh pr list --repo Moissanite-Labs/weft --state merged --limit 200 --json number,title,headRefName,mergedAt,url,mergeCommit`),
     - ALL branches (`repos/Moissanite-Labs/weft/branches?per_page=100` with `--paginate`),
     - `main` repo structure & key READMEs/benchmark docs.
   - Inspect the full PR body + changed files + benchmark/receipt evidence for every high-signal inference/kernel/quantization/KV-cache/scheduling/attention/memory-bandwidth/speculative-decoding candidate (including any tail PRs or unmerged branches Savant had not yet read!).
2. Deduplicate rigorously against:
   - `scratch/lpi206_ml_campaign/lxe_inference_opt_repo/techniques/` (`899` existing entries) and `AGENTS.md`,
   - `scratch/lpi206_ml_campaign/LXE_PR_DRAFT_READY.md` (live PR `#25`),
   - `scratch/lpi206_ml_campaign/LXE_BATCH_2_3_4_MERGE_AND_POST_PLAN.md` (already-queued Batches 2/3/4).
3. Enforce strict **Law 4 & Law 5 (`Stage A→B`)**:
   - Read actual PR descriptions, code/diffs, receipts, and benchmark tables (ZERO title-memory!).
   - Separate verified measured numbers (`tok/s`, `ms`, `GB/s`, VRAM, PPL/KL, hardware) from unverified/synthetic/speculative claims or non-inference infrastructure.
   - Clearly distinguish `MERGED_ON_MAIN` (ready immediately on PI word) vs `OPEN_PR_NEEDS_TEAM_MERGE` (PR # + immutable head SHA) vs `UNMERGED_BRANCH_ONLY` vs `BLOCKED_OR_DUPLICATE`.

## Hard Constraints
- **STRICTLY READ-ONLY against GitHub** (ZERO pushes, PRs, comments, or merges!).
- **ZERO truncation:** report exact `N/N` enumerated counts for open PRs, merged PRs, and branches.
- **Keep exact verifiable evidence:** exact PR numbers, branch names, commit SHAs, file paths, hardware specs, and caveats.

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W13C_WEFT_TO_LXE.md` — full `weft` audit (`N/N` open PRs, merged PRs, and branches), complete triage table (1-line skip rationale for non-inference/infra/duplicate items), deduplication table vs `lxe` 899 entries + PR `#25` + Batches 2–4, detailed candidate cards with exact operators/numbers/caveats, and recommended Batch 5+ split.
2. `scratch/lpi206_ml_campaign/LXE_BATCH_5_WEFT_PLAN.md` — concise, team-review-ready merge-and-post checklist matching the clean format of `scratch/lpi206_ml_campaign/LXE_BATCH_2_3_4_MERGE_AND_POST_PLAN.md` (separating any `main`-ready candidates from open `weft` PRs that Raz's team should review/merge before we open `lxe` PRs).
3. `scratch/lpi206_ml_campaign/RECEIPT_W13C_WEFT_LXE.md` (`<=25` lines) — exact `N/N` enumerated counts (0 truncation), counts of `NET_NEW_ENTRY` / `UPGRADE_EXISTING_ENTRY` / `BLOCKED_OR_DUPLICATE`, ready-on-main vs needs-team-merge split, and Top 5–7 `weft` candidates with exact numbers, PR/branch/SHA links, and target `lxe` categories.
