# W13-C4 · Final 100%-Local Classification Pass of Saved `Moissanite-Labs/weft` Snapshot (`opencode/subq-savant-1.4-free`)

## Context — ALL GitHub Data Is Already On Local Disk!
`W13-C2` and `W13-C3` ALREADY harvested and saved 100% un-truncated local snapshots of `Moissanite-Labs/weft` under:
- `scratch/lpi206_ml_campaign/w13c_weft/` (`prs_open.json` 67/67, `prs_merged.json` 136/136, `branches.txt` 128/128, `pr_meta/`, `w13c2/`, `w13c3/`, `weft_repo/`)
- `scratch/lpi206_ml_campaign/lxe_inference_opt_repo/techniques/` (`902` existing `lxe` technique files)
- `scratch/lpi206_ml_campaign/LXE_PR_DRAFT_READY.md` (live `lxe` PR `#25`)
- `scratch/lpi206_ml_campaign/LXE_BATCH_2_3_4_MERGE_AND_POST_PLAN.md` (saved Batches 2–4)
- `scratch/lpi206_ml_campaign/REPORT_W13C_WEFT_TO_LXE.md` (existing partial draft)

**DO NOT run slow per-PR `gh api` loops!** Work **100% from local disk** (only run a tiny batched `gh api` call if a specific shortlisted high-signal PR is genuinely missing its body on disk).

## Mission (Finish in <=5 Minutes — ZERO Pending Rows!)
1. Write ONE fast Python script (`scratch/lpi206_ml_campaign/w13c_weft/build_full_weft_digest.py`, run with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B`) that loads ALL `67` open PRs, ALL `136` merged PRs, and ALL `50` unmatched branches (plus the `78` PR-matched branches) from local disk (`w13c_weft/`, `w13c_weft/pr_meta/`, `w13c_weft/w13c2/`, `w13c_weft/w13c3/`), prints a clean structured digest of title + body excerpt + changed file paths + benchmark/metric cues for every single item, and flags EVERY item matching ANY inference/LLM/quant/KV/attention/MoE/routing/kernel/speculative/numerics/GPU/CUDA/Metal/Triton/memory-bandwidth/cache keyword!
2. Personally read the FULL local bodies, changed file lists, and actual code/docs inside `w13c_weft/weft_repo` (checking out/reading blobs via `git -C w13c_weft/weft_repo show <sha>:<path>`) for **EVERY SINGLE** flagged item — zero title-memory!
3. Assign an **explicit audited disposition** to **100% of items** (`67/67` open PRs + `136/136` merged PRs + `128/128` branches = **`0` pending rows**!):
   - `NET_NEW_ENTRY` (real LLM/inference evidence, zero overlap with `lxe`'s 902 entries + PR `#25` + Batches 2–4)
   - `UPGRADE_EXISTING_ENTRY` (exact `lxe` `techniques/...` path + verified delta)
   - `CONDITIONAL_SYNTHETIC_OR_NEEDS_REAL_BENCH` (valid algorithm/operator like `#242`, `#275`, `#403`, but currently only synthetic/toy benchmarks — needs real-model verification before posting to `lxe`)
   - `BLOCKED_OR_DUPLICATE` (already in `lxe` / PR `#25` / Batches 2–4, unimplemented design doc, or falsified/mismatched benchmark)
   - `NON_INFERENCE_INFRA_OR_SWARM` (C11 runtime, swarm/cell-cycle, CI/docs/hygiene, math-only — with exact 1-line rationale!)
4. Overwrite cleanly with the **FINAL, 100%-COMPLETE, ZERO-PENDING** versions:
   - `scratch/lpi206_ml_campaign/REPORT_W13C_WEFT_TO_LXE.md` (with complete disposition tables covering ALL 67 open PRs, ALL 136 merged PRs, and ALL 128 branches, exact corpus totals summing to 100%, and deep Law-4 candidate cards for every non-trivial lead!)
   - `scratch/lpi206_ml_campaign/LXE_BATCH_5_WEFT_PLAN.md` (final team-review checklist: clearly stating which `weft` items — if any — are ready for Batch 5 vs `CONDITIONAL / HOLD` vs `CLOSE — NO REAL-MODEL LXE ENTRY IN WEFT YET`!)
   - `scratch/lpi206_ml_campaign/RECEIPT_W13C_WEFT_LXE.md` (`<=25` lines: `67/67` open + `136/136` merged + `128/128` branches = **`0` pending**, exact final counts across all 5 categories, and final ranked shortlist + Batch 5 verdict).

## Hard Constraints
- **STRICTLY READ-ONLY against GitHub** (ZERO pushes, PRs, comments, or merges!).
- **ZERO pending items** — every count must add up cleanly (`open=67`, `merged=136`, `branches=128`, `pending=0`).
