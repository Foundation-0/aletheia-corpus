# W13-C · Dedicated Full-Pagination `Moissanite-Labs/weft` Sweep for `lxe/inference-optimization` (`opencode/subq-savant-1.4-free`)

## Mission (`LPI-215` — Dedicated `weft` Retroactive Excavation)
In `W12-D`, `Moissanite-Labs/weft` hit pagination caps (`67` open PRs and `128` branches vs 100/page). PI explicitly instructed a **dedicated `weft` run on `subq-savant`** to excavate ALL inference-optimization / compute-multiplier / kernel / quantization / KV-cache / scheduling / attention / memory-bandwidth techniques across `Moissanite-Labs/weft` (main branch + ALL open PRs + merged PRs + ALL non-`main` branches via `--paginate`!) and deduplicate them cleanly against `lxe/inference-optimization`'s 899 existing entries, our live PR `#25`, AND our saved Batches 2/3/4!

## Hard Constraints
- **Read-only against GitHub** (DO NOT push, comment, merge, or open any PRs!).
- **FULL PAGINATION:** Use `gh api --paginate` / `gh pr list --limit 200` so ZERO open PRs and ZERO branches are dropped!
- **ZERO title-memory:** Read actual PR diffs/descriptions, READMEs, benchmarks, receipts, and code for every shortlisted lead!

## Step 1 · Reference Dedup Context
1. Read `scratch/lpi206_ml_campaign/LXE_BATCH_2_3_4_MERGE_AND_POST_PLAN.md` (already queued Batches 2/3/4) and `scratch/lpi206_ml_campaign/LXE_PR_DRAFT_READY.md` (live PR `#25`).
2. Inspect `scratch/lpi206_ml_campaign/lxe_inference_opt_repo/AGENTS.md` and `techniques/` categories so every candidate is deduplicated against all `899` existing `lxe` entries.

## Step 2 · Complete `Moissanite-Labs/weft` Inventory (`SOP-9`)
1. Enumerate:
   - `gh repo view Moissanite-Labs/weft --json description,defaultBranchRef,pushedAt,isPrivate,url`
   - ALL open PRs: `gh pr list --repo Moissanite-Labs/weft --state open --limit 200 --json number,title,headRefName,updatedAt,url,isDraft`
   - ALL merged PRs (up to 150): `gh pr list --repo Moissanite-Labs/weft --state merged --limit 150 --json number,title,headRefName,mergedAt,url`
   - ALL branches: `gh api repos/Moissanite-Labs/weft/branches --paginate --jq '.[].name'`
2. Triage every open PR, merged PR cluster, and unique non-`main` branch into:
   - **HIGH-SIGNAL INFERENCE / KERNEL / QUANT / KV / SCHEDULING / MEMORY OPTIMIZATION** (inspect full PR body, changed files, benchmark numbers, failure modes, and receipts!),
   - **INFRA / DOCS / SUPERSEDED / NON-INFERENCE** (1-line skip note).

## Step 3 · Strict Law-4 Evidence & Deduplication Table
For every high-signal `weft` candidate:
1. **Bare mathematical / systems operator (`Stage A→B`):** exact equation, data layout, or algorithm.
2. **Deduplication vs `lxe/inference-optimization` (`899` entries + PR `#25` + Batches 2–4):** `NET_NEW_ENTRY`, `UPGRADE_EXISTING_ENTRY` (exact file path!), or `BLOCKED_OR_DUPLICATE`.
3. **Exact measured evidence:** throughput (`tok/s`), latency (`ms`), bandwidth (`GB/s`), memory/VRAM savings, PPL/KL parity, hardware (`H200`/`B200`/`RTX`/CPU/Metal), and honest caveats/failure modes (`Law 4`).
4. **Source provenance:** `main` commit SHA OR open PR `#` + immutable head SHA (clearly flagging merge-first items for Raz's team checklist!).
5. **Recommended PR Batching (`Batch 5+`)** ranked by community impact × proof readiness!

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W13C_WEFT_TO_LXE.md` — full `weft` open-PR & branch coverage audit (`N/N` enumerated, zero pagination truncation!), deduplication table, detailed candidate cards, and Batch 5+ merge-and-post checklist.
2. `scratch/lpi206_ml_campaign/RECEIPT_W13C_WEFT_LXE.md` (`<=25` lines: exact total open PRs, merged PRs, and branches enumerated with 0 truncation, counts of `NET_NEW_ENTRY` / `UPGRADE_EXISTING_ENTRY` / `BLOCKED_OR_DUPLICATE`, and Top 5–7 `weft` candidates with exact numbers, PR/branch links, and target `lxe` categories).
