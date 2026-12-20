# W13-C3 · Complete 100% Per-PR & Per-Branch `Moissanite-Labs/weft` Audit for `lxe/inference-optimization` (`codex/gpt-6.1-terra`)

## Context
In `W13-C2`, you already completed 100% zero-truncation enumeration of `Moissanite-Labs/weft` and saved all raw snapshots under `scratch/lpi206_ml_campaign/w13c_weft/`:
- `prs_open.json` (`67/67` open PRs)
- `prs_merged.json` (`136/136` merged PRs)
- `branches.txt` (`128/128` branches)
- `pr_meta/`, `w13c2/`, `weft_repo/`
However, `RECEIPT_W13C_WEFT_LXE.md` honestly noted that only 8 leads were deeply inspected while the remaining open PRs, merged PRs, and unique non-PR branches remained pending.

## Mission (`SOP-26`/`K-11` Anti-Skim — 100% Coverage, ZERO "Pending" Rows!)
Finish the **complete, zero-pending audit** of ALL `67` open PRs, ALL `136` merged PRs, and ALL `128` branches of `Moissanite-Labs/weft` in <=7 minutes using fast batched Python scripts (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`):
1. **Complete Metadata & Body Triage (100% of `67` open PRs, `136` merged PRs, and `128` branches):**
   - Load `prs_open.json`, `prs_merged.json`, `branches.txt`, and existing `pr_meta/`/`w13c2/`.
   - Fetch full `body` + `files` (paginated) for any open or merged PR whose body/files are not yet cached, and check `git log --oneline -n 3` / diff stats on `weft_repo` (or `gh api repos/Moissanite-Labs/weft/compare/main...<branch>`) for every branch NOT already matched to an open/merged PR head!
   - Classify **EVERY SINGLE ONE** of the `67` open PRs, `136` merged PRs, and non-PR branches (`0` rows left `pending`!) into:
     - `HIGH_SIGNAL_CANDIDATE` (real LLM/neural inference, quantization, KV-cache, attention, kernel, speculative decoding, memory bandwidth, MoE routing, or verified numerical/runtime optimization relevant to `lxe/inference-optimization`),
     - `NON_INFERENCE_OR_SYNTHETIC_ONLY` (swarm/C11-runtime/cellular-automata/toy-synthetic-only without real LLM/inference relevance — give exact 1-line technical rationale),
     - `INFRA_CI_DOCS_MERGE_OR_DUPLICATE` (CI/docs/housekeeping/superseded/already covered by `lxe`'s 902 entries, PR `#25`, or Batches 2–4 — cite exact overlapping `lxe` file or PR!).
2. **Deep Evidence & Deduplication Check for EVERY `HIGH_SIGNAL_CANDIDATE`:**
   - Read actual PR descriptions, changed code/benchmarks/receipts (ZERO title-memory!).
   - Deduplicate rigorously against ALL `902` files in `scratch/lpi206_ml_campaign/lxe_inference_opt_repo/techniques/`, our live PR `#25` (`LXE_PR_DRAFT_READY.md`), and our saved Batches 2–4 (`LXE_BATCH_2_3_4_MERGE_AND_POST_PLAN.md`).
   - Tag each candidate strictly under Law 4:
     - `NET_NEW_ENTRY` vs `UPGRADE_EXISTING_ENTRY` (exact `techniques/...` path) vs `CONDITIONAL_NEEDS_REAL_MODEL_BENCH` vs `BLOCKED_OR_DUPLICATE`.
     - Exact source provenance (`main` commit SHA vs open PR `#` + immutable head SHA vs unmerged branch SHA), exact measured numbers (hardware, latency/throughput/VRAM/KL/PPL), and honest caveats/failure modes.
3. **Strict Honesty (`Law 4`):** If after auditing 100% of `67` open PRs, `136` merged PRs, and `128` branches, `weft` turns out to contain only `N` genuine inference-optimization candidates (even if `N = 0, 1, 2`, or `10`), report the EXACT audited truth with ZERO padding and ZERO unreviewed items!

## Hard Constraints
- **STRICTLY READ-ONLY against GitHub** (ZERO pushes, PRs, comments, or merges!).
- **ZERO pending items** — every single one of the `67` open PRs, `136` merged PRs, and `128` branches must have an audited disposition in `REPORT_W13C_WEFT_TO_LXE.md`.

## Deliverables (overwrite cleanly with final 100%-complete versions)
1. `scratch/lpi206_ml_campaign/REPORT_W13C_WEFT_TO_LXE.md` — 100% complete audit (`67/67` open PRs, `136/136` merged PRs, `128/128` branches, `0` pending!), full disposition tables, deduplication against `lxe`'s `902` entries + PR `#25` + Batches 2–4, and full candidate cards for every `HIGH_SIGNAL_CANDIDATE`.
2. `scratch/lpi206_ml_campaign/LXE_BATCH_5_WEFT_PLAN.md` — finalized team-review-ready merge-and-post checklist (either clean Batch 5 `main`-ready + open-PR team-merge rows, OR an explicit `CLOSE / NO-POST` verdict if `weft` has zero real-model inference entries ready for `lxe`, plus any conditional follow-ups).
3. `scratch/lpi206_ml_campaign/RECEIPT_W13C_WEFT_LXE.md` (`<=25` lines) — exact `67/67`, `136/136`, `128/128` (`0` pending) completion counts, exact `NET_NEW_ENTRY` / `UPGRADE_EXISTING_ENTRY` / `CONDITIONAL` / `BLOCKED_OR_DUPLICATE` / `NON_INFERENCE` totals, and the final ranked shortlist (or honest empty/conditional summary) with PR/SHA links and target `lxe` categories.
