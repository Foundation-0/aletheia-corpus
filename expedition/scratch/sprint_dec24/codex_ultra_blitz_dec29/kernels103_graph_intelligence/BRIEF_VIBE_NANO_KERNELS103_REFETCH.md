# Task: Lossless Re-Fetch & Delta Analysis of Moissanite-Labs/kernels#103 (Long-Context Focus)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence`

The PI just instructed:
> "tell team to check the kernels #103 issue again and focus the idea there, because it likely solves the long context issue we keep hitting"

## Required Actions (Read-Only GitHub Fetch + Local Analysis Only; DO NOT push/comment/edit GitHub)

1. **Lossless T0 Harvest of `Moissanite-Labs/kernels#103`:**
   - Run `gh api repos/Moissanite-Labs/kernels/issues/103` and `gh api repos/Moissanite-Labs/kernels/issues/103/comments --paginate`.
   - Also check `gh api repos/Moissanite-Labs/kernels/issues?state=all&per_page=10` to see recent sibling issues/PRs (`#102`, `#104`, `#105`, `#106`, etc.) and any timeline cross-references on `#103` (`gh api repos/Moissanite-Labs/kernels/issues/103/timeline --paginate` if accessible).
   - Save the complete raw JSON bundle `{issue, comments, recent_issues_prs, timeline}` to `RAW_KERNELS_103_FULL_DEC30.json` in this working directory.

2. **Delta & Gap Audit Against Our Existing Work in This Directory:**
   - Inspect existing files in this directory (`ls -la`) to identify earlier `#103` captures and `ASTRA61_GPU_KERNELS103_REPORT.md` / `KERNELS_103_RESPONSE_WITH_GPU.md`.
   - Identify:
     a. **New comments or edits** on `kernels#103` (author, UTC timestamp, comment ID, and COMPLETE verbatim content of any comment posted after our previous harvest or by any peer/user).
     b. **Every core architectural idea in `#103`** — especially mechanisms that directly address **long-context** (bounded state, graph/topological memory, retrieval/indexing, separation of probabilistic vs deterministic/structural layers, decay/forgetting, negation/retraction, multi-hop resolution, or anything newly added by peers/PI).
     c. **Exact Gap Analysis (`#103` Idea vs. `ASTRA-61` Stage-1 Implementation):** Pinpoint verbatim what `#103` proposed vs. what our `ASTRA-61` experiment actually implemented or simplified away. Highlight any mechanism in `#103` that we missed, flattened, or under-focused!
     d. **Check if `VIBE-FLASH-KERNELS103-GPU-SHIP` already posted on `#103` or opened a PR** (list comment ID / PR number if present).

3. **Output Deliverable:**
   - Write `KERNELS_103_DELTA_AND_CORE_IDEA.md` in this working directory with:
     - Top `<= 35`-line Executive Summary (comment count, newest timestamp/author, bullet list of NEW content since earlier snapshot, exact `#103` long-context mechanism(s), and top 3 gaps between `#103` and `ASTRA-61`).
     - Full verbatim transcript of all NEW comments (or all comments if <= 10 total, clearly marked NEW vs PRIOR).
     - Detailed side-by-side table: `#103 Mechanism` | `Long-Context Problem Solved` | `Tested in ASTRA-61?` | `Exact Gap / Next RTX 3080 Experiment`.
   - Write SHA-256 of both outputs at the bottom of `KERNELS_103_DELTA_AND_CORE_IDEA.md`.
   - Keep execution fast, clean, and strictly read-only toward GitHub.
