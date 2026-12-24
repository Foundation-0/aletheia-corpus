# Task: Read-Only Source Feasibility Scout on `1337isnot1337/bsd-further` (`70a78b29`) Candidates 1 & 2

Before opening an `LPI-196` Claim Issue on `1337isnot1337/bsd-further`, inspect our two `verge`-identified zero-overlap candidates (and check if any nearby non-overlapping modules have an even cleaner, guaranteed net-negative source/module compression!).

## Hard Rules
- **STRICTLY READ-ONLY** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo`. Do NOT edit any file inside that repo, do NOT run `lake build` there, and do NOT touch `.lake/`.
- **Do NOT open any GitHub issues or PRs.**
- Check full overlap against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/bsd_verge_scan/` (the saved paginated 253-file list for open PR `#4` and the `7dea51c0..70a78b29` diff).

## What to Inspect
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_VERGE_BSD_STRIKE_A.md` and check the `verge` M3 motif JSON outputs in `scratch/portals/verge_foundation0/bsd_verge_scan/` for Candidates 1 and 2.
2. Read the full source of:
   - `OAI/NumberTheory/RankCircuits/Cash/Lemmas.lean` (261 lines)
   - `OAI/NumberTheory/HeckeWeil/AR/WBT.lean` (405 lines)
3. Evaluate **concrete source-level net savings** for each:
   - Does factoring the `verge`-detected motif (or a clean local helper / tactic cleanup) actually yield a meaningful **net-negative source line count** (say `>= 15–30` net lines removed) OR eliminate an unnecessary module/import, with **zero** statement changes, **zero** new axioms, and **strictly non-increasing** `scripts/check-imports.sh main`?
   - Watch out for false positives where a kernel-level `field_simp` expansion motif corresponds to only 1–2 source lines!
4. Also check `OAI/NumberTheory/RankCircuits/Cash/` sibling files and `OAI/NumberTheory/HeckeWeil/AR/` sibling files (excluding any file in PR `#4`'s 253-file list!) for any obvious duplicated boilerplate, dead helper modules, or multi-theorem factoring opportunities (`>= 30` net lines or `-1` module) that would make an unmistakably high-value, welcome PR for `1337isnot1337/bsd-further`.

## Output
Write a crisp `<=25`-line verdict to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_BSD_CANDIDATES_FEASIBILITY.md`:
- Candidate 1 (`Cash/Lemmas.lean`): `FEASIBLE_NET_NEGATIVE` (with exact estimated line delta & refactor sketch) OR `KERNEL_ONLY_SKIP` (exact reason).
- Candidate 2 (`HeckeWeil/AR/WBT.lean`): `FEASIBLE_NET_NEGATIVE` OR `KERNEL_ONLY_SKIP`.
- Best alternative zero-overlap target (if any found in `RankCircuits/Cash/` or `HeckeWeil/AR/`), with exact file(s), line counts, overlap check against PR `#4`'s 253 files, and exact estimated net line/module delta.
- Recommended `LPI-196` Claim Issue title & 2-sentence body (ONLY if a genuinely worthwhile net-negative target exists; otherwise recommend `SKIP_NO_HIGH_VALUE_TARGET`).
