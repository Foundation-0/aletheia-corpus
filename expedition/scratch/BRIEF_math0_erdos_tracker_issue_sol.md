# Mission: Create Comprehensive Erdős Problems Progress Tracker Issue on `Foundation-0/math0` (`gpt-6.2-sol`)

## Objective
Create a single, authoritative, continuously maintainable **Erdős Problems Progress Tracker** GitHub issue on **`Foundation-0/math0`** documenting all of our Erdős problem work across `Foundation-0/*` (and any relevant public cross-pollination links): what we solved/refuted, sharp theorems & exact obstructions proven, exact verification counts, and live clickable links to EVERY relevant PR, branch, commit SHA, proof report, verifier script, and certificate file.

## Strict Constraints & Public Hygiene (`SOP-24` + Law 4)
- `LAKE_BUILDS=0`, `GPU_RUNS=0`, `PYCACHE=0`, `WEIGHTS=0`, `SPEND_USD=0`.
- **Mandatory `apros` Voice:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `source-examples.md` if present) BEFORE drafting the issue body. Keep prose clear, direct, mathematically exact, free of hype or generic AI phrasing.
- **Strict Law-4 Honesty:** Never overclaim a partial theorem, bounded exclusion, or structural obstruction as a full solve of an open Erdős problem. Use honest status labels (`Solved`, `Disproved`, `Sharp Theorem`, `Partial / Unconditional Bound`, `Obstruction`, `Active / Queued`) and explicitly note prior art where relevant (e.g., Howe et al. on fixed-$n$ `#1088`, Wang on `#217`).
- **STRICT PUBLIC HYGIENE (Automated grep-verify before posting!):**
  - ZERO internal IDs (`LPI-`, `SOP-`, `STRIKE-`, `EXP-`, `CS-`, `P698`, `P702`, `O08`, `O10`, `Probe `, `AUDIT-`, `Wave `, `K-06`..`K-15`, `KG-`).
  - ZERO host paths (`/home/`, `/Users/`, `.gemini/`, `expedition/`).
  - ZERO AI model, vendor, CLI, or agent names (`Astra`, `Codex`, `Gemini`, `Neon`, `Claude`, `GPT`, `OpenAI`, `Savant`, `Aletheia`, `Co-Authored-By`).
  - ZERO secrets or private repo links (public repos/PRs/issues ONLY!).

## Step-by-Step Procedure
1. **Check Existing Issues on `Foundation-0/math0`:**
   - Run `gh issue list -R Foundation-0/math0 --state all --limit 100 --json number,title,state,url` to check if an Erdős Problems tracker issue already exists (if not, create a new open issue; if an existing Erdős tracker exists, update it instead of duplicating).
2. **Collect 100% Live-Verified Inventory of ALL Our Erdős Work:**
   - Check ALL receipts currently present in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_wave2_*_receipt.txt` (including `#164` [`#1088`], `#165` [`#317/#287`], `incentre-lattices#133` [`#217`], AND whichever Batch 2B strikes have already completed by the time you start: `#203`, `#1084/#668`, and any `0thernes` return PRs!).
   - Query live GitHub across `Foundation-0/math0` (merged `main` tree + ALL open PRs + non-`main` branches), `Foundation-0/incentre-lattices` (merged + open PRs), and sibling `Foundation-0/*` repos (`continuum`, `fractals`, `point-charges`, `gfq-codes`, `bayt-al-hikma`, `quotient-lp`, `ground0`) using `gh pr list`, `gh api`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/OUR_ORGS_OPEN_PRS_INDEX.json` + `ERDOS_7PILLAR_CONVERGENCE_MATRIX.md` so **ZERO prior or recent Erdős PRs, branches, files, or proofs are missed!**
   - For EVERY PR/branch/file you cite, verify via `gh pr view` / `gh api` that the exact PR number, branch name, commit SHA, state (`OPEN` / `MERGED`), file paths, and check counts are 100% live-accurate!
3. **Structure the Issue Cleanly (Readable, Comprehensive, Easy to Scan & Update):**
   - **Title:** `Erdős Problems Progress Tracker`
   - **Header & Scope Note:** Concise 2–3 sentence intro explaining what this issue tracks (exact-arithmetic / formal proof progress on Erdős problems across `Foundation-0/math0` and sibling `Foundation-0` repositories, linked directly to `erdosproblems.com/<N>`, PRs, branches, verifiers, and proof documents, with honest status accounting).
   - **Master Progress Table:** Columns: `Erdős #` (linked to `https://www.erdosproblems.com/<N>`), `Problem Summary`, `Status` (honest Law-4 tag), `Key Result`, `Exact Checks / Verification`, `PR & Branch`, `Primary Proof / Verifier Files`.
   - **Detailed Per-Problem Breakdown:** One clean subsection per tracked Erdős problem (grouping recent flagship entries like `#1088`, `#217`, `#317` Part 2, `#287`, `#203`, `#1084`, `#668`, plus ALL earlier Erdős problems touched across `Foundation-0/*`!), listing exact theorem statements, exact finite/asymptotic scope, exact verification counts (checks, crosschecks, mutant kills, Lean/Python parity), clickable links to PRs, branch URLs (`https://github.com/<owner>/<repo>/tree/<branch>`), and exact file links (`https://github.com/<owner>/<repo>/blob/<sha>/<path>`).
   - **Cross-Repository & Upstream Collaboration Links:** Include any verified public upstream PRs/cross-links (e.g., if `0thernes` return PRs have landed, or `1337isnot1337` joint/cross-referenced Erdős work — public URLs only, zero internal labels!).
   - **Active / Next Open Targets:** Short clean list of remaining active/queued Erdős problems currently under attack (`#203`, `#1084`, `#668`, `#1150`, `#307`, etc., noting any still-running ones honestly as in-progress so we can append them cleanly as soon as their PRs open!).
4. **Hygiene Check, Post Issue & Write Receipt:**
   - Save final markdown draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/MATH0_ERDOS_TRACKER_ISSUE.md`.
   - Run an automated Python/grep hygiene check over `MATH0_ERDOS_TRACKER_ISSUE.md` verifying `0` internal IDs, `0` host paths, `0` AI model/vendor names, `0` secrets, and valid GitHub URLs.
   - Post via `gh issue create -R Foundation-0/math0 --title "Erdős Problems Progress Tracker" --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/MATH0_ERDOS_TRACKER_ISSUE.md` (or update existing if one already exists).
   - Verify posted issue via `gh issue view`.
   - Write concise receipt (`<=20L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_erdos_tracker_issue_receipt.txt` with `ISSUE_URL`, `ISSUE_NUMBER`, `PROBLEMS_TRACKED_COUNT`, `PRS_LINKED_COUNT`, `REPOS_LINKED`, `BATCH2B_INCLUDED`, `HYGIENE=PASS`, `PYCACHE=0`.
