# Full-Branch & Open-PR Excavation of Foundation-0/verge (LPI-194, SOP-9)

Excavate `Foundation-0/verge` thoroughly (including `main`, ALL non-`main` branches, and ALL open PRs per SOP-9!) and map how it can immediately accelerate `1337isnot1337/bsd-further`, `1337isnot1337/solved-conjectures`, and `Foundation-0/math0`!

## Steps
1. Check if `Foundation-0/verge` is already cloned locally (e.g. under `$HOME/Projects/` or `$HOME/Projects/expedition/`); if not, inspect via `gh repo view`, `gh api repos/Foundation-0/verge/branches`, `gh pr list --repo Foundation-0/verge --state open --limit 30 --json number,title,headRefName,updatedAt,body`, and clone it cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/repo` (fetching all branches + open PR refs `pull/<N>/head:pr-<N>`!).
2. Read `README.md`, directory tree, CLI/scripts, key modules, AND the diffs/descriptions of ALL open PRs and non-`main` branches so we have the **latest** capabilities (not stale `main`!).
3. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Foundation-0/verge x bsd-further (LPI-194)" --text "<short domain-stripped primitives summary>" --json` (per SOP-19) to catch exact cross-pillar operators too.
4. Design **3 concrete, immediately executable strikes** applying `Foundation-0/verge` (using its latest branch/PR features!) to:
   - **Strike 1 (`1337isnot1337/bsd-further`):** Exact command/workflow to run `verge` on `scratch/portals/bsd_further_1337/repo` (14,071 Lean modules, 1.93M lines) to find provable net-negative proof compressions / dead-lemma / redundant-import / shortcut eliminations inside `WeakBSD`'s import closure (strictly excluding `shared-costs`!).
   - **Strike 2 (`1337isnot1337/solved-conjectures` & `Foundation-0/math0`):** How `verge` helps our active Lean `v4.35.0` / `v4.36.0` proofs (`SteinkeZakynthinou.lean`, `FastJL`, `VP!=VNP`, `abc-lean`, Erdős formalizations, or `atlas-lean` / `formal-conjectures`).
   - **Strike 3 (Other high-leverage active repo in our 6 orgs):** Best adjacent win where `verge` unlocks immediate compression, verification, or discovery.
5. Write a `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_VERGE_EXCAVATION.md` with:
   - Repo summary, `main` SHA, ALL non-`main` branches, ALL open PRs (number, title, head branch, key new capability!)
   - Exact CLI/install/runtime requirements (can we run it directly right now on `bsd-further` without touching `.lake/`?)
   - The 3 concrete executable strikes with exact target paths & expected impact.
