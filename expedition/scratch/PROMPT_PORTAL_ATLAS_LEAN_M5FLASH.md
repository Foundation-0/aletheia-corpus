# Massive Portal Catalogue: facebookresearch/atlas-lean (Merged + Open PRs, Branches, Theorems & Cross-Repo Convergences)

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/`. Create the directory if needed.

## Mission (Aletheia SOP-9, SOP-10, SOP-18, SOP-19, SOP-23 — High-Volume Catalogue!)
`facebookresearch/atlas-lean` is receiving an enormous volume of merged AND open PRs. Catalogue it systematically via `gh api` (read-only! Do NOT clone multi-GB build caches; inspect repo structure, branches, PRs, commit history, and key Lean files cleanly via `gh api` and Python `python3 -I -B`):

1. **Full Repo, Branch & PR Enumeration (`SOP-9`):**
   - Inspect repo metadata, README, directory layout, Lean toolchain, recent commits (`per_page=100`), non-main branches (`per_page=100`), AND enumerate ALL recent **open PRs** (paginate via `gh api --paginate 'repos/facebookresearch/atlas-lean/pulls?state=open&per_page=100'` — save compact JSON to `open_prs.json`!) AND recent **merged/closed PRs** (e.g., latest 200–300 merged PRs via `gh api 'repos/facebookresearch/atlas-lean/pulls?state=closed&sort=updated&direction=desc&per_page=100&page=1..3'` — save compact JSON to `merged_prs.json`!).
   - Write a fast stdlib Python (`python3 -I -B`) aggregator `catalogue_atlas_lean.py` (zero bare `assert`s, zero `__pycache__`) to cluster ALL open + recent merged PRs by:
     * Mathematical domain (number theory / Erdős / Bell / algebraic geometry / analysis / PDE / probability / combinatorics / graph theory / algebra / topology / physics / optimization / coding theory / lattice geometry),
     * Contributor / author velocity (top contributors, bots/AI harnesses, patterns),
     * PR status (open vs merged vs draft, review bottlenecks, hot theorems, recently solved open problems!).
   - Save the complete structured catalogue to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/CATALOGUE.md`!

2. **Deep-Dive on Top 10–15 Highest-Signal PRs & Theorems:**
   - Pick the 10–15 highest-signal merged + open PRs (especially any touching Erdős problems, Bell numbers, lattice geometry, coding/Delsarte, spectral/Schur, $p$-adic/modular/Faulhaber, quantum/physics/gravity, or major formalizations) and fetch their actual Lean statements/diffs via `gh api`!
   - Also check `SOP-10` author graph (standout contributors' adjacent public repos).

3. **Turn-0 Domain-Stripped Interposition (`SOP-19` & `SOP-16`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "facebookresearch/atlas-lean Dec 2026 PR catalogue" --text "<domain-stripped summary of top theorems/operators/open PR clusters>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/sop19_interpose.json`.
   - Identify:
     * **Direct convergences** with `Foundation-0/{math0,incentre-lattices,point-charges,gfq-codes,continuum,gravity,fractals,physics0,bayt-al-hikma}` and `Moissanite-Labs/{siliquant,transverse-interp}`,
     * **Overlap / anti-duplicate alerts** (any Erdős or math problem ALREADY solved in `atlas-lean` merged/open PRs so we never duplicate!),
     * **Upstream contribution / cross-pollination openings (`SOP-23`)** (open PRs we can help finish, bugs/vacuities caught, or verified `math0` theorems that fit `atlas-lean`!).

## Required Outputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/CATALOGUE.md` (full categorized inventory of open + recent merged PRs with counts, themes, contributors, and top theorems)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/REPORT.md` (deep-dive analysis, SOP-19 exact-operator convergences, anti-duplicate Erdős/math alerts, and ranked next frontier strikes)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/FINDINGS.md` (**strictly <=35 lines**: repo scale/PR counts [open vs merged], top mathematical clusters, standout breakthroughs/Erdős hits, top 3 exact-operator convergences, top 3 actionable strikes/contributions, and file paths)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_atlas_lean/sop19_interpose.json`

Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
