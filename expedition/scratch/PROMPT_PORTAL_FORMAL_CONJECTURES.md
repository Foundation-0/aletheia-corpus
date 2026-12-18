# Fast Portal Excavation: google-deepmind/formal-conjectures (Recent Dec 2026 Commits, Open PRs & Bell Numbers)

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_formal_conjectures/`. Create the directory if needed.

## Mission (Aletheia Laws 1-5, SOP-9, SOP-10, SOP-18, SOP-19 — Fast High-Signal Excavation!)
1. **Recent Activity & Open PRs (`SOP-9`, Last 72h Including Latest Commits):**
   - Query `google-deepmind/formal-conjectures` via `gh api` (read-only! Do NOT clone the entire giant repo unless needed — fetch recent commits, commit diffs, open/recently-merged PRs, and specific files cleanly via `gh api`!):
     * `gh api 'repos/google-deepmind/formal-conjectures/commits?per_page=30'`
     * `gh pr list -R google-deepmind/formal-conjectures --state all --limit 30 --json number,title,state,author,updatedAt,mergedAt,url,headRefName`
     * Search specifically for **Bell numbers** (`gh api` code search / PR search / commit messages mentioning `bell`, `Bell`, `Touchard`, `Dobinski`, `Stirling`, `Kurepa`, etc.!).
   - Fetch the FULL Lean files and PR discussions for the recent Bell-numbers work and the top 5 most interesting recent commits/PRs (especially proofs/conjectures landed in the last 24–72 hours, including the update ~5 minutes ago!).
2. **Author Graph & Outbound Links (`SOP-10`, `SOP-18`):**
   - Note the authors of the recent Bell-number / standout PRs and any outbound paper/arXiv/GitHub links (depth 1->2, public only). Save to `link_dag.json`.
3. **Domain-Stripped Interposition (`SOP-16`, `SOP-19`):**
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "google-deepmind/formal-conjectures recent Bell numbers & Dec 2026 proofs" --text "<stripped operator summary + exact Bell/conjecture statements>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_formal_conjectures/sop19_interpose.json`
   - Cross-check specifically against our verified exact operators:
     * $p$-adic / Tropical Newton polygons & `K = p - 1` Faulhaber wall (`Foundation-0/math0`, `task-54068`, `E6`),
     * Hankel / Schur-complement / Faddeev–LeVerrier determinants (`point-charges`, `continuum`, `math0`),
     * Binomial supercongruences / Fuss–Catalan / Morita $\Gamma_p$ (`math0`),
     * Today's 3 portals (`arXiv:2612.28414v1` Erdős #361, `OPH`, `Hexagon`),
     * `Bayt al-Hikma` (`SOP-16`).
4. **Select 2–3 Solvable Frontier Math Convergence Targets (for Amazon Ergo on Hermes!):**
   - Pick 2–3 concrete, **actually solvable** (NOT multi-decade famous walls!) frontier math theorems/generalizations/open formal-conjecture sub-cases emerging from the Bell-numbers / recent `formal-conjectures` updates braided with our exact operators — with explicit exact-$\mathbb{Q}$ & Lean 4 kill gates!
   - Also check whether any open conjecture in `formal-conjectures` is ALREADY solved by one of our verified `Foundation-0/math0` theorems (upstream PR / attribution opportunity per `SOP-23`!).

## Required Outputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_formal_conjectures/REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_formal_conjectures/FINDINGS.md` (**strictly <=35 lines**: top recent commits/PRs incl. Bell numbers with exact file/PR links, verbatim Lean statements, top 3 exact-operator convergences, top 2–3 solvable frontier math targets for Amazon Ergo + kill gates, and any upstream `formal-conjectures` PR gap)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_formal_conjectures/sop19_interpose.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_formal_conjectures/link_dag.json`

Be fast and focused (~3–5 min target). Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
