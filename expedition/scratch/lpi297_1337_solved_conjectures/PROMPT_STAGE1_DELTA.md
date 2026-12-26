You are executing Stage 1 of `LPI-297`: full delta excavation of `1337isnot1337/solved-conjectures` since our last check, plus `SOP-9` (all branches & PRs), `SOP-10` (`1337isnot1337`'s other public repos), and `SOP-19` (`portal_ingest_interpose.py` Turn-0 domain-stripped interposition).

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/` (create if needed).

### Step 1: Find our last recorded watermark for `1337isnot1337/solved-conjectures`
- Search `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` for prior mentions, commit SHAs, dates, or local clones of `1337isnot1337/solved-conjectures`.
- Record the exact prior commit SHA / date / list of previously seen solves in `PRIOR_WATERMARK.md`.

### Step 2: Clone / fetch `1337isnot1337/solved-conjectures` and run `SOP-9` (all branches + PRs)
- Clone `https://github.com/1337isnot1337/solved-conjectures` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/repo` (with all branches fetched!).
- Via `gh api` (note: you are an external worker, so `gh api` is allowed for you!):
  - Save repo metadata (`repo.json`), ALL branches (`branches.json`), ALL open and closed PRs (`pulls.json`), and ALL commits on `main` + non-`main` branches since our last check (`commits_delta.json` / `git log --all --stat`).
  - Enumerate EVERY solve / problem directory / Lean file / proof document in the repo, explicitly tagging each one as **NEW since last check** vs **UPDATED since last check** vs **PREVIOUSLY SEEN**.
  - For EVERY new or updated solve (especially ALL Erdős problems!): read the actual statement, proof method, Lean axioms/status (`sorry` count, `#print axioms` if present, `lakefile`/Mathlib version), key constructions, explicit polynomials/matrices/sequences/bounds/graphs/constants!

### Step 3: `SOP-10` Author-Graph Sweep (`1337isnot1337`)
- Query `gh api users/1337isnot1337/repos --paginate` (`isPrivate==false`), save to `AUTHOR_REPOS.json`.
- Identify ANY newly created repos or repos pushed since our last check (Dec 2026) and briefly inspect their README / purpose.

### Step 4: `SOP-19` Turn-0 Domain-Stripped Interposition + Active Target Cross-Check
- Strip domain labels from the new solves and run:
  `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "1337isnot1337/solved-conjectures delta solves" --text "<domain-stripped operator summary of all new solves>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/INTERPOSE_HITS.json`
- Explicitly cross-check every new solve against:
  1. Our 14 active Erdős targets: `#151, #195, #243, #273, #311, #361, #600, #616, #628, #642, #644, #686, #1056, #1082` (plus any other Erdős solves in `Foundation-0/math0`, e.g., odd-girth / #361 / #535 / #1017 / #1132 / #1160-#1163 / #1056 / etc.).
  2. Our active mathematical & ML pillars: `Foundation-0/math0`, `Foundation-0/continuum` (LiftedConeDefect, trace-1 Gram envelope, Ṭūsī 4D simplex, Hadamard/Clebsch), `Foundation-0/incentre-lattices`, `Foundation-0/bayt-al-hikma`, `Foundation-0/verge`, `Moissanite-Labs/{quant,interp}`, and `[REDACTED_SECRET:private_org_ref]` (NOTE: keep any private `definition` notes strictly in scratch, never in public repo files!).

### Step 5: Write Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/NEW_SOLVES_INVENTORY.json`: structured JSON array of EVERY new/updated solve with:
   - `id`, `title`, `erdos_number` (or null), `commit_sha`, `commit_date`, `branch`, `files`, `lean_status` (`verified`/`sorry`/`informal`), `mathematical_domain`, `bare_operators` (Stage A->B), `candidate_exact_objects` (list any explicit integer polynomials, symmetric/Gram/adjacency matrices, or integer sequences/bounds appearing in the problem or proof so Stage 2 can feed them straight into `aletheia alg-sieve`!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/DELTA_REPORT.md`: concise, dense summary of all new solves, `SOP-9` branches/PRs, `SOP-10` author repos, `SOP-19` interposition hits, and top convergence candidates for our work.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi297_1337_solved_conjectures/RECEIPT_STAGE1_DELTA.md` (**STRICTLY `<= 25` lines!**):
   - Prior watermark SHA/date -> new `HEAD` SHA/date
   - Exact count of NEW solves & UPDATED solves (list every single one with Erdős # if applicable!)
   - Branch count, PR count, notable `SOP-10` author repos pushed recently
   - Top convergence hits with our active work (exact problem/repo names)
   - SHA-256 of `NEW_SOLVES_INVENTORY.json` and `DELTA_REPORT.md`.

Work quickly and thoroughly (target 2–3 minutes).
