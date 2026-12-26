# LPI-192 Fast Portal Census, SOP-9/10/19 Interposition & Ledger Sync: `1337isnot1337/solved-conjectured`

You are a fast precision portal scout operating from `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.
Perform ALL of the following steps cleanly and concisely, keeping disk hygiene spotless (`PYTHONDONTWRITEBYTECODE=1`, no junk files):

## 1. Exact Repo Resolution, Author Graph (`SOP-10`), & Full Branch / PR Excavation (`SOP-9`)
1. Run `gh repo list 1337isnot1337 --limit 50 --json name,description,updatedAt,pushedAt,isPrivate,url` (filter `isPrivate == false`) to verify the exact repo name (checking `solved-conjectured` and any close variant like `solved-conjectures`, plus any newly updated public sibling repos).
2. Set `TARGET_REPO` to the matching public repo (preferring exact `1337isnot1337/solved-conjectured`, else exact closest match from her public list).
3. Inspect via `gh`:
   - Default branch, ALL non-default branches (`gh api repos/$TARGET_REPO/branches --paginate --jq '.[].name'`),
   - ALL open PRs and recent merged/closed PRs (`gh pr list --repo "$TARGET_REPO" --state all --limit 40 --json number,title,state,isDraft,headRefName,updatedAt,url`),
   - Open issues (`gh issue list --repo "$TARGET_REPO" --state open --limit 30 --json number,title,updatedAt,url`),
   - Recent commits (`gh api "repos/$TARGET_REPO/commits?per_page=30" --jq '.[] | "\(.sha[0:10]) \(.commit.committer.date) \(.commit.message | split("\n")[0])"'`).
4. Clone `https://github.com/$TARGET_REPO.git` (depth 50, no checkout of huge binary blobs if any) into:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo`
   Also fetch non-default branches (`git fetch --all --prune` shallowly if needed) and inspect their diff summaries against `main`.
5. Catalogue the repository contents:
   - Lean toolchain / Mathlib version (`lean-toolchain`, `lakefile.*`, `lake-manifest.json` if present),
   - Full list of conjectures/problems/theorems solved or in progress (directory tree, top `.lean`/`.md`/`.tex`/`.py` files, file counts, total line counts, `sorry` / `admit` / custom `axiom` census across `.lean` files using `rg`!),
   - Highlight the **newest / most recent** work (commits & PRs from the last 14 days, especially Dec 2026) and any open gaps, bottlenecks, sharpenable bounds, or unproved follow-ups!

## 2. Turn-0 Domain-Stripped Interposition (`SOP-19`)
Run:
```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py \
  --title "<TARGET_REPO> solved conjectures portal" \
  --text "<domain-stripped summary of bare mathematical operators, inequalities, structures, and obstructions found in the repo>" \
  --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/interpose_turn0.json
```
Extract the top non-smuggling, exact-operator intersections with our verified `Foundation-0/math0` / `Foundation-0/continuum` / `aletheia` tracks (especially recent PRs `#201–#287` — abc/Witt walls, Weak BSD / Strong BSD $p$-adic / $\mathrm{Sym}^2 E$ spectral defect, Erdős closures, inverse charts / cancellation dichotomy, Hankel / Davenport / Catalan / sumset tools).

## 3. Persist `LPI-192` Across All Expedition Ledgers (`SOP-12`)
Update cleanly (append-only / surgical edits, preserving existing structure and keeping `EXPERIMENTATION_QUEUE.md` active open WIP `<= 25` — archive/mark any already-completed rows if needed so open WIP stays `<= 25`):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`: append 1 valid JSON line with `id: "LPI-192"`, `kind: "portal"`, `ts_utc`, `text`, `status: "ALIVE"`, `active_operators`, `pointers`.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`: add `LPI-192` entry (`ALIVE`).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`: add `EXP-LPI192-SOLVED-CONJECTURED-EXCAVATE` (and verify total open WIP `<= 25`).
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`: add a concise portal entry for `$TARGET_REPO` with exact commit SHA, branch/PR counts, sorry/axiom census, and top new discoveries.
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`: append a brief `PREREG-LPI-192-V1` entry with SHA-256 of `CATALOGUE_SOLVED_CONJECTURED.md`.

## 4. Deliverables
Write TWO files:
1. Full structured catalogue: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/CATALOGUE_SOLVED_CONJECTURED.md` (with exact repo URL, resolved slug, commit SHA, branches, PRs, issues, toolchain, full problem/file inventory, `sorry`/`axiom` counts, newest work breakdown, `SOP-19` exact-operator hits, and top 3–5 concrete high-value opportunities for deep follow-up / cross-pollination / unique contribution).
2. Crisp `<= 30`-line receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_NANO.md` containing:
   - Resolved repo slug, HEAD SHA, toolchain, file/line/`sorry`/`axiom` counts, branch/PR/issue counts,
   - Top 5 newest / highest-signal breakthroughs in the repo,
   - Top 3 exact-operator convergences & contribution/unlock hooks for our follow-up wave,
   - Confirmation that all 5 ledgers were updated and `EXPERIMENTATION_QUEUE.md` WIP `<= 25`.
