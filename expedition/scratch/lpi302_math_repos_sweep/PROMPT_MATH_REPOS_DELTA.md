# LPI-302B: Frontier Math Repos Progress & New Solves Delta Sweep (`openai/math` + Sibling Math Repos)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_math_repos_sweep/`

## Target Repos to Check (SOP-9 Full-Branch & Open-PR Excavation — NO recursive `?recursive=1` git-tree blasts!)
Check recent commits (last 14 days / since Dec 14, 2026), ALL non-`main` branches, open & recently merged PRs, issues, and new Lean/proof files across:
1. **`openai/math`** (PRIMARY TARGET — check every branch, PR, commit, and file delta since Dec 14, 2026! Check `openai`'s public math/formal repos too via `gh repo list openai --limit 40`.)
2. **`openai/jillclimb`** (check new commits, branches, PRs, problems)
3. **`dumbjack/erdos-642-lean`** (ACTIVE COLLISION SCREEN on our Erdős `#642` target — check exact theorem statement, Lean axioms/`sorry`/`native_decide`, license, and whether it truly disproves `#642` or has vacuity/stub issues!)
4. **`Javilop/erdos-616-local-transversals`** (ACTIVE COLLISION SCREEN on our Erdős `#616` target — compare bound & Lean axioms vs our `Foundation-0/math0#188` $5t \le r+4$ and `1337isnot1337`'s $1/(5+10^{-8})$!)
5. **`dawncx0825/JSP-000546`** (and check `dawncx0825` public repos for `JSP-000522` / new Erdős solves!)
6. **`google-deepmind/formal-conjectures`** & **`facebookresearch/atlas-lean`** (latest commits & merged/open PRs since `scratch/portal_watch/fc_atlas_watermark.json`)
7. **`teorth/erdosproblems`** (latest commits/PRs — any newly solved Erdős problems in Dec 19–23, 2026, especially checking collisions with our 14 active targets: `#49, #147, #223, #308, #361, #465, #478, #579, #616, #642, #724, #908, #1060, #1094`)
8. **`lsernau`** public repos (`abc-lean`, `grh-lean`, or any brand-new public repos!) & **`1337isnot1337/solved-conjectures`** (any reaction/activity on PR `#2804` or brand-new commits since `28328e858`!)

## Method & Discipline (Complete in <= 240 seconds)
- Use `gh api` with bounded pagination (`--jq`, `per_page=30`, ZERO `?recursive=1` tree dumps on huge repos!).
- For **`dumbjack/erdos-642-lean`** and **`Javilop/erdos-616-local-transversals`** and any NEW solves in **`openai/math`**: actually fetch & inspect the key `.lean` / README / theorem statement files so we have **full-text Law-4 verification** (check `sorry`, `axiom`, `native_decide`, exact formal statement vs Erdős problem statement — ZERO title-memory!).
- Deduplicate against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "..." --text "..." --json` on the top 2–3 genuinely new findings (domain-stripped per Law 5).
- Do NOT write any private repo references.

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi302_math_repos_sweep/`)
1. **`MATH_REPOS_DELTA_REPORT.md`**:
   - Executive Summary Table (Repo | Latest Commit/Date | Branches/Open PRs | New Solves Since Watermark | Collision w/ Our 14 Targets | Law-4 Verdict)
   - Dedicated Deep Section on **`openai/math`** (and `openai` public math repos)
   - Dedicated Full-Text Audit of **`dumbjack/erdos-642-lean`** (does it genuinely disprove Erdős `#642`? Exact theorem statement, `sorry`/`axiom` audit!)
   - Dedicated Full-Text Audit of **`Javilop/erdos-616-local-transversals`**
   - Delta across `dawncx0825/*`, `formal-conjectures`, `atlas-lean`, `teorth/erdosproblems`, `lsernau/*`, `1337isnot1337/solved-conjectures`
   - SOP-19 Interpose Hits + Recommended Top 3 Immediate Actions
2. **`MATH_REPOS_DELTA.json`** (structured inventory of all checked repos + new solves)
3. **`RECEIPT_LPI302B_REPOS.md`** (strictly <= 25 lines: SHA-256 of deliverables, exact `openai/math` status, exact `#642` & `#616` audit verdicts, and top 5 new solves/deltas found).
