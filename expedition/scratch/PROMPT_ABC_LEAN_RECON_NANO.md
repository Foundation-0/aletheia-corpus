# Task: Fast GitHub API Recon on `lsernau/abc-lean` + `lsernau` Author Graph (`SOP-9`, `SOP-10`, `SOP-18`)

**STRICT `H4` COMPLIANCE:** Zero Claude. Read-only API recon (do NOT clone `abc-lean`; another worker is cloning it).

## Steps (fast `gh api` / `curl` calls — finish in <90s!)
1. Fetch repo metadata, default branch, description, stars, forks, license, created/pushed timestamps, and **README.md** of `lsernau/abc-lean`.
2. **SOP-9:** List ALL branches, tags, open & recently closed PRs, open & recently closed issues, and last 25 commits of `lsernau/abc-lean`.
3. **SOP-10:** List ALL public repos (`isPrivate==false`) of GitHub user `lsernau` (name, description, language, stars, pushed_at, topics, URL) + user profile (bio, blog/website, company, twitter/links).
4. List the full recursive git file tree of `lsernau/abc-lean` default branch (`gh api repos/lsernau/abc-lean/git/trees/HEAD?recursive=1`) so we immediately see every `.lean` file, doc, blueprint, script, and `lakefile`!
5. Extract all outbound URLs from README / repo metadata (`SOP-18` link DAG seed).

## Outputs Required
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/RECON_SUMMARY.md` (**STRICTLY `<= 38` lines**, crisp, high-density summary: what `lsernau/abc-lean` claims to prove, exact file tree summary, branches/PRs/issues, recent commits, `lsernau` public repos, outbound links) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/RECON_FULL.json` (raw metadata).
