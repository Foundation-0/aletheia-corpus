# Task: Full Portal Excavation, Author-Graph Sweep, & Turn-0 Interposition for `peachey2k2/kakko` (`LPI-439`)

## Objective
Perform a complete, lossless, read-only portal excavation of GitHub repo `peachey2k2/kakko` following Aletheia SOP-9 (all branches & open PRs), SOP-10 (author public repo graph `isPrivate==false`), SOP-18 (nested-link DAG triage), and SOP-19 (Turn-0 domain-stripped interposition via `portal_ingest_interpose.py`).

## Working Directory & Ownership
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi439_peachey2k2_kakko`
- Save all raw API/CLI outputs in `./raw/`, shallow/full repo clone in `./repo/`, and final digest in `./PORTAL_KAKKO_DIGEST.md`.
- **DO NOT** edit any files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` yet (record exact suggested ledger snippets inside `./PORTAL_KAKKO_DIGEST.md` so the canon writer folds them in cleanly with zero races).
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`), zero `__pycache__`, zero CAPTCHA bypass, public endpoints only.

## Execution Steps
1. **Repo Metadata, License, Branches, Open PRs, & Issues (SOP-9):**
   - Query `gh api repos/peachey2k2/kakko` -> save `./raw/repo_meta.json` (capture description, language, stars, license SPDX, default branch, created/pushed timestamps, homepage).
   - Query `gh api repos/peachey2k2/kakko/branches` -> save `./raw/branches.json` (enumerate ALL non-default branches vs default branch).
   - Query `gh pr list --repo peachey2k2/kakko --state open --json number,title,headRefName,baseRefName,updatedAt,body` -> save `./raw/open_prs.json`.
   - Query `gh issue list --repo peachey2k2/kakko --state open --limit 30 --json number,title,updatedAt,labels` -> save `./raw/open_issues.json`.
   - Clone `https://github.com/peachey2k2/kakko.git` into `./repo/` (checkout default branch; if non-default branches exist, record `git log --oneline <default>..<branch> | head -n 20` in `./raw/branch_diffs.txt`).
   - Read `LICENSE` / `COPYING` (if present) VERBATIM -> save to `./raw/LICENSE_COPY.txt` and flag any non-OSI / restrictive / NC / no-AI / TDM clauses immediately!
2. **Deep Code & Architecture Inventory (`T^0` Primary Files):**
   - List full file tree, LOC by language, `README.md`, docs, benchmarks, tests, kernels/algorithms/data structures.
   - Read `README.md` and core source files directly (no skimming!) to extract:
     - Exact problem solved, exact mathematical/algorithmic/systems primitives (Stage A label-stripped bare operators!),
     - Exact equations, complexity bounds, data structures, ISA/GPU/compiler/ML/graph/math techniques,
     - Claims vs code reality check (verify what is actually implemented & tested vs roadmap/claims; note any obvious bugs, subtle edge cases, or high-value convergences with our 7 pillars!).
3. **Author-Graph Public Repo Scan (SOP-10):**
   - Query `gh repo list peachey2k2 --visibility public --limit 50 --json name,description,primaryLanguage,stargazerCount,pushedAt,isFork,licenseInfo` -> save `./raw/author_repos.json`.
   - Flag any sibling repos relevant to inference, kernels, math, quantization, compilers, graphs, physics, or verification.
4. **Nested-Link Excavation (SOP-18):**
   - Extract all outbound URLs (papers, arXiv, blogs, benchmarks, companion repos, HF links) from `README.md` and docs -> save `./raw/outbound_links.txt` and classify high-signal links (depth 1).
5. **Turn-0 Domain-Stripped Interposition (SOP-19):**
   - Strip domain vocabulary to bare mathematical/algorithmic/systems operators (`Stage A -> Stage B`).
   - Run:
     ```bash
     CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 \
     python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py \
       --title "peachey2k2/kakko" \
       --text "<concise bare-operator summary of kakko>" \
       --json > ./raw/interpose_kakko.json
     ```
   - Inspect top interposition hits across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`) and evaluate each hit strictly under Law 5 (exact-operator transfer vs vocabulary coincidence!).
6. **Write Concise Digest `./PORTAL_KAKKO_DIGEST.md`:**
   - Top 15 lines MUST give an executive summary: repo SHA, license verdict (OSI vs restrictive!), language/LOC, what `kakko` actually is, branches/open PRs count, top `portal_ingest_interpose.py` pillar hits, and top 1–3 concrete falsifiable next experiments/audits (with recommended model routing respecting H4!).
   - Include full code-vs-claims inventory, exact bare-operator extraction (Stage A -> B), author-graph highlights, outbound link DAG summary, and SHA-256 of `PORTAL_KAKKO_DIGEST.md` + `raw/interpose_kakko.json`.
