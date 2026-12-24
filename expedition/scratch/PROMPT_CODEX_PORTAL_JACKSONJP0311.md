# Task: Full Portal & Author-Graph Excavation of `jacksonjp0311-gif` (`cortex-artificial-cognition` + All Public Repos)

## Portal Inputs
- Primary portal URL: `https://jacksonjp0311-gif.github.io/cortex-artificial-cognition/index.html`
- GitHub author: `jacksonjp0311-gif` (`https://github.com/jacksonjp0311-gif`)

## Mandatory Protocols & Constraints
1. **H4 / Zero-Spend / Host Safety:** `100%` non-Claude (`codex`), `SPEND_USD=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `THIRD_PARTY_PRS=0` (DO NOT open issues or PRs on `jacksonjp0311-gif` repos; log any contribution candidates locally on HOLD). Keep peak local Python RSS `<150 MiB` (`MemAvailable ~1.2 GiB`).
2. **NO Concurrent Edits to Shared Ledgers:** Do NOT modify `cartography/*.md` (concurrent `@kaizen-core` Cycle 99 owns them). Write ALL outputs into `$HOME/Projects/expedition/scratch/portal_jacksonjp0311/` and `$HOME/Projects/expedition/scratch/portal_jacksonjp0311_receipt.txt`. Clone temporary git repos ONLY under `$HOME/.cache/aletheia-work/portal-jacksonjp0311/` using HTTPS and `rm -rf $HOME/.cache/aletheia-work/portal-jacksonjp0311` before exiting (`CLEANUP_OK=YES`).
3. **Anti-Skim Discipline (`K-11`, Laws 1–5):**
   - Do NOT skim READMEs or landing-page marketing text! Inspect actual code, equations, data structures, hyperparameters, tests, demos, JS/Python/Rust/C++ implementations, and papers/docs across the site and every substantive public repo.
   - **Law 2 (Steelman Before Falsifying):** Separate prototype friction (stubbed files, hardcoded thresholds, missing guards) from real architectural/mathematical structure; evaluate the strongest repaired version before closing any thread.
   - **Law 4 (Honest Novelty Accounting):** Default `N0` unless genuine `N1`/`N2` structural mechanism or exact obstruction is verified against code and prior art.
   - **Law 5 (`Stage A -> Stage B` Domain-Stripped Interposition, `0` Vocabulary Smuggling):** Strip all cognitive/neuroscience/cortex terminology down to bare mathematical & algorithmic operators before comparing to our 7 pillars! Never claim cross-domain unity from words like "cortex", "memory", "resonance", "sleep", "attention", or "plasticity".

## Exact Execution Steps
1. **Site & Nested-Link Crawl (`SOP-18`):**
   - Fetch `https://jacksonjp0311-gif.github.io/cortex-artificial-cognition/index.html` and recursively inspect linked HTML/JS/CSS/JSON/Markdown/PDF/GitHub URLs (`depth 1 -> 2 -> 3`, cycle-safe, public-only, `0` CAPTCHA bypass).
   - Save the outbound link DAG to `$HOME/Projects/expedition/scratch/portal_jacksonjp0311/LINK_DAG.json`.
2. **Full GitHub Author-Graph, Non-`main` Branch & Open-PR Excavation (`SOP-9` & `SOP-10`):**
   - Enumerate ALL public repos (`isPrivate==false`) of `jacksonjp0311-gif` via `gh api users/jacksonjp0311-gif/repos --paginate` (also check profile bio, gists, orgs, starred/linked repos if relevant).
   - For EVERY substantive public repo:
     - Enumerate ALL non-`main` branches (`gh api repos/jacksonjp0311-gif/<repo>/branches`) and ALL open PRs (`gh api repos/jacksonjp0311-gif/<repo>/pulls?state=open`) + recent commits (`SOP-9`).
     - Shallow-clone high-signal repos into `$HOME/.cache/aletheia-work/portal-jacksonjp0311/<repo>` and read the actual core implementation files, mathematical formulas, update rules, tests, and benchmarks!
   - Save the complete repo + branch + open-PR catalog to `$HOME/Projects/expedition/scratch/portal_jacksonjp0311/AUTHOR_GRAPH_JACKSONJP0311.md`.
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Distill every genuine mechanism found across `cortex-artificial-cognition` and `jacksonjp0311-gif`'s repos into bare, label-free operators (`Stage A -> Stage B`).
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "jacksonjp0311-gif cortex-artificial-cognition" --text "<concise bare-operator summary>" --json`
   - Save raw JSON output to `$HOME/Projects/expedition/scratch/portal_jacksonjp0311/INTERPOSE_RAG.json` and evaluate EVERY top hit strictly under Law 5 (exact-operator match vs explicit obstruction / non-match, `0` vocabulary smuggling).
4. **Stage-1 Exact-$\mathbb{Q}$ / CPU Verification & Falsification Probe (`Law 2/3`):**
   - Pick the top 1–3 concrete quantitative/algorithmic mechanisms (or failure modes / stability claims / routing / memory / spectral / quantization / precision dynamics) actually implemented in `jacksonjp0311-gif`'s code.
   - Write a standalone, zero-shared-code exact-$\mathbb{Q}/\mathbb{Z}$ or deterministic CPU probe script (`$HOME/Projects/expedition/scratch/portal_jacksonjp0311/stage1_probe.py`, `0` bare `assert`s) testing:
     (a) whether the repo's claimed invariants/dynamics actually hold under exact arithmetic & edge cases,
     (b) whether a steelmanned/repaired exact operator resolves any instability/cliff/degeneracy, and
     (c) concrete transfer or obstruction relative to our `Moissanite-Labs` AI pillars (`siliquant`, `transverse-interp`, `hone`) or `Foundation-0` STEM pillars (`math0`, `silic0n`) — strictly respecting `LPI-122` org routing!
   - Run `stage1_probe.py` under all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and verify `rc=0`.
5. **Zero-Drop Upstream Contribution Triage (`SOP-23`, HOLD ONLY):**
   - If you find real bugs, numerical instabilities, missing guards, or exact sharpenings in `jacksonjp0311-gif`'s repos, log them clearly in `$HOME/Projects/expedition/scratch/portal_jacksonjp0311/UPSTREAM_CANDIDATES_HOLD.md` (`THIRD_PARTY_PRS=0`, DO NOT open PRs/issues!).
6. **Final Report, Cleanup & Receipt:**
   - Write the full, structured report (with explicit `N0`/`N1`/`N2` tags, exact `file:line` citations, steelman vs falsification verdicts, exact-operator transfers vs obstructions, and recommended next experiments respecting `LPI-122` org routing) to:
     `$HOME/Projects/expedition/scratch/portal_jacksonjp0311/PORTAL_JACKSONJP0311_REPORT.md`
   - Delete `$HOME/.cache/aletheia-work/portal-jacksonjp0311`.
   - Write a crisp `<=25`-line receipt to `$HOME/Projects/expedition/scratch/portal_jacksonjp0311_receipt.txt`:
     `PORTAL=https://jacksonjp0311-gif.github.io/cortex-artificial-cognition/index.html`
     `GITHUB_USER=jacksonjp0311-gif`
     `PUBLIC_REPOS_COUNT=...`
     `NON_MAIN_BRANCHES_CHECKED=...`
     `OPEN_PRS_CHECKED=...`
     `NESTED_LINKS_CRAWLED=...`
     `TOP_REPOS=...`
     `BARE_OPERATORS=...`
     `INTERPOSE_TOP_HITS=...`
     `STAGE1_PROBE_3X_I=PASS/NA`
     `KEY_FINDINGS=...`
     `EXACT_TRANSFERS=...`
     `OBSTRUCTIONS_REJECTED=...`
     `UPSTREAM_PR_CANDIDATES_HOLD=...`
     `NOVELTY_TAGS=...`
     `RECOMMENDED_TARGET_ORG=...`
     `REPORT_PATH=~/Projects/expedition/scratch/portal_jacksonjp0311/PORTAL_JACKSONJP0311_REPORT.md`
     `BARE_ASSERTS=0`
     `LAKE_BUILDS=0`
     `GPU_RUNS=0`
     `SPEND_USD=0`
     `THIRD_PARTY_PRS=0`
     `CLEANUP_OK=YES`
