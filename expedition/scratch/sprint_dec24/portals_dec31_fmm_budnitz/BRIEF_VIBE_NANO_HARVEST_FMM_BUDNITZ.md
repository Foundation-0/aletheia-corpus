# Lossless T^0 Portal Harvest, Branch/PR/Author-Graph Excavation & SOP-19 Interposition: FMM Oblique Records, FastMatrixMultiplication, and Jacob Budnitz Mathematics

## Target Portals (Public Only, Zero CAPTCHA Bypass, Zero Posting!)
1. `https://github.com/heht24-cyber/fmm-oblique-records`
2. `https://github.com/dronperminov/fastmatrixmultiplication`
3. `https://jacobbudnitz.com/mathematics` (plus any directly linked public PDF/HTML/GitHub solve pages — depth 1->2, cycle-safe, save link DAG!)

## Mission (Read-Only Excavation + Local T^0 Harvest under CWD)
Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/`

1. **GitHub Repos (`heht24-cyber/fmm-oblique-records`, `dronperminov/fastmatrixmultiplication`) — SOP-9 & SOP-10:**
   - Check repo metadata (`gh api repos/<owner>/<repo>`), ALL branches (`gh api repos/<owner>/<repo>/branches`), ALL open PRs (`gh api repos/<owner>/<repo>/pulls?state=open`), and author public repos (`gh api users/<owner>/repos?per_page=50`, filtering `isPrivate==false`).
   - Shallow-clone (`git clone --depth 1`) both public repos into `t0_raw/fmm-oblique-records` and `t0_raw/fastmatrixmultiplication` (if large binaries exist, inspect sizes first; keep text/code/scheme files cleanly; delete `.git` if huge, or keep shallow `.git` if <10MB).
   - Extract exact lists of:
     - Matrix multiplication shapes `<m, n, k>`, ranks `R`, coefficient rings (`F_2`, `F_3`, `Z`, `Z/2Z`, `Q`, `oblique`/`border`), and explicit scheme file paths — especially ANY **`F_2` schemes that fail to lift to `Z` or `Z/4Z`** or **new oblique / low-rank records**!
     - Any interesting algorithms/flip-graph tools in `dronperminov/fastmatrixmultiplication` or author sibling repos.
2. **Jacob Budnitz Mathematics (`https://jacobbudnitz.com/mathematics`) — SOP-18:**
   - Fetch `https://jacobbudnitz.com/mathematics` cleanly via `curl -fsSL` into `t0_raw/jacobbudnitz_mathematics.html`, extract clean text + all outbound links (save link DAG to `t0_raw/budnitz_links.json`), and fetch high-signal public math solve pages / GitHub repos / Lean/PDF texts (depth 1->2; convert PDFs via `pdftotext` if available; skip anything gated/CAPTCHA/private).
   - Summarize EVERY distinct mathematical solve / theorem / problem listed, noting exact statements, proof status (Lean/prose/computational), and potential exact-operator convergences with our pure-math / physics / FMM work!
3. **SOP-19 Turn-0 Interposition (`portal_ingest_interpose.py`):**
   - Strip labels to raw bare operators (bilinear tensor rank, mod-p to mod-p^2 lifting, oblique/border tensor decomposition, flip-graph search, plus bare primitives from Budnitz's solves) and run:
     `TMPDIR=/dev/shm PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "FMM oblique records, fastmatrixmultiplication, and Budnitz mathematics" --text "<bare-operator text>" --json > interpose_fmm_budnitz.json`
4. **Write a crisp `<=35`-line receipt** at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_fmm_budnitz/FMM_BUDNITZ_HARVEST_RECEIPT.md`
   listing:
   - Exact branch/open-PR/author-graph summaries for both GitHub repos (including exact file paths of the most interesting `F_2` / `Z` / oblique schemes for immediate exact Witt-carry mod-4 testing!),
   - Complete bulleted list of solves found on `jacobbudnitz.com/mathematics` with raw file paths and top candidate(s) for why-peeling/verification,
   - `SOP-19` `interpose_fmm_budnitz.json` pillar hits and top RAG matches.
