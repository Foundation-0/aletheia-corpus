You are conducting a thorough, disciplined Aletheia Method math portal excavation on GitHub user `thomasprellberg` (`https://github.com/thomasprellberg`).

Follow these exact steps efficiently (batch shell commands to stay well within turn/time limits):

1. **Author Profile & Full Public Repo Census (SOP-10):**
   - Run `gh api users/thomasprellberg` (bio, blog/website, company, public_repos, followers).
   - Fetch ALL public repos (paginate if >100):
     `gh api --paginate "users/thomasprellberg/repos?per_page=100&type=owner&sort=updated"`
     Filter strictly to `private == false`. Record name, fork status, language, stars, pushed_at, license, homepage, description, default_branch. Also check public gists (`gh api users/thomasprellberg/gists`) and public org memberships (`gh api users/thomasprellberg/orgs`) if relevant.

2. **Deep Inspection of Math / Verification / Science / High-Signal Repos (SOP-9 & SOP-18):**
   - For every non-trivial / original / math / Lean / Coq / Isabelle / Python / physics / combinatorics / number-theory / ML repo (and any notable forks with ahead commits):
     - Enumerate ALL branches (`gh api repos/thomasprellberg/<repo>/branches`) and compare non-default branches against the default branch.
     - Enumerate ALL open PRs (`gh api "repos/thomasprellberg/<repo>/pulls?state=open&per_page=30"`) and recent closed/merged PRs (`state=closed&per_page=10`) plus recent commits (`commits?per_page=10`).
     - Fetch `README.md`, file tree (`git/trees/<default_branch>?recursive=1` bounded), and inspect the core mathematical files (Lean theorems, `sorry` counts, axioms, Python proofs/solvers, papers/PDF links/TeX/notebooks).
     - Record outbound links (arXiv, blog/homepage, Zenodo, HuggingFace, collaborator GitHub repos) per SOP-18. If a homepage/blog has math notes or paper lists, fetch public text cleanly (zero CAPTCHA bypass).

3. **Law-5 Domain-Stripped Turn-0 Interposition (SOP-19):**
   - Strip domain vocabulary to bare mathematical operators/invariants (e.g., generating functions, kernel method, lattice walks, Schur complements, transfer matrices, Lean formalizations, Erdős problems, q-series, minimax LPs, spectra, analytic continuation, etc.).
   - Run the local interposer tool (do NOT pass `--rag-db`):
     ```bash
     python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py"        --title "GitHub portal thomasprellberg"        --text "<concise bare-operator summary of thomasprellberg's key math structures and open problems>"        --json
     ```
   - Inspect the top interposition hits across our 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`, `math0`/`quotient-lp`/`incentre`/`point-charges`/`continuum`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Hikma`) and separate genuine exact-operator seams from vocabulary-only false positives (Law 5).

4. **Steelman & Unlock / Convergence Triage (Laws 2, 4, SOP-22, SOP-23):**
   - Identify:
     (a) **Verified/Reusable Theorems or Artifacts** (exact file paths, commit SHAs, theorem names, `sorry`/axiom status).
     (b) **Open Problems / `sorry`s / Unresolved Obstructions** we could potentially close using our `abc-improved`, `incentre-lattices`, `continuum` (Schur/Krein/TapTripod), `math0` (Strassen/CAT(0)/Selberg/Erdős), or DAZE machinery.
     (c) **Exact-Operator Convergences** (tagged honestly: `EXACT`, `CONDITIONAL`, or `NO-TRANSFER`) with specific target repos (`Foundation-0/math0`, `Foundation-0/continuum`, `Foundation-0/fractals`, `Moissanite-Labs/...`).
     (d) **Upstream Contribution Opportunities** (`SOP-23`: real bugs, missing proofs, `sorry` closures, or speedups — READ-ONLY for now, do NOT open any PR or comment on GitHub!).

5. **Deliverables (MUST WRITE BOTH FILES):**
   - Full detailed report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/EXCAVATION_thomasprellberg.md`
   - Compact executive summary (`<= 30 lines`, hard cap!) for coordinator triage: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals_20261219/SUMMARY_thomasprellberg.md`
     Format of `SUMMARY_thomasprellberg.md`:
     - Line 1: `# thomasprellberg — Portal Excavation Summary`
     - Profile + public repo count + top math repos (with stars, lang, pushed_at, non-default branches, open PRs)
     - Core mathematical operators (Stage A->B bare forms)
     - Exact-operator convergences & interposition hits (`EXACT` / `CONDITIONAL`)
     - Top 2-3 high-leverage strike candidates (falsifiable kill gate + target repo)
     - Pointer to `EXCAVATION_thomasprellberg.md`

Do NOT modify any git repo or post anything to GitHub. Only read public GitHub APIs/files and write the two report files above.
