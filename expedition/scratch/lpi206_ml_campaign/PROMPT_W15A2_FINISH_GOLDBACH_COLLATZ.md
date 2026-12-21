# W15-A2 · Finish Adversarial Audit & Math×ML Interposition: Goldbach Triple-Portal + `pml777/collatz-cycle-bound` (`codex/gpt-6.1-terra`)

## Context — Almost Everything Is Already Downloaded Locally!
`W15-A` (`subq-savant-1.4-free`) ALREADY harvested `888 KB` of data into:
- `scratch/lpi206_ml_campaign/w15a_goldbach_collatz_savant.log`
- `scratch/lpi206_ml_campaign/w15a_portals/` (`goldbach_org_repos.json`, `goldbach_open_prs.json`, `goldbach_open_prs.tsv`, `goldbach_frontend_papers.json`, `branch_counts.txt`, `branches/`, `goldbach_tech_index.html`, `goldbach_site.js`, `pml777_repos_p1.json`, `pml777_user.json`, `repos/`, `shortgrh.html`, etc.)

**Reuse 100% of those local files first!** Only fetch `https://zenodo.org/api/records/25445161` (and any openly downloadable public PDF/metadata if not already saved locally; ZERO CAPTCHA bypasses; DO NOT write large files to `/tmp` — keep everything inside `scratch/lpi206_ml_campaign/w15a_portals/`!).

## Mission (Finish cleanly in <=7 minutes!)
1. **Complete `SOP-9`/`SOP-10`/`SOP-18` Inventory:**
   - Exact count of public repos in `github.com/Goldbach-Proofs`, ALL branches (`branch_counts.txt` / `branches/`), ALL open PRs (`goldbach_open_prs.json`), ALL papers listed on `goldbach.tech` (`goldbach_frontend_papers.json`), Zenodo record `25445161` metadata + files, and `pml777/collatz-cycle-bound` + ALL public repos of `pml777` (`pml777_repos_p1.json`).
2. **Maximum-Rigor Adversarial Audit (`Laws 2–4`, `SOP-25 × SOP-27`):**
   - **Goldbach-Proofs / `goldbach.tech` / Zenodo `25445161`:**
     - Inspect ALL Lean 4 files in `w15a_portals/repos/` (e.g. `src/New/Spanning/Frames/RealShells.lean`, `Gauge`, etc.!) with a fast Python scanner for EVERY `sorry`, `admit`, `axiom `, `opaque `, `native_decide`, `classical`, `theorem`/`def` statement of the main Goldbach claim(s), AND check whether the main theorem statement actually matches classical binary/ternary Goldbach or carries hidden/extra hypotheses (vacuity / conditional on GRH / circular definitions / assumed analytic lemmas!).
     - Inspect the mathematical operators stripped of labels (`Stage A→B`): spanning frames, real shells, `Gauge`, circle-method major/minor arcs, short-interval GRH, Hardy–Littlewood weights, etc.
     - Note what IS formally proved (zero `sorry`/`axiom`) vs where any `axiom`, `sorry`, hidden hypothesis, or unverified claim lives! (Do NOT run slow `lake build` from scratch if Mathlib cache is absent; do exact source/AST audit and label clearly as `uncompiled_source` per Law 4!)
   - **`pml777/collatz-cycle-bound`:**
     - Inspect ALL Lean / Python / PDF / Markdown files in `w15a_portals/repos/` for `pml777/collatz-cycle-bound`.
     - Verify the exact claimed cycle bound (e.g., cycle length / odd-element count $k$, minimum element $m$, Baker/Matveev/Laurent/continued-fraction constants, $2$-adic valuation / parity vector inequalities) with a tiny independent exact-$\mathbb{Q}$ / `int` Python check where numerical/algebraic inequalities are asserted (`0` bare `assert`s!), compare honestly against literature prior art (Eliahou 1993, Simons–de Weger 2005, Hercher 2023/2024 $k \le 91$, Barina $2^{71}$), and flag any `sorry`/`axiom`/gap/circularity!
3. **Turn-0 / Observed-Operator Interposition (`SOP-19` + `SOP-16`) across ALL 7 Pillars (Math × ML!):**
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "LPI-216 Goldbach-Proofs + Collatz-Cycle-Bound" --text "<domain-stripped bare operators observed in both repos>" --json` (NO `--rag-db` flag!) and save to `scratch/lpi206_ml_campaign/SOP19_W15A_GOLDBACH_COLLATZ_INTERPOSE.json`.
   - Test concrete exact-operator bridges (and explicitly reject vocabulary smuggling per Law 5!) to:
     - **Previous Math (`math0` / `abc-lean` / `DAZE` / `continuum` / `bayt-al-hikma`):** e.g., `Gauge` / spanning frames / Haar-archimedean / short-interval GRH / $2$-adic vs $3$-adic valuation & Baker bounds vs `abc-lean` digit filtrations & Belyi-Syzygy!
     - **Active ML (`SiliQuant` / Dyadic Cathedral / `transverse-interp` / `modded-nanogpt`):** e.g., frame/shell gauge operators, spectral/Fourier phase bounds, $2$-adic/dyadic quantization lattices — certify `0` transfer honestly if only metaphorical!
4. **Strict `T1`–`T4` False-Bedrock Certificate Ledger (`SOP-27`):**
   - Tag every core claim of Goldbach-Proofs, Zenodo `25445161`, and `pml777/collatz-cycle-bound` honestly as `CERTIFIED_BEDROCK`, `FALSE_BEDROCK_SUSPECT`, or `OPEN_BOUNDARY`.

## Hard Constraints
- **STRICTLY READ-ONLY against GitHub** (ZERO pushes, PRs, issues, or comments).
- **ZERO CAPTCHA bypasses**; **ZERO large files in `/tmp`**.

## Deliverables
1. `scratch/lpi206_ml_campaign/SOP19_W15A_GOLDBACH_COLLATZ_INTERPOSE.json`
2. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W15A_GOLDBACH_AND_COLLATZ.md` (also symlink or copy compact mirror if needed, AND write `REPORT_W15A_GOLDBACH_COLLATZ_PORTALS.md` — wait: write **`REPORT_W15A_GOLDBACH_COLLATZ_PORTALS.md`** with full `T1`–`T4` certificate ledger AND a companion `SOP27_WHY_PEEL_W15A_GOLDBACH_AND_COLLATZ.md` so the SOP-27 trigger is cleanly satisfied!).
3. `scratch/lpi206_ml_campaign/RECEIPT_W15A_GOLDBACH_COLLATZ.md` (`<=24` lines): exact repo/branch/PR/Zenodo counts, Lean `sorry`/`axiom`/statement verdict for Goldbach-Proofs, exact Collatz bound + prior-art novelty (`N0`/`N1`/`N2`) + verification verdict, `SOP-19` pillar hits, and top Math & ML operator convergences / strikes.
