# W15-B · Full Excavation, Exact-$\mathbb{Q}$ Brent Verifier & Math×ML Interposition: `aviv-stack/matmul-explicit-schemes` + `jacobbudnitz.com/mathematics/` (`codex/gpt-6.1-terra`)

## Mission (`LPI-216` — `SOP-9` / `SOP-10` / `SOP-16` / `SOP-18` / `SOP-19` / `SOP-25 × SOP-27`)
Excavate BOTH portals thoroughly (READ-ONLY against GitHub/web; ZERO CAPTCHA bypasses; ZERO title-memory — read actual schemes, code, papers, branches, PRs, and outbound links!):
1. **`https://github.com/aviv-stack/matmul-explicit-schemes`**
   - Full `SOP-9` (ALL non-`main` branches, ALL open & recently merged PRs, issues, commits) + `SOP-10` (ALL public repos of `aviv-stack`!).
   - **Independent Zero-Shared-Code Exact-$\mathbb{Q}$ / $\mathbb{Z}$ / $\mathbb{F}_q$ Brent-Equation Verification (`Law 3`):**
     - Inspect the actual scheme files in `aviv-stack/matmul-explicit-schemes` (format, matrix dimensions $\langle m, n, p \rangle$, rank $R$, base ring $\mathbb{Z}$, $\mathbb{Z}[1/2]$, $\mathbb{Q}$, $\mathbb{F}_2$, $\mathbb{F}_p$, additive complexity / number of additions, max coefficient magnitude / bit-width, symmetry/gauge structure!).
     - Write a **0-shared-code exact Python verifier** (`fractions.Fraction` / `int`, `0` bare `assert`s, saved in `scratch/lpi206_ml_campaign/w15b_portals/verify_matmul_schemes.py`) that independently checks the exact **Brent equations** $\sum_{r=1}^{R} u_{i,j,r} v_{k,l,r} w_{a,b,r} = \delta_{j,k}\delta_{i,a}\delta_{l,b}$ (or exact bilinear tensor equality $\sum_r (U_r \cdot A)(V_r \cdot B) W_r = A B$) across the schemes in the repo!
   - **Direct Math × ML Convergence Audit (`Law 5`, `Stage A→B`):**
     - **Math side:** Compare against our prior **Strassen duality / `PQ-07` Catalytic Strassen Converse / matrix-multiplication transfer obstruction** (`Foundation-0/math0`, `aletheia-corpus`) and known SOTA rank tables (Fawzi et al. AlphaTensor, Smirnov, Sedoglavic, Kauers–Moosbauer, Novikov et al. AlphaEvolve $\langle 4,4,4\rangle$ rank 48 over $\mathbb{C}$ / 49 over $\mathbb{Z}$)! Check novelty honestly (`N0`/`N1`/`N2`)!
     - **ML / Inference side (`SiliQuant` / `SiliKernels` / `lxe`):** Evaluate **numerical stability & quantization compatibility** of the best explicit schemes! Specifically compute:
       - Coefficient ring & **dyadic denominators** (powers of 2 = exact bit-shifts in FP16/BF16/INT8/INT4!),
       - **Stability growth factor / Frobenius-operator norm** $\sum_{r=1}^R \|U_r\|_F \|V_r\|_F \|W_r\|_F$ (and Bini–Lotti / Ballard–Demmel–Holtz–Schwartz stability constant) vs standard schoolbook & Strassen!
       - **Quantized-weight bilinear error:** Could any dyadic / low-coefficient scheme plug cleanly into `SiliKernels` / `lxe/inference-optimization` (or does stability/additive overhead kill practical ML transfer — check honestly via `T1`–`T4`!)?
2. **`https://jacobbudnitz.com/mathematics/`**
   - Fetch public HTML + follow outbound depth-1/2 links (`SOP-18`: linked papers, arXiv/PDFs, GitHub repos, expository notes, code — ZERO CAPTCHA bypass!).
   - Extract the bare mathematical operators (`Stage A→B`) from every paper/note/project on the page and check BOTH `SOP-19` 7-pillar interposition AND any concrete exact-operator bridge to our math (`math0`, `continuum`, `bayt-al-hikma`) or ML (`SiliQuant`, `transverse-interp`, `modded-nanogpt`) work!

## Turn-0 Interposition (`SOP-19`)
Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "LPI-216 Matmul-Explicit-Schemes + Jacob-Budnitz" --text "<domain-stripped bare operators>" --json` (NO `--rag-db` flag!) and save to `scratch/lpi206_ml_campaign/SOP19_W15B_MATMUL_BUDNITZ_INTERPOSE.json`.

## Hard Constraints
- **STRICTLY READ-ONLY against GitHub** (ZERO pushes, PRs, issues, or comments).
- **ZERO CAPTCHA bypasses**; **ZERO bare `assert`s** in verification scripts (`3× R4` `-I -B`, `-I -O -B`, `-I -B -W error` on `verify_matmul_schemes.py`!).
- Save local inspection artifacts under `scratch/lpi206_ml_campaign/w15b_portals/`.

## Deliverables
1. `scratch/lpi206_ml_campaign/w15b_portals/verify_matmul_schemes.py` (`0` bare `assert`s, `3× R4` verified!)
2. `scratch/lpi206_ml_campaign/SOP19_W15B_MATMUL_BUDNITZ_INTERPOSE.json`
3. `scratch/lpi206_ml_campaign/REPORT_W15B_MATMUL_BUDNITZ_PORTALS.md` — full `SOP-9`/`SOP-10`/`SOP-18` inventory for BOTH portals, exact-$\mathbb{Q}$ Brent verification table (`N/N` PASS/FAIL), coefficient/dyadic/stability analysis for ML inference transfer, full `jacobbudnitz.com/mathematics/` excavation, `SOP-19` hits, `T1`–`T4` certificate ledger, and ranked falsifiable next strikes!
4. `scratch/lpi206_ml_campaign/RECEIPT_W15B_MATMUL_BUDNITZ.md` (`<=22` lines): exact repo/PR/branch/author-graph counts, Brent verifier exact PASS/FAIL totals + standout schemes (dimensions, rank, ring, stability factor), Budnitz portal summary, `SOP-19` pillar hits, and top Math + ML convergences / strikes.
