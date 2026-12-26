ALETHEIA-SCOPE: ui

# W18-P5B — `Moissanite-Labs/interp` GitHub Pages Site Rebuild (`claude-opus-5-5 --effort high`)

## Strict Scope Boundary (`H4` Clean — Pure Frontend Web UI/UX Only!)
You are performing a **100% pure frontend web engineering / GitHub Pages HTML/CSS/JS rebuild** on **`Moissanite-Labs/interp`**.
- **DO NOT** alter, invent, or edit any ML claims, experimental numbers, equations, or scientific text from the finalized paper! Consume ONLY the finalized static manuscript files, verified `paper.pdf`, `cover.jpg`, and verified `figures/fig_01..04.svg` verbatim!
- **MANDATORY `apros` Skill (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY UI headlines, landing-page blurbs, card summaries, or PR body so all public copy matches Raz's direct, hype-free voice!

## Exact User Specification (`LPI-220` + `LPI-222`)
1. **Checkout fresh `Moissanite-Labs/interp` (`origin/main`)** into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18p5_interp_site` (NEVER `/tmp`!). Create branch `site/value-brake-headline-paper`.
   - Inspect the existing `docs/index.html`, `docs/paper/index.html`, `docs/paper/sleep-consolidation-resolvent.pdf`, `scripts/paper_page_template.html`, `scripts/build_paper_site.py`, `README.md`, `.github/workflows/pages.yml`, and `tests/test_repo_hygiene.py` first so you preserve the existing visual craft, editorial palette, typography, OpenGraph metadata, and CI/hygiene tests!
2. **Headline Paper Assets (Consume Verbatim From Finalized Stage 4 Output):**
   - Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper/`
     - Final PDF (`17 pages`, `750,693 B`, SHA-256 `32e029075909...`): `paper.pdf`
     - Cover image (`720px`): `cover.jpg`
     - Vector figures (`3× R4` verified): `figures/fig_01.svg`, `figures/fig_02.svg`, `figures/fig_03.svg`, `figures/fig_04.svg`
     - Final manuscript sources: `paper.tex`, `references.bib`, `paper.md`, `paper_print.html`, `generate_figures.py`
   - **Live AlphaXiv URL for the new headline paper:** `https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25` (VERIFIED LIVE AlphaXiv-native published slug — matches our first paper's AlphaXiv-native slug `https://www.alphaxiv.org/abs/2612.sleep-consolidation-woodbury-tikhonov-filtering`! Do NOT alter or treat it as a placeholder.)
   - **Exact Title:** `When a Value Brake Fails to Predict Bit Allocation in Qwen2.5`
   - **Exact Author:** `Ahraz Arifuddin` · `Moissanite Labs` · `December 2026`
3. **Required Site Structure on `Moissanite-Labs/interp` (`docs/`):**
   - **A. Landing Page (`docs/index.html`):**
     - Switch the headline paper featured on the landing page to **"When a Value Brake Fails to Predict Bit Allocation in Qwen2.5"**.
     - **The primary headline link on the landing page goes STRAIGHT into the new paper reader** (`paper/value-brake-bit-allocation/`).
     - Provide the **exact same three action options** as the old headline paper:
       1. **Read on Site** (`paper/value-brake-bit-allocation/`)
       2. **Download PDF** (`paper/value-brake-bit-allocation/value-brake-bit-allocation-qwen25.pdf`)
       3. **Read on AlphaXiv** (`https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25`)
     - Also include a crisp, unobtrusive navigation link to **All Papers (`paper/`)** so visitors can browse both interpretability papers seamlessly.
     - Update ALL stale `transverse-interp` URLs in `docs/index.html` cleanly to `Moissanite-Labs/interp` (and `moissanite-labs.github.io/interp/`) while preserving the site's visual polish, curl-field hero/editorial palette, responsive breakpoints, and OpenGraph tags!
   - **B. Papers Index Subpage (`docs/paper/index.html` — where the old paper lived before!):**
     - Convert **`docs/paper/index.html`** into a gorgeous, clean **Interpretability Papers** subpage showcasing **BOTH** of our interpretability papers:
       1. **Paper 1 (Headline / December 2026):** *When a Value Brake Fails to Predict Bit Allocation in Qwen2.5* — cover preview (`value-brake-bit-allocation/cover.jpg`), concise factual abstract, and the 3 buttons: **Read on Site** (`value-brake-bit-allocation/`), **Download PDF** (`value-brake-bit-allocation/value-brake-bit-allocation-qwen25.pdf`), **Read on AlphaXiv** (`https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25`).
       2. **Paper 2 (Companion / Original):** *Sleep-Derived Consolidation Operators for Neural Networks: From Synaptic Homeostasis and REM Unlearning to Woodbury–Tikhonov Spectral Filtering* — cleanly moved to **`docs/paper/sleep-consolidation-resolvent/index.html`** with cover preview (`sleep-consolidation-resolvent/cover.jpg`), its original summary, and its 3 buttons: **Read on Site** (`sleep-consolidation-resolvent/`), **Download PDF** (`sleep-consolidation-resolvent/sleep-consolidation-resolvent.pdf`), and its existing **Read on AlphaXiv** link!
     - **Zero broken legacy links:** Keep `docs/paper/sleep-consolidation-resolvent.pdf` intact (or copied alongside `docs/paper/sleep-consolidation-resolvent/sleep-consolidation-resolvent.pdf`) so any existing external link directly to `.../paper/sleep-consolidation-resolvent.pdf` continues working!
   - **C. New Paper On-Site Reader (`docs/paper/value-brake-bit-allocation/index.html`):**
     - Build a top-tier, super-readable editorial on-site paper reader matching (and elevating!) the typography & layout of `scripts/paper_page_template.html` (sticky TOC sidebar, KaTeX `0.16.22` math rendering, crisp embedded `figures/fig_01..04.svg`, clean `booktabs`-style responsive tables, Theorem/Proposition/Proof callouts, complete numbered References with working jump links, and top/bottom action bar with **Download PDF**, **Read on AlphaXiv**, **All Papers (`../`)**, and **Home (`../../`)**).
     - Place `value-brake-bit-allocation-qwen25.pdf` (exact byte-identical copy of finalized `paper.pdf`!), `cover.jpg`, and `figures/fig_01..04.svg` inside `docs/paper/value-brake-bit-allocation/`.
     - Also place the clean source archive (`paper.tex`, `references.bib`, `paper.md`, `generate_figures.py`) under `papers/value-brake-bit-allocation/` (if consistent with repo layout and `test_repo_hygiene.py`!).
   - **D. Relocated Original Paper Reader (`docs/paper/sleep-consolidation-resolvent/index.html`):**
     - Preserve the original paper reader cleanly with working relative asset paths (`cover.jpg`, `sleep-consolidation-resolvent.pdf`, back links to `../` All Papers and `../../` Home)!
   - **E. Update `README.md` top headline links cleanly** (if `README.md` links to `transverse-interp` or the headline paper — update cleanly to `Moissanite-Labs/interp` and highlight the new headline paper alongside the original!).
4. **Mandatory Verification Before Commit & PR:**
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/test_repo_hygiene.py` $\to$ MUST PASS with `0` failures!
   - Check EVERY internal relative link (`href`/`src`) across `docs/index.html`, `docs/paper/index.html`, `docs/paper/value-brake-bit-allocation/index.html`, and `docs/paper/sleep-consolidation-resolvent/index.html` $\to$ `0` broken links!
   - Verify byte-identical SHA-256 of `docs/paper/value-brake-bit-allocation/value-brake-bit-allocation-qwen25.pdf` vs finalized `paper.pdf` (`32e029075909...`)!
   - Render desktop (`1440×900`) and mobile (`390×844`) headless Chromium screenshots of `docs/index.html`, `docs/paper/index.html`, and `docs/paper/value-brake-bit-allocation/index.html` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/site_previews/` and verify ZERO horizontal overflow, ZERO broken SVGs/images, and ZERO raw KaTeX/LaTeX leaks!
   - Confirm ZERO internal IDs (`W18-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`), ZERO `/home/` paths, ZERO `WEIGHTS`, ZERO bare `assert`s!
5. **Commit, Push & Open PR on `Moissanite-Labs/interp`:**
   - Author/committer: `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
   - Push `site/value-brake-headline-paper` and open a clean PR on **`Moissanite-Labs/interp`** (`gh pr create` — concise `apros` PR body with all verification receipts).

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18P5_SITE_REBUILD.md` in strictly **`<= 18 lines`**: PR URL, commit SHA, live AlphaXiv URL linked, `test_repo_hygiene.py` PASS, link-check `0` broken, PDF SHA-256 match, headless Chromium desktop/mobile visual audit summary, and preview PNG paths.
