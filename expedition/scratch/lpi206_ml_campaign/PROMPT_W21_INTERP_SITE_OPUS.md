You are rebuilding the GitHub Pages documentation website on open pull request `Moissanite-Labs/interp#37` (pure frontend HTML/CSS/JS/docs UI task — non-RL).

### Critical User Requirements (Follow Every Detail Exactly!)
1. **Homepage MUST keep the original homepage layout from `origin/main`** (inspect `origin/main` vs the current PR #37 branch carefully!).
   - If the current PR #37 branch replaced the homepage with the papers list, **REVERT that homepage change** so visitors land on the original homepage layout.
   - Replace ONLY the featured headline paper showcase element on the homepage so it showcases **Paper 3 v1** (*Every Denoiser Is a Scan Cycle: Synchronous Control, Fluid Relaminarisation and Bare-Metal Diffusion*) instead of Paper 1 or Paper 2!
   - The homepage showcase card for Paper 3 v1 must let readers **Read on site**, **Download PDF**, and visit the **Diffusion Repository** (`https://github.com/Moissanite-Labs/diffusion`), clearly tagged as **v1 preprint** (do NOT include a dead AlphaXiv link — Paper 3's AlphaXiv release is held for v2; you may display a clean muted label like `AlphaXiv v2 pending` or omit the AlphaXiv button cleanly).
2. **Papers Subpage (`papers/` or `papers.html` matching site structure):**
   - Where the old single paper page lived (or cleanly linked from homepage nav & showcase as "All Papers" / "Papers"), display ALL **3 papers** cleanly in newest-first order:
     1. **Paper 3 (v1 Preprint, Dec 2026 — Featured):** *Every Denoiser Is a Scan Cycle: Synchronous Control, Fluid Relaminarisation and Bare-Metal Diffusion*
        - Sources: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/paper3_diffusion_dssc/` (`paper.md`, `paper.pdf`, `cover.jpg`, SVGs, `ALPHAXIV_PAPER3_META.json` for exact 244-word abstract).
        - Actions: **Read on site** (dedicated on-site paper reader page!), **Download PDF**, **GitHub Repo (`Moissanite-Labs/diffusion`)**, and clear `v1 preprint` / `AlphaXiv v2 pending` status (NO broken AlphaXiv link).
     2. **Paper 2 (v3, Dec 2026 — Live on AlphaXiv):** *The Radial Blind Spot in RMSNorm Transformers: From Value Brakes to Bit Allocation*
        - Sources: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v3/` (`paper.md`, `paper.pdf`, `cover.jpg`, SVGs, metadata).
        - Actions: **Read on site** (updated to full Paper 2 v3 text, title, abstract, figures, and PDF!), **Download PDF**, and **Read on AlphaXiv** (`https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25`).
     3. **Paper 1 (Original Interpretability Paper):** Preserve the original Paper 1 completely intact (Read on site, Download PDF, AlphaXiv link — whatever `origin/main` already had!).
3. **Full On-Site Paper Readers:**
   - Ensure BOTH Paper 3 v1 and Paper 2 v3 have complete, crisp, responsive on-site reading pages matching the visual polish and architecture of Paper 1's reader (KaTeX math rendering with 0 syntax errors, crisp SVG figures copied into site assets with relative paths that work under GitHub Pages subpath `/interp/`, working TOC/anchors, Download PDF button, Back to Papers & Homepage links).
   - Ensure Paper 1's existing URL/permalink does NOT break!
4. **Strict `apros` + `clean-writing` v1.9.2 + Hygiene Gate (MANDATORY):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
   - ZERO em dashes (`—`) anywhere in modified/added HTML, Markdown, JS, JSON, PR title, or PR body! (Verify programmatically with Python across all touched text files!)
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `W19`/`W20`/`W21`), ZERO `/home/` paths, ZERO secrets, `WEIGHTS=0` (only compact PDFs/SVGs/JPGs).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on all new/edited Markdown files and PR body (`rc=0`).
5. **Local Verification Before Push:**
   - Clone `https://github.com/Moissanite-Labs/interp.git` into `[REDACTED_SECRET:unix_home_path]/Projects/interp-site-pr37` and checkout the exact head branch of PR #37 (`gh pr view 37 --repo Moissanite-Labs/interp --json headRefName,baseRefName,title,body`).
   - Run any existing repo CI checks / site link checkers (inspect `.github/workflows/*.yml`).
   - Serve the built site locally on an ephemeral port (or inspect via Python link/asset/HTML validator + Playwright/headless browser if available) to confirm:
     - Homepage loads the original homepage layout with Paper 3 v1 in the featured showcase slot.
     - Papers subpage displays all 3 papers cleanly with correct titles, abstracts, and working buttons.
     - Paper 1, Paper 2 v3, and Paper 3 v1 on-site readers load with 0 missing images/SVGs/PDFs, 0 broken relative links, and 0 console/KaTeX errors.
     - Kill any local HTTP server before exiting!
6. **Commit, Push & Update PR #37:**
   - Set git author/committer:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   - Push to the PR #37 branch on `origin` (`Moissanite-Labs/interp`) and update PR #37's title and body cleanly via `gh pr edit 37 --repo Moissanite-Labs/interp`.

### Output Report
Write a concise report (`<= 55` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_INTERP_SITE_PR37.md`
containing: PR #37 branch & new pushed commit SHA, homepage vs papers subpage verification summary, asset/link/KaTeX/em-dash check results, `verify_apros_gate.py` result, and CI status.
