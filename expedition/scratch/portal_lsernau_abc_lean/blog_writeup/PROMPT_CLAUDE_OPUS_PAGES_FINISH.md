# Task (Finish): Complete `interactive.js`, Update `site/index.html`, Verify & Open `Foundation-0/math0` PR

Your previous run ALREADY created the worktree `/tmp/math0_site_ucr_wt` (branch `feat/site-curvature-rigidity-writeup` from `origin/main`) and wrote BOTH:
- `/tmp/math0_site_ucr_wt/site/curvature-rigidity/index.html` (49 KB — inspect the end of the file first to confirm it is complete & closed cleanly with `</html>`, or finish any truncated tail if needed!)
- `/tmp/math0_site_ucr_wt/site/curvature-rigidity/article.css` (21 KB — inspect end of file to confirm clean closure!)

Do NOT rewrite `index.html` or `article.css` from scratch! Just inspect & complete what remains:

1. **Confirm `index.html` & `article.css` completeness:**
   - Verify `index.html` ends cleanly with `</html>` and includes all sections from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/blog_writeup/BLOG_CURVATURE_RIGIDITY_FINAL.md` + exact links to `https://github.com/Foundation-0/math0/pull/191` and the 5 Lean modules (`UniversalCurvatureRigidity.lean`, `AbcSharp70.lean`, `Erdos977OrderClass.lean`, `ManyTermsUnlocks.lean`, `BrownianGramDirichlet.lean`). Fix any truncated tail or broken tag if present.
2. **Write `/tmp/math0_site_ucr_wt/site/curvature-rigidity/interactive.js`:**
   - Match EVERY DOM ID, data attribute, slider, toggle, SVG target, and scroll-spy TOC hook referenced in `site/curvature-rigidity/index.html`!
   - Ensure the interactive distance-law parabola widget ($E(t) = \|b-c\|_{\mathrm{Haar}}^2 - 2t\,\Delta M + t^2 H(Z)$, minimizer $t^* = \Delta M/H(Z)$, transverse energy, and tripod curved-cone failure toggle $-3 < 0$), the clickable 4-Act Spine / Erasure-Boundary inspector (`Model/Geodesic/Main.lean:3,135`), and scroll-spy TOC all work cleanly with zero runtime errors.
3. **Update `/tmp/math0_site_ucr_wt/site/index.html`:**
   - Add a crisp, well-integrated featured writeup link/card pointing to `./curvature-rigidity/` matching `site/index.html`'s existing aesthetic and layout without disturbing existing sections.
4. **Verify Everything Cleanly:**
   - Run `node --check /tmp/math0_site_ucr_wt/site/curvature-rigidity/interactive.js` (or `python3` check if `node` unavailable).
   - Verify balanced `$` / `$$` KaTeX delimiters and clean HTML structure in `site/curvature-rigidity/index.html` (including `overflow-x: auto` on `.katex-display` and wide tables so mobile 375px has zero horizontal clipping!).
   - Run zero-leak grep across all added/modified files in `/tmp/math0_site_ucr_wt/site/` confirming **0 hits** for `/home/|LPI-|SOP-|EXP-|AUDIT-|CS-|KG-|Strike |Astra|Mistral|Claude|Aletheia|scratch/|expedition/`.
5. **Commit, Push, Open PR on `Foundation-0/math0` & Clean Up Worktree:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly for clean `apros` PR prose.
   - Commit on `feat/site-curvature-rigidity-writeup`, push to `origin`, open PR against `Foundation-0/math0:main` (`gh pr create -R Foundation-0/math0 --base main --head feat/site-curvature-rigidity-writeup ...`, referencing `#191` and `#54`).
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove /tmp/math0_site_ucr_wt`.
6. **Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/blog_writeup/SUMMARY_SITE_PR.md` (`<=25 lines`):**
   - PR URL & number, commit SHA, target live URL (`https://foundation-0.github.io/math0/curvature-rigidity/`), files added/modified, interactive components verified, JS/KaTeX/zero-leak audit receipts.
