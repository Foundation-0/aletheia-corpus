# Task: Build the Flagship Interactive Writeup Subpage on `Foundation-0/math0` GitHub Pages (`site/curvature-rigidity/`)

You are building a high-craft static technical writeup subpage for **`https://foundation-0.github.io/math0/`** (served from `Foundation-0/math0`'s `site/` directory on `main`), plus a clean featured link card on `site/index.html`.

## Step 1 — Read Required Sources First
1. Voice & editorial rules (for PR body & any UI microcopy): `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. Final edited blog post copy (preserve Raz's prose and equations faithfully — do NOT flatten into generic AI marketing copy!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/blog_writeup/BLOG_CURVATURE_RIGIDITY_FINAL.md`
3. Lean PR receipts (for exact theorem counts, SHA-256s, and GitHub links):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/SUMMARY_MATH0_PR.md`
4. Create a clean git worktree from `origin/main` (do NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/math0`'s checked-out branch!):
   ```bash
   git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 fetch origin main
   git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree add -b feat/site-curvature-rigidity-writeup /tmp/math0_site_ucr_wt origin/main
   ```
5. Read `/tmp/math0_site_ucr_wt/site/index.html`, `/tmp/math0_site_ucr_wt/site/style.css`, and `/tmp/math0_site_ucr_wt/site/js/main.js` so your subpage matches `Foundation-0/math0`'s exact visual language (dark `#07060f` obsidian theme, typography, accent palette, KaTeX 0.16.11 CDN setup, navigation patterns, and responsive grid).

## Step 2 — Design & Build `site/curvature-rigidity/`
Create `/tmp/math0_site_ucr_wt/site/curvature-rigidity/index.html` (plus scoped `article.css` and `interactive.js` in `site/curvature-rigidity/` so `site/style.css` stays clean and minimal):

### Editorial & Mathematical Fidelity
- Include the **complete** article from `BLOG_CURVATURE_RIGIDITY_FINAL.md`, preserving every section, equation, honest scope table ("Unified Geometric Skeleton vs. Branch-Specific Flesh"), five verified unlocks, Gaussian GHZ negative result, verification ledger, and open slots.
- Sync exact verified theorem counts and links from `SUMMARY_MATH0_PR.md`:
  - Companion Lean 4 PR: `https://github.com/Foundation-0/math0/pull/191` (branch `feat/universal-curvature-rigidity-wave`, 5 Lean 4.36.0 modules, **177 compiled theorems**, `0 sorry`, `0 warnings`, `[propext, Classical.choice, Quot.sound]`, pinned to `lsernau/abc-lean` commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`):
    * `UniversalCurvatureRigidity.lean` (50 theorems)
    * `AbcSharp70.lean` (88 theorems)
    * `Erdos977OrderClass.lean` (12 theorems)
    * `ManyTermsUnlocks.lean` (7 theorems / 14 declarations)
    * `BrownianGramDirichlet.lean` (20 theorems)
  - Link each module cleanly to `https://github.com/Foundation-0/math0/blob/feat/universal-curvature-rigidity-wave/studies/abc-curvature-rigidity/lean/<File>.lean` (and link the PR `#191` prominently).

### Craft, Interactive Visuals & Zero-Overflow Engineering
1. **Flagship Hero + Interactive Distance-Law Explorer (`interactive.js`):**
   - Display the **Universal Curvature-Rigidity Law** prominently in KaTeX:
     $$0 \le d(\zeta_b,\; \zeta_c \mathbin{\dot+} t\mathcal{I}(Z))^2 \;=\; \|b - c\|_{\mathrm{Haar}}^2 - 2t\big(M(b) - M(c)\big) + t^2 H(Z)$$
   - Include a crisp, genuinely mathematical interactive widget right below the hero equation: an SVG plot of the quadratic energy $E(t) = \|b-c\|_{\mathrm{Haar}}^2 - 2t\,\Delta M + t^2 H(Z)$ with interactive sliders for $t$, $\Delta M / \|b-c\|$, and $H(Z)$, highlighting the unique minimizer $t^* = \Delta M / H(Z)$, the remaining transverse energy $\|b-c\|_{\mathrm{Haar}}^2 - (\Delta M)^2/H(Z)$ (which gives the tightened adelic height bound!), AND a toggle showing the **tripod curved-cone failure** ($\mathbf{1}^\top G_{\mathrm{tripod}} \mathbf{1} = -3 < 0$) when `HasFullNorm` is removed!
2. **Interactive 4-Act Spine & Erasure-Boundary Diagram (Responsive SVG):**
   - Visualise `Seed` (Strassen duality + `+1/4 mod 1` + Pratt Shellsort) $\longrightarrow$ **Erasure Boundary (`Model/Geodesic/Main.lean:3,135` — 0 downstream hits)** $\longrightarrow$ `Model` ($\mathrm{CAT}(0)$ cone) $\longrightarrow$ `Lift` (488 shared modules + `HasFullNorm` + Universal Curvature-Rigidity Law) $\longrightarrow$ Arithmetic Branches (`Zeta/RH`, `Vojta/abc`, `Mordell`, `Artin`).
   - Clicking any node reveals its exact Lean anchor files, what it contributes, and what vanishes across the boundary.
3. **Typography, Reading Comfort & Bulletproof Overflow Guards:**
   - Desktop: crisp sticky Table of Contents rail + 72ch optimal reading measure + smooth scroll spy + subtle provenance pills (`Verified Lean 4`, `Exact Analysis`, `Verified Obstruction`).
   - **ZERO horizontal overflow at 375px mobile, 768px tablet, and 1440px desktop:** wrap every display math block (`.katex-display`) and wide table in horizontally scrollable containers (`overflow-x: auto; max-width: 100%`), wrap long code identifiers/titles cleanly (`overflow-wrap: anywhere`), and test that KaTeX auto-render loads cleanly (`katex@0.16.11` + `auto-render.min.js` matching `site/index.html`!).
4. **Update `site/index.html`:**
   - Add a clean, well-integrated link/featured writeup entry on `site/index.html` pointing to `./curvature-rigidity/` (with clear title, 1-sentence summary of the Universal Curvature-Rigidity Law & 177 verified Lean 4 theorems, and matching card styling — do NOT break or rearrange existing `site/index.html` content!).

## Step 3 — Verification, Hygiene Audit & Open PR on `Foundation-0/math0`
1. **Zero-leak grep gate** across all new/modified files in `/tmp/math0_site_ucr_wt/site/`:
   - Confirm **0 occurrences** of `/home/`, `LPI-`, `SOP-`, `EXP-`, `AUDIT-`, `CS-`, `KG-`, `Strike `, `Astra`, `Mistral`, `Claude`, `Aletheia`, `scratch/`, `expedition/`.
2. **Static validation:**
   - Validate JavaScript syntax (`node --check site/curvature-rigidity/interactive.js` if `node` is installed, or Python check), validate HTML structure & all relative paths (`../style.css`, `./article.css`, `./interactive.js`, `./curvature-rigidity/`), and verify balanced `$` / `$$` KaTeX delimiters across the entire HTML document.
3. **Commit, push, open PR on `Foundation-0/math0`:**
   - Commit on branch `feat/site-curvature-rigidity-writeup`, push to `origin`, and open a clean `apros`-voiced PR against `Foundation-0/math0:main` (referencing `#191` and `#54`).
   - Remove the temporary worktree cleanly: `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove /tmp/math0_site_ucr_wt`.

## Output Summary
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/blog_writeup/SUMMARY_SITE_PR.md` (**strictly `<=25 lines`**): PR URL & number, commit SHA, live target URL (`https://foundation-0.github.io/math0/curvature-rigidity/`), files created/modified, interactive components built, and zero-leak + KaTeX/JS verification receipts.
