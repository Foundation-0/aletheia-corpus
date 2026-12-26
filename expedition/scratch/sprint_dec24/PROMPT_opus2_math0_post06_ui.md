# Task: `Foundation-0/math0` Interactive Blog Post 06 — "From Al-Ṭūsī's Scroll to Woodbury–Schur, Incentre Cones, and the Clebsch 1/32 Cut"

**Scope:** Pure mathematics exposition, history of mathematics, and bespoke inline interactive HTML/SVG/Canvas UI (`--scope ui`). Do NOT touch any GPU or non-math code.

## Mandatory Pre-Read
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
2. Inspect the live structure of `Foundation-0/math0` PR #326's blog system (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt` or clone `Foundation-0/math0` and inspect `content/blog-eim1-mathematical-patterns` / `main` to see the exact `:::figure` inline diagram format, `scripts/build_blog.py`, `site/js/heroes.js`, `scripts/test_heroes.js`, `scripts/test_build_blog.py`).
3. Check the verified primary mathematical sources in our repos/studies so EVERY SINGLE FORMULA, THEOREM NAME, AND NUMBER IS 100% VERIFIED FROM PRIMARY SOURCES (zero hallucinated numbers, zero internal tracking IDs like `LPI-*`, `Track S*`, `KG-*`, `SOP-*`, `CS-*`, `#8xxx`, zero `/home/<user>` paths!):
   - Search `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/incentre-lattices`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/quotient-lp-bounds`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/continuum`, and `Foundation-0/bayt-al-hikma` (or local `repos/` / `cartography/` files — read ONLY real primary Lean/Python/report files!) for exact verified theorems & numbers on:
     1. **Al-Ṭūsī's couple & spherical/harmonic double-circle construction** (primary historical source in our `bayt-al-hikma` / `incentre-lattices` / `math0` studies),
     2. **Incentre lattices & `LiftedConeDefect` + Universal ALL-$\omega \ge 3$ + Clebsch `1/32` Cut** (exact formulas, Lean 4 theorem names & counts, exact fractions!),
     3. **Arbitrary-dimension Woodbury–Schur determinant product rule (`SchurEig`) & Schur-complement inertia** ($\mathrm{In}(M) = \mathrm{In}(A) + \mathrm{In}(D - B^* A^{-1} B)$, $\det(I + \lambda S)$, Faddeev–LeVerrier $u^\top B_m(S) u$, exact two-sensor closed forms, exact rational certificates),
     4. **Quotient-LP bounds & simplex invariance** (why the same algebraic quotient-and-Schur structure keeps recurring across discrete geometry, lattice cones, and optimization — the genuine mathematical "why" connecting these four domains without label smuggling!).

## Deliverables (Build cleanly in a dedicated worktree `/tmp/math0_post06_wt`)
1. **Branch Strategy:** Branch cleanly off `content/blog-eim1-mathematical-patterns` (if PR #326 is still open) OR off `main` — inspect `git branch -a` and `gh pr view 326 -R Foundation-0/math0 --json state,headRefName` first! If PR #326 is still open, branch off `main` ONLY if Post 06 cleanly uses the inline `:::figure` framework, OR branch off `content/blog-eim1-mathematical-patterns` into `content/blog-06-tusi-schur-clebsch-unity` and clearly document the base PR in the PR body (so there are zero merge conflicts!).
2. **Write Post 06 (`site/blog/06-...md` or exact path matching `build_blog.py` conventions) + update `INDEX.md`:**
   - Written in Raz's crisp, dense, honest, jargon-free-first-principles prose (`apros` skill: **MUST pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` with `exit 0`, `0` errors, `0` warnings!**).
   - Explain the deep mathematical thread linking **Al-Ṭūsī's rolling-circle scroll -> Incentre Cones & `LiftedConeDefect` -> the Clebsch `1/32` Cut -> Arbitrary-Dimension Woodbury–Schur (`SchurEig`) -> Quotient-LP Bounds**, explicitly distinguishing what is formally proved in Lean 4 / exact $\mathbb{Q}$ from what remains open!
3. **Build 5–6 Bespoke Inline Interactive `:::figure` Diagrams in `site/js/heroes.js` (placed inline exactly where each concept is explained, matching PR #326's style!):**
   - E.g.: `tusi-coupler` (interactive rolling circle generating exact rectilinear harmonic motion + phase slider), `incentre-cone-defect` (interactive lifted cone defect & $\omega \ge 3$ simplex explorer), `clebsch-cut` (interactive `1/32` cut geometry & exact rational fractions), `woodbury-schur` (interactive Schur complement elimination & eigenvalue/inertia preservation), `quotient-lp-bridge` (interactive quotient collapse from high-dimensional constraints to low-dimensional simplex!).
   - All figures must support touch + mouse + keyboard, pause cleanly via `IntersectionObserver`, pass `node scripts/test_heroes.js`, `test_build_blog.py`, and `build_blog.py` (`0` warnings!).
   - Verify rendered desktop + mobile layout if headless browser / node DOM check is available (recreate a temp venv in `/tmp/math0_post06_venv` if needed, then clean up `/tmp/math0_post06_venv` before finishing).
4. **Push & Open Clean PR on `Foundation-0/math0`:**
   - Zero `[REDACTED_SECRET:unix_home_path]` paths, zero internal IDs, zero secrets, `verify_apros_gate.py --dupes` `exit 0` on both the post AND PR body, ending PR body with `> Automated posting by agentic team with human oversight.`.
   - Clean up `/tmp/math0_post06_wt` after verifying the live PR head matches local commit!

## Receipt
Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_MATH0_POST06_RECEIPT.md` with exact PR URL, commit SHA, every verified theorem/citation source path, figure names, test counts (`build_blog.py`, `test_build_blog.py`, `test_heroes.js`), and `verify_apros_gate.py` result.
