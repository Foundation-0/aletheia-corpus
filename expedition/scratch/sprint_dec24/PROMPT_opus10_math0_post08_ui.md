# Task: Author & Ship `Foundation-0/math0` Interactive Blog Post 08 (Inline Figures + Headless Chromium + `apros` Verified)

## Objective
Create **Blog Post 08** for `Foundation-0/math0` as a new PR stacked cleanly on PR #331 (`content/blog-07-spherical-contraction-dihedral-blocks-resonant-selectivity`), with **5 brand-new inline interactive figures** placed directly inside the narrative sections where each theorem is explained (never grouped in a single top carousel), verified in headless Chromium (`1280 px` desktop and `390 px` mobile/touch), and passing `verify_apros_gate.py --dupes` with zero errors.

## Ground-Truth Primary Sources on Disk (Read Directly & Verify Every Number Independently)
1. Study A (Arbitrary-dimension weighted Cauchy–Binet, Faddeev–LeVerrier, Matrix Determinant Lemma & Chirality Reflection Blindness):
   - Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_CAUCHY_BINET_FADDEEV_RECEIPT.md`
   - Lean 4 + Python source tree: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_cauchy_binet_faddeev_lean/`
   - Live PR #330 on `Foundation-0/math0` (`feat/study-cauchy-binet-faddeev-pushforward`)
2. Study B (Complex Householder–WY Block Accumulation, $u_1 = 0$ Boundary Failure & Real-Multiplier Period Obstruction):
   - Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_HOUSEHOLDER_WY_ESCAPEMENT_RECEIPT.md`
   - Lean 4 + Python source tree: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_householder_wy_escapement_lean/`
3. Existing blog architecture & style reference (read directly from a fresh isolated git worktree/clone of `Foundation-0/math0` based on PR #331 `content/blog-07-spherical-contraction-dihedral-blocks-resonant-selectivity`):
   - `content/blog/06-*.md`, `content/blog/07-*.md`, `content/blog/INDEX.md`
   - `scripts/build_blog.py`, `scripts/test_build_blog.py`, `scripts/test_heroes.js`
   - `site/js/heroes/` (match the exact hero module registry, canvas/SVG rendering idioms, theme tokens, and touch/pointer accessibility conventions used in Post 06 and Post 07!)
4. External prose discipline (`apros` skill):
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` before drafting prose.
   - Verify every prose file (`08-*.md`, `INDEX.md`, PR title, PR body) with `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes <file>`.

## Mathematical Narrative & 5 Inline Interactive Figures
Title & slug: `08-pushforward-moments-chirality-blindness-and-block-reflections.md` (status: `draft`).
Follow the first-principles, jargon-free mathematical storytelling standard of Posts 06 and 07 — verify EVERY single number, algebraic condition, and edge case directly against the Lean 4 theorems and exact Python oracles (explicitly log any subtle precision boundaries in the receipt just like Post 07 did!):

1. **Inline Figure 1 (`cauchy-binet-pushforward`):** Weighted Cauchy–Binet Gram pushforward: how a sum over $\binom{N}{p}$ subsets $\frac{1}{p!}\sum w_{i_1}\cdots w_{i_p}\det G_{i_1\dots i_p}$ collapses identically to $e_p(S) = [\lambda^p]\det(I_d + \lambda S)$ where $S = \sum_{j=1}^N w_j u_j u_j^\top$ ($O(N^p) \to O(N d^2)$). Interactive point/weight editor showing exact brute-force subset sum vs $d \times d$ matrix characteristic coefficient matching to exact arithmetic.
2. **Inline Figure 2 (`faddeev-leverrier-resolvent`):** Arbitrary-dimension Faddeev–LeVerrier adjugate recursion $B_m(S)$ and resolvent identity $\det(I_d + \lambda S) u^\top (I_d + \lambda S)^{-1} u = \sum_{m=0}^{d-1} \lambda^m u^\top B_m(S) u$, plus the commutative-ring rank-1 determinant lemma $\det(A + u v^\top) = \det(A) + v^\top \mathrm{adj}(A) u$ and bordered-Gram sum `quadratic_eq_bordered_gram_sum`. Interactive dimension $d \in \{2,3,4,5\}$ and $\lambda$ slider comparing direct matrix inversion vs polynomial recurrence.
3. **Inline Figure 3 (`chirality-reflection-blindness`):** The exact sign-flip theorem & its subtle trap (`moment_two_sided_blind`): under an improper orthogonal reflection $Q \in O(d) \setminus SO(d)$ ($\det Q = -1$), a two-sided equivariant moment matrix $M_{\text{two-sided}}(X) = \frac{1}{N} \hat U(X)^\top F(X)$ transforms as $Q^\top M Q$, leaving $\det M$ completely blind to mirror chirality! Detecting chirality ($\det M(X Q^\top) = \det(Q) \det M(X)$) strictly requires **one invariant factor and one equivariant factor**. Interactive 2D/3D chiral point cloud with mirror-flip toggle showing two-sided determinant frozen while one-sided determinant flips sign cleanly.
4. **Inline Figure 4 (`householder-wy-block`):** Complex Householder–WY block accumulation $H_1 \cdots H_r = I - U T U^*$ ($H_k = I - \tau_k u_k u_k^*$), illustrating both ordering conventions (upper-triangular $T$ for $H_1 \cdots H_r$ vs lower-triangular $T$ for $H_r \cdots H_1$), exact unitarity error, and the exact $u_1 = 0$ boundary obstruction where the standard $T + T^* = T^*(U^* U)T$ identity fails unless zero reflectors are excluded. Interactive reflector chain builder (`r = 1..5`, complex phase sliders, zero-vector toggle).
5. **Inline Figure 5 (`real-multiplier-obstruction`):** Why period $P = 2$ oscillations can be driven by a single real scalar multiplier $\lambda \in \mathbb{R}$, whereas every period $P \ge 3$ strictly requires complex phase (or a 2D rotation block) — `real_multiplier_obstruction` from the verified Lean study — plus interactive phase-plane & unit-circle resonance explorer showing the exact boundary between real sign-flip dynamics and complex phase rotation.

## Strict Hygiene & Verification Gates
1. **Work in an isolated fresh clone/worktree** under `/tmp/opus10_math0_cwd/math0_repo` (never touch existing clones in `$HOME/Projects/`). Branch `content/blog-08-pushforward-moments-chirality-wy` created from `origin/content/blog-07-spherical-contraction-dihedral-blocks-resonant-selectivity` (PR #331 head `c9d581b4b199b8ace0754e6b99c3c0ab18de908a`).
2. **Zero forbidden leaks in added/modified files & PR text:** ZERO `/home/<user>` paths, ZERO internal tracking IDs, ZERO model/vendor/CLI names, ZERO em dashes (`—`). British spelling & clean Raz voice per `apros` skill. End the PR body with `> Automated posting by agentic team with human oversight.`.
3. **Run full build & test suite:**
   - `python3 -I -B scripts/build_blog.py` (0 warnings)
   - `python3 -I -B -m unittest scripts/test_build_blog.py` (all tests pass, add coverage for Post 08)
   - `node scripts/test_heroes.js` (all 39 figures pass, add thorough tests for all 5 new figures)
   - Headless Chromium visual & DOM/console check at BOTH `1280x900` (desktop) and `390x844` (mobile/touch): zero console errors, zero uncaught exceptions, zero horizontal overflow, all 5 inline figures rendered with non-zero bounding boxes and interactive controls verified.
   - `verify_apros_gate.py --dupes` `exit 0` on the post, PR title, and PR body.
4. **Push branch & open PR** on `Foundation-0/math0` with base `content/blog-07-spherical-contraction-dihedral-blocks-resonant-selectivity`, and verify live PR head matches local commit SHA.

## Deliverable
Write a crisp receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_MATH0_POST08_RECEIPT.md` listing:
- Live PR URL, base branch, head branch, commit SHA
- Exact files & 5 figure names added
- Any mathematical subtleties or brief refinements verified from the Lean/Python ground truth
- Exact test counts (`build_blog.py`, `test_build_blog.py`, `test_heroes.js`, `verify_apros_gate.py`, headless Chromium `1280px` & `390px` checks, leak scan = `0`).
