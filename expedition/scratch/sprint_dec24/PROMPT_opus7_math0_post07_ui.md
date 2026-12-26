# Interactive UI & Mathematics Essay Brief: `Foundation-0/math0` Blog Post 07

You are authoring and building Blog Post 07 for the `Foundation-0/math0` interactive static site — strictly pure mathematics, dynamical systems, group representation theory, and interactive SVG/Canvas browser figures (`--scope ui`).

## Hard Guardrails
- Pure mathematics, physics, and interactive web engineering ONLY.
- Follow `$HOME/.agents/skills/apros/SKILL.md` strictly for ALL prose (`verify_apros_gate.py --dupes` MUST exit `0` with `0` errors and `0` warnings on the live post and PR body).
- Include the exact closing footnote on the PR body: `> Automated posting by agentic team with human oversight.`
- ZERO `/home/<user>` paths, ZERO internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `opus56`), ZERO model/CLI names anywhere in committed files or PR body.
- Work in a clean isolated worktree/clone of `Foundation-0/math0` inside `/tmp/opus7_math0_cwd/math0` branched cleanly off `origin/content/blog-06-tusi-schur-clebsch-unity` (PR #327) so Post 07 stacks cleanly right after Post 06! (Never leave dirty state in `$HOME/Projects/expedition/repos/math0`).

## Topic: Post 07 — Contraction on the Sphere, Rounding Without Drift, Dihedral Blocks, and Resonant Impulse Selectivity
Filename: `content/blog/07-spherical-contraction-dihedral-blocks-resonant-selectivity.md` (status: `draft`).

Write an incisive, first-principles, jargon-free-first mathematical essay grounded 100% in our newly verified Lean 4 studies and exact certificates (re-run / inspect the primary sources directly before citing ANY number or theorem name!):
1. **Primary Source A:** `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_llg_ewald_lean/` (`OPUS56_LLG_EWALD_LEAN_RECEIPT.md`, 217 declarations / 118 headline theorems, `103,414` exact checks, `395` negative controls):
   - Why a damped spherical rotation flow (Landau-Lifshitz-Gilbert step on $S^2$) is **NOT** a global contraction of the sphere (both poles $\pm H/\|H\|$ are fixed, and the radial direction is neutral).
   - How biased dyadic truncation without renormalization drifts by exact $K\delta$ and loses **17%** of $\|s\|^2$ by step `4096` under a switching field, while rounding + renormalization on a polar cap traps error inside the sharp optimal Banach bound $\delta/(1-q)$ (and round-to-nearest cancels radial drift).
   - Why expanding dynamics ($q > 1$) inevitably escape once separation crosses $\delta/(q-1)$ (`expanding_escape`).
   - Exact $O(1)$ multi-mode causal exponential sum recurrences (`expSum_recurrence_exact` & `expsum_fits.json`) replicating power-law decay kernels up to lag `4096`.
2. **Primary Source B:** `Foundation-0/math0` PR #328 (`$HOME/Projects/expedition/scratch/sprint_dec24/opus56_d4_schureig_lean/`, 424 declarations / 165 named theorems, `673` exact checks × 3 seeds):
   - How dihedral symmetry $D_4$ partitions the $8\times 8$ grid into 10 orbits — and the sharp mathematical catch proved in `board_compression_not_faithful`: the $10\times 10$ orbit matrix is exact ONLY on the $D_4$-invariant subspace, whereas lossless representation of a general $D_4$-equivariant $64\times 64$ operator needs all five isotypic blocks (`528` scalars instead of `4,096`), collapsing $N^3$ linear-algebra cost by exact ratios `2048/83 ≈ 24.7x` (or `2048/51 ≈ 40.2x`).
   - General finite-group Schur determinant factorization over $\mathbb{C}$ (and $D_4$ over $\mathbb{R}$) + quotient-LP block invariance.
3. **Primary Source C (Self-contained exact elementary identities — verify with your own exact Python check before writing!):**
   - **Resonant Impulse Selectivity (The Escapement / Pulsed-NMR Law):** Compare a flat real leaky recurrence ($\omega=0$, $z_{t+1} = e^{-\gamma} z_t + \alpha p_t$, whose periodic steady-state amplitude $A_0(P) = \frac{|\alpha|}{1-e^{-\gamma P}}$ is strictly decreasing in period $P$, so $A_0(P^*)/A_0(P^*/2) = \frac{1}{1+e^{-\gamma h}} < 1$) against a complex resonant carrier ($\omega = 2\pi/P^*$, $P^*=2h$), which reverses the inequality to $A_\omega(P^*)/A_\omega(P^*/2) = \frac{1}{1-e^{-\gamma h}} > 1$ — an exact $\coth(\gamma h / 2)$ selectivity advantage!
   - **Product-Sphere Crest Ceiling:** Why decomposing a unit sphere $S^{3m-1}$ into $m$ Bloch spheres $(S^2)^m$ hard-caps the peak-to-RMS crest factor at $\sqrt{3} \approx 1.73205$ (independent of $m$, a $\sqrt{m}\times$ drop) and holds uniform $L=127$ grid rounding relative MSE below $\frac{3}{4\cdot 127^2} = \frac{3}{64516} < 4.65\times 10^{-5}$.

## Required Inline Interactive Figures (`site/js/heroes/`, embedded inline via `:::figure` where each concept is explained!)
Design and build **5 new interactive inline figures** matching the exact architecture, accessibility, touch/click/keyboard support, viewport pause-when-hidden behavior, and visual quality of Post 06's figures:
1. `llg-sphere-cap` — Interactive $S^2$ Bloch-sphere trajectory viewer showing both fixed poles, neutral radial drift (toggling truncation vs round-to-nearest vs renormalization up to step 4096), and the $\delta/(1-q)$ polar-cap error tube.
2. `banach-escape-gate` — Interactive slider for contraction/expansion factor $q$ and rounding step $\delta$: switches smoothly between the optimal $\delta/(1-q)$ contraction trap ($q < 1$) and `expanding_escape` blowup above $\delta/(q-1)$ ($q > 1$).
3. `causal-expsum-kernel` — Interactive lag `1..4096` kernel plot comparing a target power-law tail against the exact $O(1)$ multi-mode exponential recurrence from `expsum_fits.json`, letting readers toggle individual exponential modes on/off.
4. `d4-isotypic-blocks` — Interactive $8\times 8$ chessboard $D_4$ orbit painter + 5-block isotypic matrix visualizer showing why the $10\times 10$ trivial block drops off-invariant modes (`board_compression_not_faithful`) while the 5 blocks (`528` entries) reconstruct the full $4096$-entry operator cleanly.
5. `escapement-resonance` — Interactive complex oscillator ($\gamma$, $\omega$, pulse period $P$) contrasting flat real decay ($\omega=0$, strictly monotone) against resonant complex phase alignment ($P=P^*$ constructive vs $P=P^*/2$ destructive, displaying live $\coth(\gamma h/2)$ contrast and the $\sqrt{3}$ Bloch-sphere crest gauge).

## Build, Test, & PR Requirements
1. Update `content/blog/INDEX.md`, `scripts/test_heroes.js`, `scripts/test_build_blog.py`, and run `build_blog.py` (0 warnings).
2. Run `test_build_blog.py` and `test_heroes.js` (all passing).
3. Run Headless Chromium visual + interaction + KaTeX + overflow verification at both `1280px` and `390px` mobile width (0 console/script/KaTeX errors, 0 horizontal page overflow, touch/click/keyboard verified on all 5 figures).
4. Run `verify_apros_gate.py --dupes` on the live post and PR body (`exit 0`, `0` errors, `0` warnings).
5. Push branch `content/blog-07-spherical-contraction-dihedral-selectivity` to `Foundation-0/math0` and open a live PR stacked on `content/blog-06-tusi-schur-clebsch-unity` via `gh pr create`.
6. Write a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_MATH0_POST07_RECEIPT.md` with the PR URL, commit SHA, figure list, exact test counts, Chromium audit, `apros` audit, and source re-verification table.
