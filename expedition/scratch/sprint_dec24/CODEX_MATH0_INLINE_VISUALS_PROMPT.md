# Codex Ultrafast Strike (`gpt-6.2-sol --service-tier ultrafast`, CPU-Only): `Foundation-0/math0` Inline Interactive Visuals Across All Posts + Complete EIM-1 Writeup Upgrade

You are upgrading the `Foundation-0/math0` blog/site inside a **dedicated clean git worktree** so we never disturb `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0`!

## Strict Constraints
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`)**, **ZERO GPU**, **ZERO `lake build`**, **ZERO `git push`**, **ZERO `gh pr create`** (leave the committed branch clean in the worktree for coordinator inspection & push!).
- **Setup worktree FIRST:**
  Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_inline_visuals_wt` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` on new branch `content/blog-inline-visuals-and-eim1-complete` starting at `origin/content/blog-eim1-bronze-dial-and-other-artifacts` (verify `git status` clean and inspect `site/` completely before editing!).
- **MANDATORY WRITING GATE (`apros` / SOP-24):**
  Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` FIRST! Every sentence of user-facing blog prose MUST match Raz's voice: British spelling where natural, dense causal movement of thought, honest uncertainty, **ZERO em-dashes** (`—`), **ZERO stock AI intros/outros**, **ZERO internal IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Portal 8xx`, `#87xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`). Run `verify_apros_gate.py --dupes --strict` (locate via `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/` or `$HOME/Projects/expedition/scripts/`) on ALL modified/new blog markdown/HTML text until `0/0` PASS!

## Mission Part 1 — Inline Interactive Visuals Across ALL Blog Posts (PI Request #11!)
Inspect `site/blog/`, `site/js/blog.js`, `site/js/figures.js`, `site/js/heroes.js`, `site/js/heroes/*.js`, and EVERY existing writeup/blog post in `site/`.
- Currently, interactive mathematical figures are bunched together at the top of each post (requiring readers to click through a switcher/carousel detached from the explanation).
- **Refactor the blog renderer (`site/js/blog.js`, `site/blog/blog.css`, `site/js/figures.js`/`heroes.js`) and ALL existing posts (01, 02, 03, 04, 05, 06, etc.)** so that:
  1. Each post retains at most **one** compact signature opening visual (or clean title header), while **all conceptual interactive visuals are placed INLINE directly inside the exact sections where each mathematical concept is introduced and explained!**
  2. Each inline figure mounts cleanly into its own responsive container (`<figure class="inline-interactive-figure" data-hero="...">` or equivalent), supports lazy/IntersectionObserver activation so scrolling stays buttery-smooth (zero frame-rate tanking when a post has 15-28 live canvases!), and keeps interactive controls + captions crisp on desktop & mobile!
  3. Update the surrounding prose in **every** post where appropriate so the text explicitly refers to the live diagram right beside/below it ("Notice in the figure below...", "Drag the parameter to watch...") — making the diagrams real explanatory tools instead of top-of-page eye candy!

## Mission Part 2 — Complete Post 05 (EIM-1) Mathematical Depth Upgrade (PI Requests #33 & #62!)
Read what is ALREADY in Post 05 on `origin/content/blog-eim1-bronze-dial-and-other-artifacts` AND cross-check against our sealed `T0` findings so ZERO verified mathematical gems are missing and ZERO existing figures/proofs are lost:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md` (Stage 1B `Q1..Q9`: first failing denominator `27` & $\gamma_3 < 26/27$, exact return grid $g_n = \gcd(U_n, U_{n-1}-1)$ & $g_{24}=144$, rooted policy count $N=\det L$, least displacement $p_v=(h-d_v)_+$, $R_B = \log_2 \lambda_B$ with $2\log_2\varphi$ magnitude cost and $0$ joint cost, Lear vow `[16,11,4]` / `12641/14336` detection, global ratio `11/4` vs `25/9`, Marionettes counts `20, 10, 4` and `(4,1,z,1,z,5)`!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_bare_silicon_carbon/FINDINGS.md` (or `Foundation-0/silic0n#11` files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_bare_silicon_carbon/`: `FPC-CAC` $\rho(T_{4C})^2 = 3+2\sqrt{2}$, `1.8889x` RC clock, `6.1538x` sparse bus, 3-digit `1`-way SRAM swizzle, `C=8` rolling `Q4` slack resolving `4490<4506`, `[16,11,4]`/`d>=6` coset ECC, + honest negative controls / kills!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wick_continuum_phi_theorem/` (Wick duality $u \mapsto i u$ unifying Steklov $(u/\sin u)^2$ and `Q5` $(u/\sinh u)^2$, exact closed-form fourth cumulant $C_4^{(Q5)} = \frac{t_0^3(3t_0-8)}{720(2-t_0)(t_0-1)} = -0.075010840$, `2,160/2,160` $p$-adic LTE tower, $\varphi$-vs-$\pi$ `112.13x` Hurwitz floor advantage vs periodic quadrature loss, and honest `0/21` Holm anti-numerology audit!)
- Ensure Post 05 covers ALL of these with clean verbatim equations, Why-Peel synthesis (how the timing register, dial, bare-silicon switching physics, and continuum Wick duality lock together — AND honestly where the bridge stops / negative controls!), plus add crisp inline interactive visuals for:
  - **Bare-Silicon `FPC-CAC` & `C=8` Rolling Slack (`4490 < 4506`)**
  - **Wick Duality $u \mapsto i u$ (Steklov vs `Q5`) & $\varphi$-vs-$\pi$ Hurwitz Trade-Off**
  (and ensure every single interactive figure in Post 05 is placed INLINE in the exact section explaining its theorem!)

## Verification & Deliverables
1. Run `node --check` on ALL modified/added `.js` files; verify zero console/syntax errors and verify every `data-hero` / figure ID referenced across ALL blog posts resolves to a real registered hero renderer (write a fast verification script in `scratch/sprint_dec24/math0_inline_visuals_check.py` or node script and run it!).
2. Run `verify_apros_gate.py --dupes --strict` on the extracted prose of ALL edited posts (must pass `0/0`!).
3. Verify zero internal IDs, zero `/home/` paths, zero em-dashes (`—`), zero untracked junk inside the worktree.
4. Commit cleanly to branch `content/blog-inline-visuals-and-eim1-complete` in the worktree (do NOT push!).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/MATH0_INLINE_VISUALS_FINDINGS.md` (`<= 30` lines) with branch name, commit SHA, post-by-post inline figure counts, JS/HTML/apros check receipts, and `SHA256SUMS`. End with a `<= 10` line summary.
