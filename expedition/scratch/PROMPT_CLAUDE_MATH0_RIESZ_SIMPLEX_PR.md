# Task: Package & Push Moran–Cordella (`arXiv:2612.22234`) Study PR to `Foundation-0/math0`

ALETHEIA-SCOPE: systems

**Scope:** Pure mathematics packaging & GitHub PR (`0` `lake build`s). Push a clean, self-contained, verified study PR to `Foundation-0/math0` under `studies/riesz-simplex-open-questions/` so it can be publicly linked and announced immediately.

## 1. Source Artifacts (Read & Copy Only Clean Verified Files)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/verify_formulas_and_bridges.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/openq3_q5_probe/verify_openq3_q5_exact.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/openq3_q5_probe/flat_boxes.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/openq3_q5_probe/OPENQ3_Q5_CERT.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/openq3_q5_probe/OPENQ3_Q5_REPORT.md`
- Reference facts (do NOT copy raw dossier verbatim): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/FULL_PAPER_DOSSIER.md` (for exact theorem statements & formulas on Open Q1 + sharp `(1+r)` Lemma 6.1 upgrade).

## 2. Clone & Branch Setup (HTTPS in `$HOME/.cache/aletheia-work/`)
- Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0_riesz_simplex_pr` (`--depth 20`).
- Inspect `studies/` layout briefly to match existing conventions in `Foundation-0/math0`.
- Create branch `studies/riesz-simplex-open-questions` off `origin/main`.
- Create directory `studies/riesz-simplex-open-questions/`.

## 3. Files to Place in `studies/riesz-simplex-open-questions/`
1. `README.md` — Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first and write in Ahraz Arifuddin's crisp, direct, conceptually dense composed-research voice (normal capitalization, British/international spelling where natural, no generic academic hype or stock intros, zero internal IDs like `SOP-*`/`LPI-*`/`Track S*`/`EXP-*`/`CS-*`/`P68*`/`K-*`, zero `/home/` paths, zero AI/model vendor names). Clearly state:
   - What this study resolves and sharpens relative to Sean Moran & Francesco Cordella, *A sharp four-equilibrium bound for three positive Riesz charges and uniqueness of the minimum on a simplex* (`arXiv:2612.22234`) and Cordella's companion note (`doi:10.5281/zenodo.25067638`, which cited our earlier `fdn0.org/research/maxwell-charges/` note):
     1. **Open Question 1 resolved + Lemma 6.1 strictly sharpened (up to 2x):** Proof 1 implies Lemma 6.1 and Theorem 1.2 directly via an exact positive sum-of-squares decomposition; Lemma 6.1 sharpens from $\min(1+r, 2-r)\mathbb{E}[y^2]$ to $(\log(-M''))'' > (1+r)\mathbb{E}[y^2]$ for all $r \in (0,1)$, strictly beating the paper's bound for all $r > 1/2$ (up to $2\times$ as $r \to 1^-$) with a sharp 2-point witness $P=(p,1-p), y=(-p,1-p) \to 1+r$.
     2. **Open Question 3 resolved (planar uniqueness fails for every $\alpha > 0$) + fiber-quotient theorem:** On rhombus/square sites $(\pm 1,0), (0,\pm h)$ with $d=1+\alpha>1$, exact weights $w=(1+y^2)^d$ and $q=2y/[(h-y)^{1-2d}-(h+y)^{1-2d}]$ yield two strict minima at $(0,\pm y)$ for every $\alpha>0$ and $h>0$ (explicit rational Coulomb witness at $h=1, y=5/12$: $w=2197/1728, q=14161/41472, (X,Y)=(25583,51650)/20111$). On each fiber $\pi^{-1}(p)$, $H=G^{1/r}$ is strictly concave and $J$ affine, so $\sup_{\text{fiber}} F$ is smooth and preserves physical Hessian inertia (retaining both strict wells, whereas full $F$ has saddles, e.g. $-32/3$ on the square), while $\inf_{\text{fiber}} F$ has endpoint creases ($|t|^r$ for equal weights) and its own two strict local wells at $(-1/3,0),(0,-1/3)$ for Coulomb weights $(1,4,1,4)$.
     3. **Open Question 5 — Universal incenter clearance & equilateral 3-cusped charge oval:** At the incenter $I$ of any triangle, Heron's identity forces $\det S(I) \equiv 1/4$ ($S(I) \equiv \frac{1}{2}I_2$), giving universal caustic gap $\frac{\alpha^2}{4(\alpha+1)^2} > 0$ for every $\alpha > 0$ and triangle shape (connecting to our prior `Foundation-0/point-charges` incenter theorem and giving the universal isosceles relation $y_h = (2d-1)y_*$). On the equilateral triangle, the physical critical curve is one smooth oval with 0 cusps, while the projective charge image has exactly 3 ordinary semicubical cusps at $s = (\sqrt{d^2+6d-3}-d-1)/2$; a strictly positive cubic polynomial remainder $P\,d(3d-1)[3+d(1-z)]/H > 0$ excludes all other cusps algebraically.
     4. **Flat Coulomb tetrahedra ($N=4$ in $\mathbb{R}^3$):** Exact constructive family $X_i = u_i B_i / (1-u_i^2)$, $q_i = u_i^3 / \sqrt{1-u_i^2}$ forces a flat harmonic equilibrium ($S = \frac{1}{3} I_3$) coexisting with 3 certified nondegenerate equilibria (`4` total across 111/121 configurations, verified via outward-rounded $10^{-32}$ contraction boxes on a $10^{-85}$ grid; `693/693` pairs strictly satisfy Moran & Cordella's Eq. (5.13) margin).
   - Clear scope/honesty table (`exact` vs `sampled`, what remains open: general non-equilateral triangle cusp count and global flat-tetrahedron equilibrium maximum).
   - Exact one-command replay instructions (`python3 -I -B verify_formulas_and_bridges.py` and `python3 -I -B verify_openq3_q5_exact.py`).
2. `OPENQ3_Q5_REPORT.md` — clean public copy (verify 0 internal IDs, 0 `/home/` paths, 0 dossier-only relative paths that break in repo — adjust minor wording like "dossier §§2–9" -> "Moran & Cordella (arXiv:2612.22234) §§2–9" so it reads cleanly standalone!).
3. `verify_formulas_and_bridges.py` — copy & ensure self-contained (0 hardcoded `/home/` paths, 0 bare `assert`s, runs cleanly from study directory).
4. `verify_openq3_q5_exact.py` + `flat_boxes.json` + `OPENQ3_Q5_CERT.json` — copy & ensure self-contained (check relative paths & 0 `/home/` paths; regenerate `OPENQ3_Q5_CERT.json` if needed or verify SHA matches).
5. `SHA256SUMS` — generated inside `studies/riesz-simplex-open-questions/` covering all files in the directory (excluding `SHA256SUMS` itself) and verified with `sha256sum -c SHA256SUMS`.

## 4. Verification Gates (ALL MUST PASS)
- Run 3x `-I` parity inside `studies/riesz-simplex-open-questions/`:
  - `python3 -I -B verify_formulas_and_bridges.py`
  - `python3 -I -O -B verify_formulas_and_bridges.py`
  - `python3 -I -B -W error verify_formulas_and_bridges.py`
  - `python3 -I -B verify_openq3_q5_exact.py`
  - `python3 -I -O -B verify_openq3_q5_exact.py`
  - `python3 -I -B -W error verify_openq3_q5_exact.py`
- Run `sha256sum -c SHA256SUMS`.
- Run `$HOME/.local/bin/aletheia audit-check --safety-scan studies/riesz-simplex-open-questions/` (must PASS, `0` leaks, `0` bare `assert`s, `0` `/home/` paths, `0` internal IDs).
- Zero `__pycache__` left behind (`PYTHONDONTWRITEBYTECODE=1`).

## 5. Commit, Push & Open PR
- Commit cleanly on `studies/riesz-simplex-open-questions` (author Ahraz Arifuddin, NO `Co-Authored-By` trailer!).
- Push branch to `origin` (`git push -u origin studies/riesz-simplex-open-questions`).
- Open PR on `Foundation-0/math0` using `gh pr create --repo Foundation-0/math0 --base main --head studies/riesz-simplex-open-questions --title "..." --body-file - <<'EOF' ... EOF` (clean `apros` PR description, zero internal IDs).
- Also post a concise `apros` note on Breakthrough Tracker `Foundation-0/math0#54` linking the PR (using `gh issue comment 54 --repo Foundation-0/math0 --body-file - <<'EOF'`).
- Remove `$HOME/.cache/aletheia-work/math0_riesz_simplex_pr` if permitted (otherwise note `WORKTREE_CLEANED=NO`).

## 6. Receipt (Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_riesz_simplex_pr_receipt.txt`, <=18 lines)
Include: `STATUS`, `PR_URL`, `TREE_URL`, `COMMIT_SHA`, `BRANCH`, `VERIFY_3X_I`, `SHA256SUMS`, `AUDIT_CHECK`, `TRACKER_COMMENT_URL`, `WORKTREE_CLEANED`.
