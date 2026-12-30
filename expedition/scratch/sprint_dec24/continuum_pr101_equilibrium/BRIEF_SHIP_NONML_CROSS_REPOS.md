# Task: Law-4 Prior-Art Check + Update `Foundation-0/continuum#103` + Open Collaborative Draft PRs on `Foundation-0/gravity` and `Foundation-0/physics0`

## Strict Guardrails (Host, Disk, Hygiene, Law 4, SOP-24 `apros`)
- **CPU / Network ONLY (`CUDA_VISIBLE_DEVICES=""`).** An RTX 3080 GPU job (`LPI-420` Blueprint E) is active (`heavy=held`). **DO NOT touch GPU, DO NOT run `lake`/`lean`/`leanchecker`!**
- **Disk safety (`/home` has ~27 GB free):** Always use `git clone --depth 1 --single-branch --branch main ...` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work/` (NEVER `/tmp`), reuse `ship_work/continuum_draft` for PR `#103`, do NOT create new Python venvs (use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""` for SymPy), and keep total clone footprint tiny!
- **MANDATORY `apros` (`SOP-24`) ON EVERY PUBLIC FILE & PR BODY:**
  1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` verbatim before editing/writing any public markdown or PR body.
  2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>` on EVERY public `.md` file and EVERY PR body -> MUST be **`0 failure(s), 0 warning(s)` (`0/0`)**!
  3. Forbidden-token sweep across ALL committed files and PR bodies (`/home/`, `shahid`, `LPI-`, `SOP-`, `EXP-Q`, `Track A`, `Track B`, `T1`-`T4`, `K-06`, `AUDIT-`, `CS-`, `#8xxx`, `Opus`, `Astra`, `Claude`, `Codex`, `Hermes`, `Gemini`, `—` em dash, bare `assert ` in Python, `WEIGHTS`, `Co-Authored-By`, `__pycache__`, secrets) -> MUST be **0 HITS**!
  4. Git author: `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By`.
  5. Every Python verification script committed to ANY repo MUST be re-executed standalone inside that staged directory under full **R4 3/3 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout, zero `__pycache__`, and verified `SHA256SUMS`!

## Primary Verified Sources (Read Before Staging)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_a_opus56/OPUS56_LPI421_TRACK_A_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_b_astra/ASTRA_LPI421_TRACK_B_REPORT.md` (Section `S0 · Independent quadratic variation`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_b_astra/indep_check_bianconi_instability.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/DRAFT_PR_AND_NONML_REPOS_RECEIPT.md`

## Step 1: Law-4 Full-Text Prior-Art Check on Bianconi GfE Vacuum Linear Stability
Before declaring novelty for the 4D positive-weight log-curvature quadratic instability theorem ($a = x-u$, $b = y+4u$, $m_0^2 = \frac{c}{\beta(3x+y+u)}$, $m_2^2 = -\frac{2c}{\beta(y+4u)}$ — opposite signs whenever $y+4u > 0$, giving $m_0^2 = \frac{3}{5\beta}, m_2^2 = -\frac{6}{5\beta}$ for Bianconi's unweighted three-block action $(1,1,1)$):
- Check publicly reachable sources via arXiv API / InspireHEP / Semantic Scholar / web queries (read-only `curl`/Python — NO CAPTCHA bypass!):
  1. Bianconi, *Gravity from entropy*, arXiv:2408.14391 / Phys. Rev. D 111, 066001 (2025) — check whether flat-space linearized quadratic stability / spin-2 tachyon / Stelle poles are analyzed in the paper itself.
  2. Subsequent papers citing `2408.14391` (including `arXiv:2610.34496` or 2025–2026 follow-ups on Gravity from Entropy linearized perturbations / ghosts / tachyons).
  3. Classical Stelle (1977) *Renormalization of higher-derivative quantum gravity* & *Classical gravity with higher derivatives* (Gen. Rel. Grav. 9, 353, 1978) — note clearly that the quadratic $R + a R^2 + b \mathrm{Ric}^2$ pole structure itself is classical Stelle (1977), while checking whether the specific application showing Bianconi's nonnegative-weight $-\sum w_k \operatorname{Tr}\ln(I - \beta \mathcal{R}_k)$ expansion forces $b = y+4u > 0$ and $3a+b = 3x+y+u > 0$ simultaneously (hence unavoidable opposite-sign $m_0^2 / m_2^2$) already appears in prior literature!
- Record exact URLs, paper IDs, dates, and honest Law-4 status (`N0` / `N1` / `N2` — default conservative if uncertain!) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/PRIOR_ART_BIANC_STABILITY.md`.

## Step 2: Push Commit #2 to `Foundation-0/continuum` Draft PR `#103`
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work/continuum_draft` (branch `wip/entropic-madelung-obstructions-and-peel`, PR `#103`):
1. Add clean standalone `studies/entropic-madelung-equilibrium/analysis/verify_flat_space_instability.py` (clean public edition of `indep_check_bianconi_instability.py`, zero internal IDs/host paths/bare asserts, re-verified R4 3/3 byte-identical PASS!).
2. Update `REPORT.md` and `README.md` cleanly to record:
   - The zero-shared-code independent confirmation of Section 1.5 using exact rational arithmetic (`Fraction`) and gauge-invariant Barnes–Rivers $P_0, P_2$ projectors,
   - The general 4D nonnegative-weight formula $a = x-u, b = y+4u$, $m_0^2 = \frac{c}{\beta(3x+y+u)}$, $m_2^2 = -\frac{2c}{\beta(y+4u)}$ ($m_2^2 = -2 m_0^2$ for $(1,1,1)$ and $(0,1,0)$),
   - Explicit Stelle (1977) attribution + the Step 1 prior-art receipt (honest Law-4 framing — no overclaiming!).
3. Recompute `SHA256SUMS` (verify `sha256sum -c SHA256SUMS` 100% OK), verify `apros 0/0` + 0 forbidden tokens + R4 3/3 on BOTH verification scripts, commit (`shahid arifuddin <shahid@askaconsult.com>`), push to `wip/entropic-madelung-obstructions-and-peel`, and update Draft PR `#103` body cleanly (`gh pr edit 103 --repo Foundation-0/continuum --body-file ...`, `apros 0/0` verified!).

## Step 3: Open Collaborative Draft PR on `Foundation-0/gravity`
1. Shallow-clone `Foundation-0/gravity` (`git clone --depth 1 --single-branch --branch main https://github.com/Foundation-0/gravity.git ship_work/gravity_draft`). Inspect top-level directory structure, existing `studies/` or similar conventions, recent PRs (`#40`, `#39`), and `.github/workflows/` so our additions match the repo's exact style and pass CI!
2. Create a clean branch `wip/log-curvature-vacuum-stability-and-kerr` and add a self-contained study folder matching `gravity`'s layout (e.g., `studies/log-curvature-vacuum-stability/` or matching existing folder convention):
   - `README.md` + `REPORT.md` (clean `apros 0/0`, zero internal IDs/host paths/em dashes, honest Stelle 1977 + Step 1 prior-art scope, cross-linking `Foundation-0/continuum#101`, `#102`, `#103`):
     - General 4D nonnegative-weight log-curvature quadratic no-go theorem ($a = x-u, b = y+4u$, Barnes–Rivers $P_0, P_2$ poles $m_0^2 = \frac{c}{\beta(3x+y+u)}, m_2^2 = -\frac{2c}{\beta(y+4u)}$, why only pure scalar $y=u=0$ escapes the spin-2 pole),
     - Auxiliary-action Legendre repair ($HX$ vs $(H-I)X$),
     - Exact $\mathrm{Ric} = \lambda g$ vacuum branch $\Lambda(\lambda)$,
     - Exact Kerr vacuum counterexample ($\kappa_- \neq 0$, ring singularity, CTCs) and odd-order inner-root theorem.
   - `verify_flat_space_instability.py` (exact rational Barnes–Rivers verifier, R4 3/3 PASS),
   - `verify_gravity_obstructions.py` (clean standalone gravity subset of `verify_entropic_madelung.py` — OR full standalone verifier if clean & fast! — R4 3/3 PASS, zero bare asserts),
   - `SHA256SUMS` (100% verified).
3. Run full pre-push audit (`apros 0/0`, 0 forbidden tokens, R4 3/3 PASS, zero `__pycache__`), commit, push, and open a **Draft PR** (`gh pr create --repo Foundation-0/gravity --draft --base main ...`, `apros 0/0` PR body!).

## Step 4: Open Collaborative Draft PR on `Foundation-0/physics0`
1. Shallow-clone `Foundation-0/physics0` (`git clone --depth 1 --single-branch --branch main https://github.com/Foundation-0/physics0.git ship_work/physics0_draft`). Inspect top-level directory structure, recent PRs (`#24`, `#23`), and `.github/workflows/` so our additions match `physics0`'s exact conventions and pass CI!
2. Create a clean branch `wip/finite-resolution-equilibrium-decomposition` and add a self-contained study folder matching `physics0`'s layout (e.g., `studies/finite-resolution-equilibrium/` or matching existing folder convention):
   - `README.md` + `REPORT.md` (clean `apros 0/0`, zero internal IDs/host paths/em dashes, cross-linking `Foundation-0/continuum#101`, `#102`, `#103`):
     - Exact finite-resolution coarse-graining entropy identity $H(\Pi\Phi\mu) - H(\mu) = D(\Phi\mu\|\Pi\Phi\mu)$,
     - Nested-resolution Bregman–Pythagoras chain rule $D(\mu\|\Pi_2\mu) = D(\mu\|\Pi_1\mu) + D(\Pi_1\mu\|\Pi_2\mu)$,
     - Pinsker commutation-defect bound $\|(\pi\Phi - \Phi_{\mathrm{macro}}\pi)\mu\|_1 \le \sqrt{2 D(\mu\|\Pi\mu)}$,
     - Discrete Mori–Zwanzig memory identity $\Pi U^{t+1} = \sum_{s=0}^{t} \Pi U(QU)^s \Pi U^{t-s} + \Pi U(QU)^t Q$,
     - Exact obstructions separating equilibrium relaxation from (a) time-reversal arrow of time, (b) conservative/oscillatory transport (symmetric $M\nabla S$ real spectrum / zero periodic orbits vs GENERIC $L\nabla S = 0 = M\nabla E$), and (c) integer winding / exact variations leaving periods free, plus squarefree $\mu^2(n)$ topological entropy $(6/\pi^2)\ln 2$.
   - `verify_finite_resolution_equilibrium.py` (clean standalone exact-rational/SymPy verifier for all these identities & obstructions, R4 3/3 PASS, zero bare asserts),
   - `SHA256SUMS` (100% verified).
3. Run full pre-push audit (`apros 0/0`, 0 forbidden tokens, R4 3/3 PASS, zero `__pycache__`), commit, push, and open a **Draft PR** (`gh pr create --repo Foundation-0/physics0 --draft --base main ...`, `apros 0/0` PR body!).

## Required Deliverable
Write a crisp, verifiable receipt report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/NONML_CROSS_REPO_SHIP_RECEIPT.md`
Start line 1 with `# VERDICT: ALL_3_DRAFT_PRS_LIVE` (or `# VERDICT: PARTIAL` / `# VERDICT: BLOCKED` with exact reason). Include:
- Law-4 prior-art summary & novelty verdict for the Bianconi 3-block vacuum instability theorem,
- Exact URLs, PR numbers, branch names, commit SHAs, file lists, `SHA256SUMS`, `apros 0/0` receipts, and R4 3/3 receipts for:
  1. `Foundation-0/continuum#103` (Commit #2 update),
  2. `Foundation-0/gravity` (new Draft PR),
  3. `Foundation-0/physics0` (new Draft PR),
- Remaining disk free check (`df -h [REDACTED_SECRET:unix_home_path]`).
