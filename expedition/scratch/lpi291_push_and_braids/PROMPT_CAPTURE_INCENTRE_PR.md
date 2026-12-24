# Capture Cubic-Envelope Lower-Boundary Duality to Foundation-0/incentre-lattices (PR + Tracker)

You are capturing our verified discovery that the iterated square incentre fractal (`IncentreSq`) flows along the exact lower axial cubic boundary (`tau = -1`, `D_3 -> -1/256`, `Delta_4 -> 1/4`) of the 3D trace-one Gram moment envelope, polar-opposite to the upper axial cubic boundary (`tau = +1`, `(E, F) = (5/16, 1/32)`, `H = 1/32`) attained by the universal all-`omega >= 3` weighted Spectral Turan heptagon cone, with relaxed rectangles `Q_rect(a)` sweeping the `D_3 > 0` interior and `K_{1,4}` at the apex (`D_3 = Delta_4 = 0`).

**CRITICAL PRIVACY & HYGIENE GUARD:**
`Foundation-0/incentre-lattices` is a PUBLIC repo.
- ZERO mention of any private repo, private probe, or `[REDACTED_SECRET:private_org_ref]` / `[REDACTED_SECRET:private_org_ref]`!
- ZERO internal tracking IDs (`LPI-*`, `SOP-*`, `Track S*`, `Cluster *`, `KG-*`, `Wave *`, `Braid A/B`).
- ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO em/en dashes (`—`/`–`), ZERO `__pycache__`.
- Use direct, honest, `apros`-style technical prose.
- Do NOT put the git worktree in `/tmp` — use `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_incentre_cubic`.

## Source References to Inspect First
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/DEF_ROOT_LPI291_CONVERGENCE.md` (extract ONLY the public `IncentreSq` / `Q_rect(a)` / `K_{1,4}` / 3D Gram cubic-envelope equations & exact rational checks; strip any private repo references!).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/verify_lpi291_cubic_cone_killgate.py` (inspect the exact `IncentreSq`, `Q_rect(a)`, `K_{1,4}`, and heptagon-cone `(E, F, D_3, Delta_4, tau)` computations).
- `[REDACTED_SECRET:unix_home_path]/Projects/incentre-lattices` (inspect existing directory structure, root `README.md`, and conventions).

## Exact Steps
1. Create disk worktree:
   `git -C [REDACTED_SECRET:unix_home_path]/Projects/incentre-lattices fetch origin && git -C [REDACTED_SECRET:unix_home_path]/Projects/incentre-lattices worktree add -b feat/cubic-gram-envelope-duality [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_incentre_cubic origin/main`
2. Create `studies/cubic-gram-envelope-duality/` with:
   - `README.md` (concise overview, exact formulas, reproducibility commands)
   - `REPORT.md` (full mathematical exposition of the exact polar duality between `IncentreSq` on the lower cubic arc `tau = -1`, `Q_rect(a)` in the `D_3 > 0` interior, `K_{1,4}` at the apex `D_3 = Delta_4 = 0`, and the regular-heptagon cone on the upper cubic arc `tau = +1`, citing public repos `Foundation-0/continuum` PR #96 and `Foundation-0/math0` PR #314 cleanly)
   - `verify_incentre_cubic_duality.py` (self-contained stdlib-only exact `fractions.Fraction`/`int` verifier, ZERO bare `assert`s, >= 8 distinct tamper checks rejected cleanly, verifying every exact rational table entry and cubic-discriminant identity).
   - Add a 1-line link in root `README.md` if appropriate (check existing root `README.md` style).
3. Run `verify_incentre_cubic_duality.py` under all 3 strict R4 modes (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`): confirm `rc=0`, empty stderr, bit-identical stdout + SHA-256, 0 bare `assert`s, 0 `__pycache__`.
4. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on EVERY added/modified file (must report `ok=True`, 0 dashes, 0 host paths, 0 internal IDs, 0 private names). Fix any hit before committing.
5. Commit cleanly, push `feat/cubic-gram-envelope-duality` to `origin`, and open PR on `Foundation-0/incentre-lattices` with an `apros`-clean, dash-free title & body.
6. Check `gh issue list -R Foundation-0/incentre-lattices --state open`: if an open Breakthrough Tracker issue exists, post a concise, `audit_hygiene.py ok=True` update linking the new PR (do NOT open a brand new issue if none exists, just note it in the receipt).
7. Remove the disk worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_incentre_cubic` cleanly and confirm it is gone.
8. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/RECEIPT_PR_INCENTRE.md` (STRICTLY <= 20 lines) with PR URL, commit SHA, R4 stdout SHA-256, tamper count, hygiene status, tracker comment URL (if posted), and worktree cleanup status.
