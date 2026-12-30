# Port `RefinedDefect.lean` from `#104` into `Foundation-0/continuum#103` (Lean Pool 2/2, `vibe mistral-5-0-flash`)

**Role:** Non-frontier PR engineering (`vibe mistral-5-0-flash`, Lean Pool 2/2; GPU is IDLE).
**Objective:** Close out the cross-branch convergence between `orda-aska`'s draft PR `Foundation-0/continuum#104` and our active draft PR `Foundation-0/continuum#103` (branch `wip/entropic-madelung-obstructions-and-peel`, currently at commit `385e23b7`) by porting/integrating the pure-Lean defect formalization cleanly (with zero conflicts, full `lake build` + `leanchecker --fresh RC=0`, zero `sorry`, and `apros --dupes --strict 0/0` on any touched markdown!).

## Exact Procedure
1. **Locate canonical local `Foundation-0/continuum` repo** (NEVER `git clone` — check `[REDACTED_SECRET:unix_home_path]/Projects/continuum`, `[REDACTED_SECRET:unix_home_path]/Projects/Foundation-0/continuum`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/continuum`, etc.).
2. **Inspect `Foundation-0/continuum#104` (`gh pr view 104 -R Foundation-0/continuum --json headRefName,headRefOid,files`) and `#103` (`gh pr view 103 -R Foundation-0/continuum --json headRefName,headRefOid,files`)** to inspect `RefinedDefect.lean` (and any related Lean files/commits in `#104` and `#103`).
3. **Verify whether `RefinedDefect.lean` (or equivalent) is already present in `#103` or truly absent/older:**
   - If already identical in `#103`, document that honestly and exit cleanly with `ALREADY_PRESENT_IN_PR103` receipt (zero churn!).
   - Otherwise, create a lightweight `git worktree` at `/tmp/wt_continuum_pr103_refined_defect` checked out on `origin/wip/entropic-madelung-obstructions-and-peel`.
4. **Port & Integrate Cleanly (With Full Attribution to `orda-aska` / PR `#104`!):**
   - Port `RefinedDefect.lean` (and any minimal Lean import/registration needed) into `#103` cleanly without breaking any existing `#103` files or introducing merge conflicts with `#101`/`#102`/`#104`.
   - Also cross-link our Wave 6/7 verified findings cleanly in a short update note if appropriate (STRICT `apros` gate: read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, run `verify_apros_gate.py --dupes --strict 0/0`, zero em dashes, zero internal IDs, zero `/home/<user>` paths!).
5. **Compile & Kernel-Verify:**
   - Run `lake build` and `$HOME/.local/bin/leanchecker --fresh` on the ported Lean module (`RC=0`, `0 sorry`, `0` custom axioms).
   - Run any existing `#103` Python/verifier suite to ensure zero regressions.
6. **Push Update to `Foundation-0/continuum#103`** (`git push origin wip/entropic-madelung-obstructions-and-peel`), remove the temporary worktree cleanly (`git worktree remove --force ...`), and record exact commit SHA, `lake build` + `leanchecker --fresh` receipts, and `apros 0/0` check in:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/PR103_REFINED_DEFECT_PORT_RECEIPT.md`
