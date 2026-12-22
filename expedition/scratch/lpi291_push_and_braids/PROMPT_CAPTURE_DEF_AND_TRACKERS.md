# Capture Wave 15/16 Verifiers & Report to [REDACTED_SECRET:private_org_ref] PR + Update Breakthrough Trackers Across Active Org Repos

You have TWO crisp GitHub capture tasks (Part A: `[REDACTED_SECRET:private_org_ref]` PR; Part B: Breakthrough Tracker issue updates across our active org repos).

**CRITICAL HYGIENE & PRIVACY RULES:**
- On ALL public org repos (`math0`, `continuum`, `point-charges`, `verge`), ZERO mention of `[REDACTED_SECRET:private_org_ref]`, private repos, or private probes!
- On EVERY repo (including `[REDACTED_SECRET:private_org_ref]`), ZERO em/en dashes (`—`/`–`), ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO internal tracking IDs (`LPI-*`, `SOP-*`, `Track S*`, `Cluster *`, `KG-*`, `Wave *`, `Braid A/B`), ZERO `__pycache__`, and keep the strict `0700/0600` air-gap intact!
- Put git worktrees on disk under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_*`, NOT `/tmp`!

## Part A — Push Verified LiftedConeDefect + PR #12 Lifting Verifiers & Report to `[REDACTED_SECRET:private_org_ref]`
1. Create disk worktree:
   `git -C [REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref] fetch origin && git -C [REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref] worktree add -b feat/lifted-cone-defect-verifiers [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_definition_lifted_cone origin/main`
   Check existing repo layout (`ls` root & `studies/` or `scripts/`) so we match its conventions cleanly.
2. Source files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/`:
   - `verify_lpi291_cubic_cone_killgate.py`
   - `verify_wave16_lifted_cone_and_lifting.py`
   - `DEF_ROOT_LPI291_CONVERGENCE.md`
   - `DEF_ROOT_WAVE16_REPORT.md`
3. Add a clean directory (e.g. `studies/lifted-cone-defect-and-pr12-lifting/` or match existing repo folder convention) containing:
   - `REPORT.md`: cohesive, `apros`-clean technical report combining the verified `LiftedConeDefect` cubic-envelope/Hadamard-polarity findings, Universal Transpose Rigidity (`PluckerTransposeRigidity.lean` at `0d19826a`, killing `A_m^{\otimes 2} <= B_m^{\otimes 2}` for all `m >= 3`), and the exact PR #12 general-`F` refutations (`m=4, b=1` and `m=3, b=p`) + `1 <= b < p` rescue (zero internal IDs, zero em/en dashes, zero host paths, honest `0/6` scope).
   - `verify_cubic_cone_killgate.py` and `verify_lifted_cone_and_lifting.py`: check whether either script reads any external `[REDACTED_SECRET:unix_home_path]` scratch paths! Make them 100% self-contained (or gracefully embed/fallback any small witness data they read, WITHOUT fabricating numbers — verify exact same check counts & bit-identical outputs!).
4. Run both `.py` scripts inside the worktree under all 3 strict R4 modes (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`): confirm `rc=0`, empty stderr, bit-identical stdout + SHA-256, 0 bare `assert`s, 0 `__pycache__`.
5. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on every added/modified file (`ok=True`, 0 dashes, 0 host paths, 0 internal IDs).
6. Commit cleanly, push `feat/lifted-cone-defect-verifiers` to `origin`, open PR on `[REDACTED_SECRET:private_org_ref]`, and remove disk worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_definition_lifted_cone`.

## Part B — Update Open Breakthrough Tracker Issues (`SOP-15`)
Inspect open issues via `gh issue list -R Foundation-0/<repo> --state open --limit 20` on:
- `Foundation-0/math0`
- `Foundation-0/continuum`
- `Foundation-0/point-charges`
- `Foundation-0/verge`
- `[REDACTED_SECRET:private_org_ref]`

For each repo that ALREADY has an open Breakthrough Tracker issue (check carefully not to duplicate a post that already mentions these PRs!):
- Draft a crisp, 6-12 line, `apros`-clean comment summarizing the newly opened PR(s) and verified findings for THAT repo ONLY:
  - `math0`: [PR #314](https://github.com/Foundation-0/math0/pull/314) (`d2d90820` + `cb552937`): odd-girth `1152/577` + `2/(k+4/5)^2` + `2K_2`-conditioned Clebsch `3/64 -> 1/32` cut (`0.046684 <= R_6 < 0.046684212`, 74-orbit ghost, 52-orbit rank-3 `DNN \ CP` block with CP Hadamard square) + certified `O(eps^{1/2} N^2)` stability (`C_7 < 12368`, `C_9 < 55920`); universal all-`omega >= 3` weighted Spectral Turan rank-3 heptagon-cone theorem (`BraidAUniversalRank3.lean`, 14 `[]`-axiom Lean thms, exact `(5/16, 1/32)` upper cubic arc); all 12 triple & 66 quadruple Union-Closed types (4 Lean files).
  - `continuum`: [PR #96](https://github.com/Foundation-0/continuum/pull/96) (`dade02de`): 3D trace-one Gram moment envelope `(E, F)` + 22 pure-`Init` Lean 4.36.0 theorems (`leanchecker --fresh rc=0`, 52 exact checks + 12 tampers), plus upper/lower axial cubic boundary duality (`tau = +1` heptagon cone vs `tau = -1` iterated square incentre fractal).
  - `point-charges`: [PR #47](https://github.com/Foundation-0/point-charges/pull/47) (`b099fa80`): Maxwell 3-charge simple-caustic proof (`6 -> 4`, 259 rational heights, 3D `5/1/3` & `24/24/18`), CI workflow, 3-mode R4 (`eca17849`, `8/8` tampers).
  - `verge`: [PR #35](https://github.com/Foundation-0/verge/pull/35) (`9520d552`, stacked on PR #34): live copositivity adapter (`verge/copositivity.py`) + fibre-pricing oracle (`verge/fibre_pricing.py`), 3-mode R4 verified across tests & benchmark.
  - `definition`: `PluckerTransposeRigidity.lean` (`0d19826a`, 8 pure-`Init` Lean thms, `leanchecker --fresh rc=0`, universal transpose rigidity killing `A_m^{\otimes 2} <= B_m^{\otimes 2}` for all `m >= 3`, two-sided Hadamard polarity Thm 6), new verifiers PR URL, and PR #12 general-`F` refutations & `1 <= b < p` rescue (`#issuecomment-7954526682`).
- Run `audit_hygiene.py` on EVERY drafted comment file before posting via `gh issue comment` (must be `ok=True`, 0 dashes, 0 host paths, 0 internal IDs, 0 private mentions on public repos!), then delete temp files.

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/RECEIPT_DEF_PR_AND_TRACKERS.md` (STRICTLY <= 24 lines) listing:
- `[REDACTED_SECRET:private_org_ref]` PR URL, commit SHA, R4 stdout SHA-256s for both scripts, hygiene ok, worktree removed
- Each repo's Breakthrough Tracker issue number + comment URL (or "no open tracker issue found" / "already updated")
- `audit_hygiene.py` pass confirmation across all artifacts and comments
