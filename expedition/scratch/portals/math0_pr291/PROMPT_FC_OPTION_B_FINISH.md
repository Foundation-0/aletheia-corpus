# Finish `google-deepmind/formal-conjectures` Option B Commit Hygiene + `apros` PR Body (`LPI-202`)

Repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_fc_modularity_bugfix/repo`
Branch: `fix/modularity-conjecture-qexpansion-width-one` (currently `a9b00b14`, already based on live `origin/main` `e688457d` and fork `ahrazzle/formal-conjectures` already exists!).

## Exact Remaining Steps (<= 120s — Do NOT re-run full 9,228-job `lake test` unless files changed!)
1. **Verify `cla/google` status for `#5519` (`@Deicyde`, Jack McCarthy) and `#10567` (`@Diuven`, Younghun Roh)** via quick `gh pr view 5519 --repo google-deepmind/formal-conjectures --json statusCheckRollup` and `10567`:
   - Confirm BOTH have `cla/google = SUCCESS` (if either did NOT pass `cla/google`, remove ONLY the un-CLA'd `Co-authored-by:` trailer while keeping their `@handle` + `#PR` credit prominently in the commit body and PR body; if BOTH passed `cla/google`, keep BOTH `Co-authored-by:` trailers!).
2. **Fix Committer Identity on `a9b00b14`:**
   - Currently `Commit:` is `shahid arifuddin <shahid@askaconsult.com>` — amend ONLY the committer metadata (plus any `CONTRIBUTING.md` AI-disclosure phrasing tweak if needed) so BOTH `Author` AND `Commit` are `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`!
   - Verify `git show -s --format=fuller HEAD` shows `Author: Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` AND `Commit: Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, `git status` clean, `git diff --check` RC=0, zero internal IDs/host paths/model names.
   - Confirm `origin/main..HEAD` touches ONLY `FormalConjectures/Wikipedia/ModularityConjecture.lean` (exact `+17/-10` already verified!).
3. **Write the `apros`-Compliant PR Body:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` FIRST!
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/FC_MODULARITY_PR_BODY_APROS.md`:
     - Line 1: `TITLE: fix(Wikipedia/ModularityConjecture): use cusp width 1 and minimal-model L-function coefficients`
     - Blank line, then body in Raz's genuine `apros` register (direct, dense, concrete, no stock intros/PR fluff, honest scope):
       - Explains BOTH defects: (1) `qExpansion N` forces `a_1 = 0` for `N > 1` (and `S_2(SL_2(ℤ)) = 0` at `N = 1`), making `modularityConjecture E` formally false for every elliptic curve over `ℚ`; (2) raw `E.ap p` is not `ℚ`-isomorphism invariant (e.g. on the discriminant-37 curve `E.ap 2 = -2`, `E.ap 3 = -3`, whereas after a `ℚ`-rescaling both become `0`), fixed cleanly via Mathlib's `E.LFunction p`.
       - Explicitly credits `@Deicyde` (`#5519`) and `@Diuven` (`#10567`) for the cusp-width-1 fix and notes that their authorship is preserved in the commit (`Co-authored-by:`) if this PR supersedes theirs.
       - Includes clean AI-assistance disclosure matching `CONTRIBUTING.md` / Mathlib policy (WITHOUT naming internal IDs or host paths).
       - Reports exact verification run (`lake --wfail test`, `SatoTateConjecture`, Python tests & linters all passing).
4. **Do NOT push or call `gh pr create`!** Write `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_FC_OPTION_B_READY.md` with exact final commit SHA, `Author` & `Commit` lines, `cla/google` status for `#5519` & `#10567`, exact `Co-authored-by:` lines kept, and confirmation `FC_MODULARITY_PR_BODY_APROS.md` is ready.
