# Finish Lean 4.35.0 Verification & Export `EMAD_PR_PATCH.diff` for `emad-ii/physics`

Your prior run already wrote and compiled Theorems 1–3 and drafted Theorem 4 (the 9D = 1 + 3 + 5 hidden-coefficient linear equivalence) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/emad_pr_worktree`.

## Exact Finishing Steps (Fast, <4 minutes)
1. Inspect `git status` and `git diff --stat` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/emad_pr_worktree`.
2. Finish compiling Theorem 4 (and any remaining touched files) with Lean `4.35.0` `-DwarningAsError=true` (`-j 1` / `-M 4096` to keep RAM low), plus verify `Checks.lean` / `Replay.lean` pass with zero `sorry`, zero `native_decide`, zero new axioms (`#print axioms` subset of `{propext, Classical.choice, Quot.sound}`).
   - Note: if our Ring's `#8936`/`#8938` `Return.lean` Witt-2 evenness lemma (`HasOddCoset ∧ Witt2Even ∧ Closed ⇔ n = 8`) is a 10-line clean bonus, feel free to include it only if trivial and fast; otherwise keep the 4 focused theorems rock-solid!
3. Export `git diff > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/EMAD_PR_PATCH.diff` (and check `git status` for any untracked new `.lean` files — stage them with `git add` and run `git diff --cached > EMAD_PR_PATCH.diff` so new files are included!).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/emad_physics_lpi486/EMAD_PR_STAGE_REPORT.md` listing every added/modified file, exact theorem signatures, `#print axioms` receipts, build exit codes & timings, and a crisp peer PR outline.
5. Do NOT push or open any GitHub PR yourself.
