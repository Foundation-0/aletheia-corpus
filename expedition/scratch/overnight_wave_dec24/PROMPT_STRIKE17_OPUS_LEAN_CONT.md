ALETHEIA-SCOPE: pure-lean

# Continuation: Finish, Audit & Ship Zero-Mathlib Lean 4.37.1 Library `HallGrassmannian` (`Foundation-0/quotient-lp-bounds`)

## Current State on Disk (Resume Directly — DO NOT Rewrite Completed Modules!)
A prior session already created `/tmp/wt_strike17_hall_grassmannian_lean/certificates/hall_operator_grassmannian_wall/` on branch `feat/hall-operator-grassmannian-wall-lean` and wrote `296 KiB` across 14 Lean 4.37.1 modules inside `HallGrassmannian/`:
`BibdConverse.lean`, `CoreRatMatrix.lean`, `CrossingCycles.lean`, `FiniteSums.lean`, `GrassmannianRankRWall.lean`, `HallRouting.lean`, `NuclearNorm.lean`, `QuadraticForms.lean`, `RankOneOddsWall.lean`, `ResidualGraph.lean`, `SignedAcceleration.lean`, `TightCutLattice.lean`, `UniformStars.lean`, `WeakHallUniqueness.lean`.

Read the original full specification if needed:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/PROMPT_STRIKE17_OPUS_LEAN.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/round2_astra/ASTRA63_STRIKE17_ADVERSARIAL_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/round2_astra/verify_strike17_round2_astra.py`

## Remaining Steps to Complete & Ship
1. **Inspect existing progress:** Check `git status`, `lakefile.lean`, `HallGrassmannian.lean`, and which of the 14 existing modules already compile cleanly (wrap EVERY `lake` / `leanchecker` call in `flock /tmp/aletheia_lean_build.lock ...`).
2. **Finish `RankTwoObstructions.lean` (Round 2 §6.2 & §6.3 — CROWN JEWEL!):**
   - Minimal `3 x 4` rank-2 two-hole counterexample (`10` observed entries): exhaustive kernel proof that EVERY proper cut has strict Loewner wall `<= 3/4 < 1`, exact algebraic proof that minimum squared dual norm over ALL `Y` is `9/8 > 1` (both lower bound `>= 9/8` and attaining `Y^*`), AND explicit rational alternate rank-2 factorization matching all `10` entries with factor-norm cost `307147/153600 < 2 = ||M||_*`!
   - Minimal square `4 x 4` rank-2 counterexample(s) (`3`-regular mask exact minimum `31/25 > 1` and/or `14`-observation witness) + `6 x 6` `Circ6(0,1,2,3)` exact certificate (`169474583496739644 / 135395056062845371 > 5/4 > 1`).
   - Elementary Perron-Frobenius / positivity obstruction proving nonnegative `Y` is impossible at rank `r >= 2` (using the exact Round 2 §6.4 formulation!).
3. **Wire root `HallGrassmannian.lean` + `Audit.lean`:**
   - Ensure `warningAsError := true` in `lakefile.lean`, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ONLY `[propext, Classical.choice, Quot.sound]`.
   - `Audit.lean` pins exact theorem, definition, and total declaration counts and checks axioms across ALL public theorems.
   - Run `flock /tmp/aletheia_lean_build.lock lake build` (exit 0, 0 warnings) AND `flock /tmp/aletheia_lean_build.lock lake env leanchecker --fresh HallGrassmannian` (exit 0) AND `flock /tmp/aletheia_lean_build.lock lake env lean Audit.lean` (exit 0).
4. **Planted Faults (`>= 10/10` caught in a temporary copy outside the commit):**
   - Verify clean control passes, then test `>= 10` planted faults (`sorry`, custom `axiom`, `native_decide`, corrupting `9/8 -> 1`, `307147/153600 -> 2`, `31/25 -> 1`, `4/5 -> 7/8`, `d/(d+2)`, BIBD identity, `z*(A-B)z + ||(A-B)z||^2`) and confirm ALL are caught!
5. **README, `SHA256SUMS`, Commit, Push, PR & Fresh-Clone Replay:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md` and the PR body: plain-English first-principles explanation FIRST, exact theorem map & verification receipts, honest prior-literature scope note (Haemers, Alon-Chung, Xiao-Boyd, Cosse-Demanet, Capponi-Stojnic eqs 17-19/27), ZERO em dashes, ZERO internal IDs (`Strike *`, `Round *`, `LPI-*`, `SOP-*`, `HO-1..6`), ZERO `/home/<user>` paths, ZERO tool/model/CLI attribution!
   - Generate `SHA256SUMS` covering all certificate files, commit cleanly, push `feat/hall-operator-grassmannian-wall-lean` to `Foundation-0/quotient-lp-bounds`, open PR via `gh pr create`, verify `OPEN, MERGEABLE` and CI status!
   - Clone the pushed commit to a fresh temporary directory, run `sha256sum -c SHA256SUMS`, `flock /tmp/aletheia_lean_build.lock lake build`, `flock /tmp/aletheia_lean_build.lock lake env leanchecker --fresh HallGrassmannian`, and `Audit.lean`!
   - Delete `/tmp/wt_strike17_hall_grassmannian_lean` and the fresh-clone verification directory cleanly after verifying everything is on remote!
   - Write compact summary (`<= 30L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike17_hall_completion/lean_opus/SUMMARY_STRIKE17_LEAN.md`.
