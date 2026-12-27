# Ship receipt: laver-second-order-arithmetic

- PR: https://github.com/Foundation-0/math0/pull/360
- Branch: `feat/laver-second-order-arithmetic` (base `main`)
- Commit: `44f457938691aad6aa0c45e5a0e4ef0b1bfa4dd8`
- Added: `studies/laver-second-order-arithmetic/` (5 files). No workflows, no existing studies touched. Code-scanning default setup was `not-configured` before push.

## Gates (all run before push)

- R4 3x (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical stdout, each ending ALL CHECKS PASSED, empty stderr.
- R4 stdout SHA-256: `7c146cbd13362ff9db7af2788e238741c991f7a4eac53be8f9b0e36e07a0d457` (matches the sealed source value; output also byte-identical to sealed `r4_normal.out`).
- `sha256sum -c SHA256SUMS`: OK on all 4 files. Verifier byte-identical to sealed source (`954e61f3e06886feb37d3fb60709fd1fbdb21288fcbea9a075feace48d46ecee`).
- apros gate `--dupes --strict`: `README.md` 0 failures / 0 warnings, `RECONSTRUCTION.md` 0/0, PR body file 0/0.
- Live PR body read back via `gh pr view --json body`: apros `--dupes --strict` 0 failures / 0 warnings; automated-posting line present exactly once.
- Scans on added files: zero `/home/` paths, zero internal IDs (SOP-/LPI-/CS-/EXP-Q/Track S/AUDIT-/Portal 830/W18-/W19-), zero bare asserts, zero secrets, zero `__pycache__`, zero em dashes.

## Notes

- `RECONSTRUCTION.md`: only two word-level edits (removed an internal `PROMPT.md` reference and an `SOP-27` tag); every other change is a blank-line paragraph split, token stream verified identical to the source. All proofs, formulas, Drápal scope honesty and edge-case catches preserved.
- `LaverSecondOrderBlueprint.lean`: companion reference updated to `RECONSTRUCTION.md`; still tagged UNCOMPILED_BLUEPRINT, not run through Lean.
- Env for all runs: `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`. No `lake build` run.
