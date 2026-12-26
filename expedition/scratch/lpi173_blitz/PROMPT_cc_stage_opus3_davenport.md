# Fast Verification & PR Staging: 3D Support-5 Davenport Gap Closure & 3D Cube Law

All Lean 4.36.0 proofs and the exact Python verifier are ALREADY complete and built on disk at:
- Lean project: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/opus_3_davenport_cube_sup5/work/final/`
  (`Box3DCubeLaw.lean`, `Box3DSecondOrderGap.lean`, `Box3DSupport5GapClosure.lean`, `Box3DDavenportSpectrum.lean`, `Box3DSupport5Collapse.lean`, `DavenportSupport4And3DBox.lean`, `CheckAxioms.lean`, `lakefile.toml`, `lean-toolchain`, `run_checker.sh`, `build/`)
- Python verifier & verified logs: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/opus_3_davenport_cube_sup5/work/py/` (`verify.py`, `o1.txt`, `o2.txt`, `o3.txt`, `wallc_table.txt`) and `work/cube_big.log`.
- Pre-cloned staging repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_opus_davenport_cube_sup5` (already on `origin/main` of `Foundation-0/math0`).

## Exact Steps
1. Inspect `work/final/CheckAxioms.lean`, `work/final/Box3DSupport5GapClosure.lean` (theorem signatures), `work/final/Box3DCubeLaw.lean` (theorem signatures), `work/final/run_checker.sh`, and `work/py/o1.txt` to get the exact verified theorem statements, counts, and check totals.
2. Verify in `work/final/` (reusing existing `build/` so it finishes fast!):
   - Confirm 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom `axiom` across all `.lean` files.
   - Run `bash run_checker.sh` (or run `lean -DwarningAsError=true` on any uncompiled module + `$HOME/.local/bin/leanchecker -v` and `--fresh` on every module in `work/final/`, capturing clean stdout to `logs/leanchecker.txt`).
   - Run `CheckAxioms.lean` and confirm every theorem uses strictly `⊆ [propext, Classical.choice, Quot.sound]`.
3. Verify `work/py/verify.py`:
   - Confirm AST `assert` count = 0 and `float` reference count = 0.
   - Run `3× R4` parity (`python3 -I -B verify.py`, `python3 -I -O -B verify.py`, `python3 -I -B -W error verify.py`), confirm byte-identical stdout and record SHA-256 + check count.
4. Stage cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_opus_davenport_cube_sup5`:
   - Create branch `feat/davenport-3d-support5-gap-and-cube-law` from `main`.
   - Create `studies/davenport-3d-support5-gap-and-cube-law/` containing ONLY clean source files (`*.lean`, `lakefile.toml`, `lean-toolchain`, `verify.py`, `replay.sh`, `README.md`, `logs/leanchecker.txt`, `logs/verify.txt`). NO `.olean`, NO `build/`, NO `.lake/`, NO C binaries.
   - Write a crisp, honest, concise mathematical `README.md` (no hype, exact theorems proved vs finite computations, reproduction commands, ZERO internal IDs, ZERO model/CLI/vendor names, ZERO `[REDACTED_SECRET:unix_home_path]`).
   - Scan staged files for zero leaks (`[REDACTED_SECRET:unix_home_path]`, `LPI-`, `SOP-`, `CS-`, `EXP-`, `opus`, `claude`, `astra`, `mistral`, `deepseek`, `Co-Authored-By`).
   - Commit locally ONLY (DO NOT `git push` or `gh pr create`!) with:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin"` `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"` `GIT_COMMITTER_NAME="Ahraz Arifuddin"` `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
5. Write:
   - Clean PR body at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/opus_3_davenport_cube_sup5/PR_BODY.md` (zero leaks/model names/internal IDs).
   - Compact `<=15L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/opus_3_davenport_cube_sup5/RECEIPT.md` with PR title, branch, commit SHA, exact theorem count, `leanchecker -v/--fresh` status, `3× R4` SHA-256 & check count, and headline results.
