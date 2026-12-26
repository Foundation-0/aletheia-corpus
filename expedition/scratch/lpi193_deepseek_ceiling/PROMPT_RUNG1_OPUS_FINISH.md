# Finish & Commit Rung 1 (`vpvnp-3cnf-hc-projection-bss-wall`)

All 7 files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo` (`results/vpvnp-3cnf-hc-projection-bss-wall/`) already have your edits on disk (+245/-35 lines). Do NOT start over — simply finish compiling, verifying, and amending the single commit on branch `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall`!

## Exact Steps
1. Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall/`:
   - Run `lake build --wfail`. If any single file has a compile error or warning, fix it cleanly (or if an unproved claim remains in `README.md`, align `README.md` 1-to-1 with what compiles).
   - Run `$HOME/.local/bin/leanchecker --fresh <Mod>` on ALL modules in `VPVNP/` (RC=0 on every module).
   - Verify `#print axioms` on headline theorems gives ONLY subsets of `{propext, Classical.choice, Quot.sound}` and `rg` for `sorry|admit|axiom |native_decide|unsafe|implemented_by|partial` in `VPVNP/` returns 0 hits.
   - Run Python R4 3-mode parity (`PYTHONDONTWRITEBYTECODE=1`):
     - `python3 -I -B scripts/verify_vpvnp_bss.py`
     - `python3 -I -O -B scripts/verify_vpvnp_bss.py`
     - `python3 -I -B -W error scripts/verify_vpvnp_bss.py`
     Confirm RC=0, identical stdout SHA-256 across all 3 runs, 0 bare `assert`s, and the 3 vacuous checks removed.
   - Verify `README.md` has ZERO internal jargon/IDs (`Law-4`, `Track S`, `LPI-`, `EXP-`, `SOP-`, `CS-`, `Rung`), ZERO `/home/` paths, ZERO model/vendor names, and matches the proved Lean theorems 1-to-1.
2. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo`:
   - Confirm `.lake/` and `__pycache__/` are untracked/ignored, `git diff --check` RC=0.
   - Stage all 7 modified files and `git commit --amend --no-edit` (or with a clean descriptive commit message accurately matching the proved scope) as `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"` (NO `Co-Authored-By`, NO internal IDs; do NOT push!).

Write a `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_OPUS_CLOSE.md` with exact commit SHA, proved theorems added in `Bounded3CNF.lean` + `Char2Preservation.lean`, `lake build --wfail` + `leanchecker --fresh` status, axiom sets, 3× R4 SHA-256, and hygiene verdict.
