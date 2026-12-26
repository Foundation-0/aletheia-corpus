# Inspect, Build & Close Rung 1 (`vpvnp-3cnf-hc-projection-bss-wall`) via Mid-Tier Nano (`LPI-203`)

Repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo`
Package dir: `results/vpvnp-3cnf-hc-projection-bss-wall/` (Pure-`Init` Lean `4.36.0`, NO Mathlib — builds in ~2s!).
Branch: `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall` (already has +245/-35 lines edited on disk across 7 files).

## Exact Steps
1. Run `lake build --wfail` inside `results/vpvnp-3cnf-hc-projection-bss-wall/`.
   - If it fails with a minor error/warning (<=15 lines), fix it cleanly! If it needs a major proof rewrite (>50 lines), STOP and report the exact compiler error lines in the receipt without breaking anything.
2. If `lake build --wfail` exits 0 with 0 warnings:
   - Run `$HOME/.local/bin/leanchecker --fresh` on ALL modules in `VPVNP/` (confirm RC=0 on every module).
   - Verify `#print axioms` on headline theorems reports ONLY subsets of `{propext, Classical.choice, Quot.sound}` and `rg` for `sorry|admit|axiom |native_decide|unsafe|implemented_by|partial` in `VPVNP/` returns 0 hits.
   - Run 3× R4 Python parity (`PYTHONDONTWRITEBYTECODE=1`) on `scripts/verify_vpvnp_bss.py` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming RC=0 and identical stdout SHA-256 across all 3 modes + 0 bare `assert`s.
   - Run `rg` hygiene scan on `README.md` + `VPVNP/` + `scripts/` for `Law-4|Track S|LPI-|EXP-|SOP-|CS-|Rung|/home/|Co-Authored-By` (0 hits).
   - Confirm `.lake/` and `__pycache__/` are untracked/ignored, `git diff --check` RC=0.
   - Stage all 7 modified files and `git commit --amend` cleanly with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"` and an accurate commit message matching the proved scope (NO `Co-Authored-By`, NO push!).

Write a crisp `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_NANO_CLOSE.md` with build status, exact error (if any) OR final commit SHA, `leanchecker --fresh` status, axiom sets, 3× R4 SHA-256, and hygiene verdict.
