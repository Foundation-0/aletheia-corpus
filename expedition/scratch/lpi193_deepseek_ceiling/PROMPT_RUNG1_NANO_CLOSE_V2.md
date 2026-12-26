# Final Verify & Commit Rung 1 (`vpvnp-3cnf-hc-projection-bss-wall`) Using Matching Lean `4.36.0` `leanchecker`

Repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo`
Package: `results/vpvnp-3cnf-hc-projection-bss-wall/` (Lean `4.36.0`, Pure-`Init` — `lake build --wfail` ALREADY PASSED in 0.9s across all 15 jobs!).

**CRITICAL TOOLCHAIN NOTE:** Use `lake env leanchecker` (which resolves to `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker`), NEVER `$HOME/.local/bin/leanchecker` (which is for Lean 4.34.1!).

## Exact Steps (<= 90s total!)
1. Inside `results/vpvnp-3cnf-hc-projection-bss-wall/`:
   - Confirm `lake build --wfail` exits 0 with 0 warnings.
   - Run `lake env leanchecker --fresh VPVNP.Bounded3CNF`, `VPVNP.Char2Preservation`, `VPVNP.HamiltonianProjection`, `VPVNP.BSSExponentWall`, `VPVNP.BSSTransferWall`, `VPVNP` (confirm RC=0 on ALL 6 modules; if `--fresh` takes >20s on any module, run `lake env leanchecker -v <Mod>` and note it clearly).
   - Check `#print axioms` on headline theorems via a quick temp check (`lake env lean --stdin`) confirming ONLY subsets of `{propext, Classical.choice, Quot.sound}` and `rg` for `sorry|admit|axiom |native_decide|unsafe|implemented_by|partial` in `VPVNP/` returns 0 hits.
   - Run 3× R4 Python parity (`PYTHONDONTWRITEBYTECODE=1`) on `scripts/verify_vpvnp_bss.py`:
     - `python3 -I -B scripts/verify_vpvnp_bss.py`
     - `python3 -I -O -B scripts/verify_vpvnp_bss.py`
     - `python3 -I -B -W error scripts/verify_vpvnp_bss.py`
     Confirm RC=0, identical stdout SHA-256 across all 3 modes, and 0 bare `assert`s.
   - Run `rg` hygiene scan on `README.md`, `VPVNP/`, `scripts/` for `Law-4|Track S|LPI-|EXP-|SOP-|CS-|Rung|/home/|Co-Authored-By` (confirm 0 hits; if any hit exists in `README.md`, fix it cleanly!).
2. In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo`:
   - Confirm `.lake/` and `__pycache__/` are untracked/ignored, `git diff --check` RC=0.
   - Stage all 7 modified files and `git commit --amend` cleanly with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"` and an honest title/body matching the exact proved theorems (NO `Co-Authored-By`, NO internal IDs; do NOT push!).

Write a crisp `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_NANO_CLOSE.md` with final commit SHA, `lake build` + `leanchecker` RC on all 6 modules, axiom sets, 3× R4 SHA-256, and hygiene verdict.
