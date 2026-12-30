# Resume & Ship PR — `Foundation-0/physics0` (CAP PDE & Quantum Gaps)

The previous run ALREADY staged the full study inside `$HOME/.cache/pr_stage/physics0-door68/repo/studies/cap-pde-quantum-gaps/` AND ALREADY passed the Lean 4.37.1 verification (`build_attempts.log`: `leanprover/lean4:v4.37.1`, `lake build` 5 jobs `332ms` `LAKE_BUILD_RC=0`, `leanchecker --fresh RadiiPolynomial` `LEANCHECKER_RC=0`, `0` sorry/admit/axiom/native_decide/unsafe, `12` theorems)!

**DO NOT re-run `lake build` or `leanchecker` unless you modify `.lean` files.** Your job is strictly to finish the last 2 minutes and ship cleanly:

1. **Inspect `$HOME/.cache/pr_stage/physics0-door68/`:**
   - Verify `README.md` and `PR_BODY.md` already exist (check their quality, ensure British/Raz prose per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`, zero em dashes, zero `@`-mentions, zero internal IDs like `Door 68`/`META-*`/`LPI-*`/`SOP-*`, zero `/home/<user>` paths, zero model/vendor/CLI names).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on BOTH `studies/cap-pde-quantum-gaps/README.md` and `$HOME/.cache/pr_stage/physics0-door68/PR_BODY.md` and fix any failure until `0/0`.
   - Ensure the PR body ends with a crisp automated-posting disclosure line.
2. **Verify R4 & Clean Staging:**
   - Inside `studies/cap-pde-quantum-gaps/`, verify `run_r4.py` / `replay.py` and `R4.txt` / `SHA256SUMS` are present and run a single fast 3-mode R4 check (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`) if not already verified in `$HOME/.cache/pr_stage/physics0-door68/`, confirming byte-identical stdout and `0` bare `assert`s across staged `.py` files.
   - Delete `studies/cap-pde-quantum-gaps/lean/.lake/`, `studies/cap-pde-quantum-gaps/lean/lake-manifest.json`, and any `__pycache__`, `*.log`, or internal report files from `repo/`. Confirm `git status` shows ONLY `studies/cap-pde-quantum-gaps/` files.
3. **Commit, Push & Open PR on `Foundation-0/physics0`:**
   - Ensure branch is clean off fresh `origin/main` (e.g., `feat/cap-pde-quantum-gaps-exact`).
   - Run `git push -u origin <branch>` and `gh pr create -R Foundation-0/physics0 --base main --head <branch> --title "..." --body-file "$HOME/.cache/pr_stage/physics0-door68/PR_BODY.md"` (run standalone commands!).
   - Verify the live PR URL, `headRefOid`, and live PR body via `gh pr view`.
4. **Write Receipt & Cleanup:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door68_cap_pde_quantum_gaps/PHYSICS0_DOOR68_PR_RECEIPT.md` with: Live PR URL, branch, commit SHA, files changed, Lean 4.37.1 receipt (referencing `build_attempts.log` `LAKE_BUILD_RC=0` & `LEANCHECKER_RC=0`, 12 theorems), 3× R4 SHA-256 receipt, `apros 0/0` receipt, and cleanup confirmation.
   - Delete `$HOME/.cache/pr_stage/physics0-door68` completely after verifying the live PR.
