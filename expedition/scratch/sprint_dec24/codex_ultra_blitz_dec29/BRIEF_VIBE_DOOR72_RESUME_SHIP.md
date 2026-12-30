# Resume & Ship PR — `Foundation-0/math0` (Fast Matrix Multiplication Sparsity & Oblique-Record Circuits)

The previous run ALREADY staged `studies/fast-matrix-multiplication-sparsity-circuits/` inside `$HOME/.cache/pr_stage/math0-door72/` on branch `feat/fast-matrix-multiplication-sparsity-circuits`!

Your job is strictly to finish verification cleanly and ship in <= 10 minutes:
1. **Inspect Staged Study (`$HOME/.cache/pr_stage/math0-door72/studies/fast-matrix-multiplication-sparsity-circuits/`):**
   - Confirm 0 `.lake/`, 0 `lake-manifest.json`, 0 `*.log`, 0 `__pycache__`, 0 internal report/critique filenames, and 0 internal IDs (`Door 72`, `META-*`, `LPI-*`, `/home/<user>`, model/vendor/CLI names) in staged filenames, `README.md`, or `REPORT.md`.
2. **Verify Lean 4.37.1 + 3-Mode R4:**
   - Check if a `.lean` module is present in the staged study; if so, run Lean 4.37.1 ONCE under `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'`, confirm `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, then DELETE `.lake/` and `lake-manifest.json` before committing!
   - Run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`) on the staged verifier, confirming byte-identical stdout matching `R4.txt` and `0` bare `assert`s across staged `.py` files.
3. **Gate Prose (`apros`):**
   - Ensure `README.md` and a crisp PR body file (`$HOME/.cache/pr_stage/door72_PR_BODY.md`, outside the repo!) follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` `0/0` (zero em dashes, zero `@`-mentions, zero internal IDs, zero host paths, zero model/vendor/CLI names). PR body ends with automated-posting disclosure line.
4. **Commit, Push & Open PR on `Foundation-0/math0`:**
   - Confirm `git status` shows ONLY `studies/fast-matrix-multiplication-sparsity-circuits/`.
   - Commit cleanly on `feat/fast-matrix-multiplication-sparsity-circuits`, push standalone, and open PR via standalone `gh pr create -R Foundation-0/math0 --base main --head feat/fast-matrix-multiplication-sparsity-circuits ...`.
   - Verify live PR URL, `headRefOid`, and live PR body via `gh pr view`.
5. **Receipt & Cleanup:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door72_fmm_oblique_records/MATH0_DOOR72_PR_RECEIPT.md` with live PR URL, commit SHA, files changed, Lean 4.37.1 receipt, 3x R4 receipt, `apros 0/0` receipt, and cleanup confirmation.
   - Delete `$HOME/.cache/pr_stage/math0-door72` and `$HOME/.cache/pr_stage/door72_PR_BODY.md` after live verification.
