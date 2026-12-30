# Resume & Ship PR — `Foundation-0/math0` (Sidon-Ramsey $SR(13) \ge 180$ & Extremal Witnesses)

The previous run ALREADY staged the full clean study inside `$HOME/.cache/pr_stage/math0-c11/studies/sidon-ramsey-sr13-extremal-witnesses/` on branch `feat/sidon-ramsey-sr13-extremal-witnesses` (and `lean_build.log` confirmed `CLOUD_C11` builds cleanly in ~109s on Lean 4.37.1)!

Your job is strictly to finish verification cleanly and ship in <= 10 minutes:
1. **Verify Staged Lean 4.37.1 (`SidonRamseySR13.lean` + `Audit.lean`):**
   - Check that `studies/sidon-ramsey-sr13-extremal-witnesses/lean/lean-toolchain` is `leanprover/lean4:v4.37.1` and `lakefile.toml` builds `SidonRamseySR13` cleanly.
   - Run ONCE under `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh SidonRamseySR13 && lake env lean Audit.lean'`. Confirm `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` and zero non-standard axioms!
   - Then DELETE `.lake/` and `lake-manifest.json` from `studies/sidon-ramsey-sr13-extremal-witnesses/lean/` before committing!
2. **Verify 3-Mode R4 + Zero Leaks:**
   - Run `replay.sh` / 3-mode R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`) on `verify_sr13_c4.py`, confirming byte-identical stdout and `0` bare `assert`s.
   - Confirm zero internal IDs (`C11`, `CLOUD_C11`, `Door *`, `META-*`, `LPI-*`, `/home/<user>`, model/vendor/CLI names) in ANY staged filename or file content.
3. **Gate Prose (`apros`):**
   - Write a crisp PR body to `$HOME/.cache/pr_stage/c11_PR_BODY.md` (OUTSIDE the git repo!).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `studies/sidon-ramsey-sr13-extremal-witnesses/README.md`, `SOURCES.md`, AND `$HOME/.cache/pr_stage/c11_PR_BODY.md` until ALL pass `0/0`. PR body ends with automated-posting disclosure line.
4. **Commit, Push & Open PR on `Foundation-0/math0`:**
   - Confirm `git status` shows ONLY `studies/sidon-ramsey-sr13-extremal-witnesses/`.
   - Commit cleanly on `feat/sidon-ramsey-sr13-extremal-witnesses`, push standalone (`git push -u origin feat/sidon-ramsey-sr13-extremal-witnesses`), and open PR via standalone `gh pr create -R Foundation-0/math0 --base main --head feat/sidon-ramsey-sr13-extremal-witnesses ...`.
   - Verify live PR URL, `headRefOid`, and live PR body via `gh pr view`.
5. **Receipt & Cleanup:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_c11_ramsey_zarankiewicz_schur/MATH0_C11_PR_RECEIPT.md` with live PR URL, commit SHA, files changed, Lean 4.37.1 receipt (`leanchecker --fresh SidonRamseySR13 RC=0` + zero axioms), 3x R4 receipt, `apros 0/0` receipt, and cleanup confirmation.
   - Delete `$HOME/.cache/pr_stage/math0-c11` and `$HOME/.cache/pr_stage/c11_PR_BODY.md` after live verification.
